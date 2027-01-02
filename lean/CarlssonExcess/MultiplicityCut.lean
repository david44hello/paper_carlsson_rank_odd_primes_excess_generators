-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs
public import CarlssonExcess.SubgroupStabilizer

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Helper 1: Infinite field root avoidance & 1-parameter minor rank bound -/

private lemma exists_eval_ne_zero_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    {P : Polynomial L} (hP : P ≠ 0) : ∃ t : L, P.eval t ≠ 0 := by
  classical
  -- Construct a point outside P.roots.toFinset using IsAlgClosed on 1 + ∏_{s ∈ S} (X - C s)
  let S : Finset L := P.roots.toFinset
  by_cases hS : S.Nonempty
  · let Q : Polynomial L := 1 + ∏ s ∈ S, (Polynomial.X - Polynomial.C s)
    have hQ_deg : Q.degree ≠ 0 := by
      have hprod_monic : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).Monic :=
        Polynomial.monic_prod_of_monic S _ fun s _ => Polynomial.monic_X_sub_C s
      have hprod_natDeg : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).natDegree = S.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]
        simp [Polynomial.natDegree_X_sub_C]
      have h1_lt : (1 : Polynomial L).degree < (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_natDeg]
        exact_mod_cast Finset.Nonempty.card_pos hS
      have hQ_eq : Q.degree = (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).degree := by
        dsimp only [Q]
        rw [add_comm, Polynomial.degree_add_eq_left_of_degree_lt h1_lt]
      rw [hQ_eq, Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_natDeg]
      have hpos : 0 < S.card := Finset.Nonempty.card_pos hS
      intro h0
      have : (S.card : WithBot ℕ) = (0 : ℕ) := h0
      have : S.card = 0 := WithBot.coe_injective this
      omega
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root Q hQ_deg
    refine ⟨t, ?_⟩
    intro hPt
    have htS : t ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hPt)
    have hprod0 : (∏ s ∈ S, (Polynomial.X - Polynomial.C s)).eval t = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero htS (by simp)
    have hQt : Q.eval t = 1 := by simp [Q, hprod0]
    rw [Polynomial.IsRoot.def] at ht
    rw [hQt] at ht
    exact one_ne_zero ht
  · refine ⟨0, ?_⟩
    intro hP0
    have hmem : (0 : L) ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hP0)
    exact hS ⟨0, hmem⟩

private lemma exists_dual_biorthogonal {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] {m : ℕ} {w : Fin m → V} (hw : LinearIndependent L w) :
    ∃ φ : Fin m → Module.Dual L V, ∀ a b : Fin m, φ a (w b) = if a = b then 1 else 0 := by
  classical
  let S := Submodule.span L (Set.range w)
  let bS : Module.Basis (Fin m) L S := Module.Basis.span hw
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl S
  let eProd : (↥S × ↥U) ≃ₗ[L] V := Submodule.prodEquivOfIsCompl S U hU
  let proj : V →ₗ[L] S := (LinearMap.fst L S U).comp eProd.symm.toLinearMap
  refine ⟨fun a => (bS.coord a).comp proj, ?_⟩
  intro a b
  have hwb : w b ∈ S := Submodule.subset_span ⟨b, rfl⟩
  have hp : proj (w b) = ⟨w b, hwb⟩ := by
    have hsymm : eProd.symm (w b) = (⟨w b, hwb⟩, 0) := by
      apply eProd.injective
      rw [LinearEquiv.apply_symm_apply]
      simp [eProd]
    simp [proj, hsymm]
  have hwb_eq : (⟨w b, hwb⟩ : S) = bS b := (Module.Basis.span_apply hw b).symm
  simp only [LinearMap.comp_apply, hp, hwb_eq, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Finsupp.single_apply, Ne.symm hab]

private lemma finrank_range_ge_of_dual_det_ne_zero {L V : Type*} [Field L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V] {m : ℕ}
    (T : Module.End L V) (src : Fin m → V) (φ : Fin m → Module.Dual L V)
    (hdet : (Matrix.of fun a c : Fin m => φ a (T (src c))).det ≠ 0) :
    m ≤ Module.finrank L (LinearMap.range T) := by
  have hind : LinearIndependent L (fun c : Fin m => T (src c)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let M : Matrix (Fin m) (Fin m) L := Matrix.of fun a c => φ a (T (src c))
    have hmul : Matrix.mulVec M g = 0 := by
      ext a
      have ha := congr_arg (fun v : V => φ a v) hg
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at ha
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using ha
    have hg0 : g = 0 := by
      have h1 : Matrix.mulVec M⁻¹ (Matrix.mulVec M g) = 0 := by rw [hmul, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec] at h1
      exact h1
    exact congr_fun hg0
  have hle : Submodule.span L (Set.range fun c : Fin m => T (src c)) ≤ LinearMap.range T := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact LinearMap.mem_range_self T (src c)
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = Module.finrank L (Submodule.span L (Set.range fun c : Fin m => T (src c))) :=
        (finrank_span_eq_card hind).symm
    _ ≤ Module.finrank L (LinearMap.range T) := Submodule.finrank_mono hle

/-- 1-parameter minor rank bound: for commuting endomorphisms `X, Y` over an algebraically closed
field `L` and `l ≥ 1` with `(l : L) ≠ 0`, there exists `t ∈ L` such that
`rank (X^l) + rank (v ∈ ker(X^l) ↦ [X^{l-1} Y v] ∈ V / range(X^l)) ≤ rank ((X + t Y)^l)`. -/
private lemma rank_add_smul_pow_ge {L V : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (X Y : Module.End L V) (hXY : X * Y = Y * X)
    (l : ℕ) (hl1 : 1 ≤ l) (hlL : (l : L) ≠ 0) :
    let ψ : ↥(LinearMap.ker (X ^ l)) →ₗ[L] (V ⧸ LinearMap.range (X ^ l)) :=
      (LinearMap.range (X ^ l)).mkQ.comp ((X ^ (l - 1) * Y).comp (LinearMap.ker (X ^ l)).subtype)
    ∃ t : L,
      Module.finrank L (LinearMap.range (X ^ l)) + Module.finrank L (LinearMap.range ψ) ≤
        Module.finrank L (LinearMap.range ((X + t • Y) ^ l)) := by
  classical
  intro ψ
  set r := Module.finrank L (LinearMap.range (X ^ l))
  set b := Module.finrank L (LinearMap.range ψ)
  -- Pick u : Fin r → V with (X^l)(u i) a basis of range (X^l)
  let bR := Module.finBasis L (LinearMap.range (X ^ l))
  have hu_ex : ∀ i : Fin r, ∃ u : V, (X ^ l) u = (bR i).1 := fun i => (bR i).2
  choose u hu using hu_ex
  -- Pick v : Fin b → ker (X^l) with ψ(v j) a basis of range ψ
  let bP := Module.finBasis L (LinearMap.range ψ)
  have hv_ex : ∀ j : Fin b, ∃ v : ↥(LinearMap.ker (X ^ l)), ψ v = (bP j).1 := fun j => (bP j).2
  choose v hv using hv_ex
  -- Combined target vectors w : Fin (r + b) → V
  let w : Fin (r + b) → V :=
    Fin.append (fun i => (X ^ l) (u i)) (fun j => (X ^ (l - 1) * Y) (v j).1)
  have hw_ind : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add] at hg
    have hg_split : (∑ i : Fin r, g (Fin.castAdd b i) • (X ^ l) (u i)) +
        (∑ j : Fin b, g (Fin.natAdd r j) • (X ^ (l - 1) * Y) (v j).1) = 0 := by
      simpa [w, Fin.append_left, Fin.append_right] using hg
    -- Project mod range (X^l) to kill the first sum
    have hproj : ∑ j : Fin b, g (Fin.natAdd r j) • (bP j).1 = 0 := by
      have h1 := congr_arg (LinearMap.range (X ^ l)).mkQ hg_split
      rw [map_add, map_sum, map_sum, map_zero] at h1
      have hfirst : ∑ i : Fin r, (LinearMap.range (X ^ l)).mkQ (g (Fin.castAdd b i) • (X ^ l) (u i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [map_smul, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero (LinearMap.range (X ^ l))).mpr (LinearMap.mem_range_self _ _),
            smul_zero]
      rw [hfirst, zero_add] at h1
      have hsec : ∑ j : Fin b, (LinearMap.range (X ^ l)).mkQ
          (g (Fin.natAdd r j) • (X ^ (l - 1) * Y) (v j).1) =
          ∑ j : Fin b, g (Fin.natAdd r j) • (bP j).1 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, ← hv j]; rfl
      rwa [hsec] at h1
    have hsecond_zero : ∀ j : Fin b, g (Fin.natAdd r j) = 0 := by
      have hsub : ∑ j : Fin b, g (Fin.natAdd r j) • bP j = 0 := by
        apply Subtype.ext
        simpa using hproj
      exact Fintype.linearIndependent_iff.mp bP.linearIndependent (fun j => g (Fin.natAdd r j)) hsub
    have hfirst_sum : ∑ i : Fin r, g (Fin.castAdd b i) • (bR i).1 = 0 := by
      have h2 : ∑ j : Fin b, g (Fin.natAdd r j) • (X ^ (l - 1) * Y) (v j).1 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hsecond_zero j, zero_smul]
      rw [h2, add_zero] at hg_split
      simpa [hu] using hg_split
    have hfirst_zero : ∀ i : Fin r, g (Fin.castAdd b i) = 0 := by
      have hsub : ∑ i : Fin r, g (Fin.castAdd b i) • bR i = 0 := by
        apply Subtype.ext
        simpa using hfirst_sum
      exact Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => g (Fin.castAdd b i)) hsub
    intro idx
    refine Fin.addCases ?_ ?_ idx
    · exact hfirst_zero
    · exact hsecond_zero
  obtain ⟨φ, hφ⟩ := exists_dual_biorthogonal hw_ind
  -- Define polynomial matrix M and factored matrix N
  let Ck : ℕ → Module.End L V := fun k => (Nat.choose l k : L) • (X ^ (l - k) * Y ^ k)
  let src : Fin (r + b) → V := Fin.append u (fun j => (v j).1)
  let M : Matrix (Fin (r + b)) (Fin (r + b)) (Polynomial L) :=
    Matrix.of fun a c =>
      ∑ k ∈ Finset.range (l + 1), Polynomial.monomial k (φ a (Ck k (src c)))
  let N : Matrix (Fin (r + b)) (Fin (r + b)) (Polynomial L) :=
    Matrix.of fun a c =>
      Fin.addCases
        (fun i => M a (Fin.castAdd b i))
        (fun j => ∑ k ∈ Finset.range l, Polynomial.monomial k (φ a (Ck (k + 1) (v j).1)))
        c
  -- Check M = N * diagonal (1, ..., 1, X, ..., X)
  let D : Fin (r + b) → Polynomial L := Fin.append (fun _ => 1) (fun _ => Polynomial.X)
  have hM_eq : M = N * Matrix.diagonal D := by
    apply Matrix.ext; intro a c
    rw [Matrix.mul_diagonal]
    refine Fin.addCases ?_ ?_ c
    · intro i
      simp [N, D, Fin.append_left]
    · intro j
      simp only [M, N, D, Matrix.of_apply, Fin.addCases_right, Fin.append_right]
      have h0 : φ a (Ck 0 (src (Fin.natAdd r j))) = 0 := by
        simp only [Ck, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, pow_zero,
          mul_one, src, Fin.append_right]
        rw [LinearMap.mem_ker.mp (v j).2, map_zero]
      rw [Finset.sum_range_succ', h0, Polynomial.monomial_zero_right, add_zero, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have hsrc : src (Fin.natAdd r j) = (v j).1 := by simp [src, Fin.append_right]
      rw [hsrc, Polynomial.monomial_mul_X]
  -- Evaluate N at 0: N(0) = diagonal (1, ..., 1, l, ..., l)!
  have hN0 : N.map (Polynomial.evalRingHom (0 : L)) =
      Matrix.diagonal (Fin.append (fun _ : Fin r => (1 : L)) (fun _ : Fin b => (l : L))) := by
    apply Matrix.ext; intro a c
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.diagonal_apply]
    refine Fin.addCases ?_ ?_ c
    · intro i
      simp only [N, M, Matrix.of_apply, Fin.addCases_left]
      change (Polynomial.evalRingHom (0 : L)) (∑ k ∈ Finset.range (l + 1),
        Polynomial.monomial k (φ a (Ck k (src (Fin.castAdd b i))))) = _
      rw [map_sum, Finset.sum_eq_single 0]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, pow_zero, mul_one,
          Ck, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero, src, Fin.append_left]
        have hw_eq : (X ^ l) (u i) = w (Fin.castAdd b i) := by simp [w, Fin.append_left]
        rw [hw_eq, hφ a (Fin.castAdd b i)]
        split_ifs with ha
        · subst ha; simp [Fin.append_left]
        · rfl
      · intro k _ hk0
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, zero_pow hk0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ l)) h
    · intro j
      simp only [N, Matrix.of_apply, Fin.addCases_right]
      change (Polynomial.evalRingHom (0 : L)) (∑ k ∈ Finset.range l,
        Polynomial.monomial k (φ a (Ck (k + 1) (v j).1))) = _
      rw [map_sum, Finset.sum_eq_single 0]
      · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, pow_zero, mul_one,
          zero_add, Ck, Nat.choose_one_right, pow_one, LinearMap.smul_apply, map_smul, smul_eq_mul]
        have hw_eq : (X ^ (l - 1) * Y) (v j).1 = w (Fin.natAdd r j) := by simp [w, Fin.append_right]
        rw [hw_eq, hφ a (Fin.natAdd r j)]
        split_ifs with ha
        · subst ha; simp [Fin.append_right]
        · ring
      · intro k _ hk0
        simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, zero_pow hk0]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Hence N.det.eval 0 = l^b ≠ 0, so M.det ≠ 0!
  have hN_det_ne : N.det ≠ 0 := by
    intro h0
    have hev : (Polynomial.evalRingHom (0 : L)) N.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det] at hev
    change (N.map (Polynomial.evalRingHom (0 : L))).det = 0 at hev
    rw [hN0, Matrix.det_diagonal, Fin.prod_univ_add] at hev
    simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hev
    exact pow_ne_zero b hlL hev
  have hM_det_ne : M.det ≠ 0 := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_add]
    simp only [D, Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_ne_zero hN_det_ne (pow_ne_zero b Polynomial.X_ne_zero)
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_of_isAlgClosed hM_det_ne
  refine ⟨t, ?_⟩
  -- Check M.map (eval t) has entries φ a (((X + t • Y)^l) (src c))
  have hpow : (X + t • Y) ^ l = ∑ k ∈ Finset.range (l + 1), t ^ k • Ck k := by
    have hcomm : Commute (t • Y) X := by
      unfold Commute SemiconjBy
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hXY]
    rw [add_comm X (t • Y), hcomm.add_pow]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [Ck]
    have hcomm_pow : Y ^ k * X ^ (l - k) = X ^ (l - k) * Y ^ k := by
      have hc : Commute Y X := hXY.symm
      exact (hc.pow_left k).pow_right (l - k)
    rw [smul_pow, Algebra.smul_mul_assoc, hcomm_pow]
    have hcast : (Nat.choose l k : Module.End L V) = (Nat.choose l k : L) • (1 : Module.End L V) := by
      apply LinearMap.ext; intro v
      change ((Nat.choose l k : ℕ) • (1 : Module.End L V)) v = ((Nat.choose l k : L) • (1 : Module.End L V)) v
      simp [Nat.cast_smul_eq_nsmul]
    rw [hcast, Algebra.mul_smul_comm, mul_one, smul_smul, smul_smul, mul_comm]
  have hM_eval : M.map (Polynomial.evalRingHom t) =
      Matrix.of (fun a c : Fin (r + b) => φ a (((X + t • Y) ^ l) (src c))) := by
    apply Matrix.ext; intro a c
    simp only [M, Matrix.map_apply, Matrix.of_apply, hpow, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm]
  have hdet_t : (Matrix.of (fun a c : Fin (r + b) => φ a (((X + t • Y) ^ l) (src c)))).det ≠ 0 := by
    rw [← hM_eval]
    change (RingHom.mapMatrix (Polynomial.evalRingHom t) M).det ≠ 0
    rw [← RingHom.map_det]
    exact ht
  exact finrank_range_ge_of_dual_det_ne_zero ((X + t • Y) ^ l) src φ hdet_t

/-! ## Helper 2: Frobenius endomorphism and descent from `AlgebraicClosure (ZMod p)` to `K` -/

private def frobPow (p : ℕ) [Fact p.Prime] {L : Type*} [CommRing L] [CharP L p] : ℕ → (L →+* L)
  | 0 => RingHom.id L
  | d + 1 => (frobenius L p).comp (frobPow p d)

private lemma frobPow_apply (p : ℕ) [Fact p.Prime] {L : Type*} [CommRing L] [CharP L p]
    (d : ℕ) (a : L) : frobPow p d a = a ^ (p ^ d) := by
  induction d with
  | zero => simp [frobPow]
  | succ d ih =>
    simp only [frobPow, RingHom.comp_apply, frobenius_def, ih, ← pow_mul, pow_succ]

private lemma frobPow_bijective {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [IsAlgClosed L]
    [CharP L p] (d : ℕ) : Function.Bijective (frobPow p d : L → L) := by
  constructor
  · exact RingHom.injective (frobPow p d : L →+* L)
  · intro a
    by_cases hd : d = 0
    · subst hd; exact ⟨a, by simp [frobPow]⟩
    · let P : Polynomial L := Polynomial.X ^ (p ^ d) - Polynomial.C a
      have hpd_pos : 0 < p ^ d := pow_pos (Fact.out : p.Prime).pos d
      have hdeg : P.degree ≠ 0 := by
        have h1 : (Polynomial.C a).degree < (Polynomial.X ^ (p ^ d) : Polynomial L).degree := by
          rw [Polynomial.degree_X_pow]
          exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hpd_pos)
        have hP : P.degree = (p ^ d : ℕ) := by
          dsimp only [P]
          rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
              Polynomial.degree_X_pow]
        rw [hP]
        intro h0
        have : p ^ d = 0 := WithBot.coe_injective h0
        omega
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hdeg
      refine ⟨b, ?_⟩
      rw [frobPow_apply]
      rw [Polynomial.IsRoot.def] at hb
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hb
      exact hb

private lemma frobPow_fixed_iff_mem_range {p d : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hd : 1 ≤ d)
    (ι : K →ₐ[ZMod p] AlgebraicClosure (ZMod p)) (a : AlgebraicClosure (ZMod p)) :
    a ^ (p ^ d) = a ↔ a ∈ Set.range ι := by
  classical
  let L := AlgebraicClosure (ZMod p)
  have h1_lt : 1 < p ^ d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  let P : Polynomial L := Polynomial.X ^ (p ^ d) - Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : Polynomial L => q.coeff (p ^ d)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, show p ^ d ≠ 1 by omega, sub_zero] at hc
    exact one_ne_zero hc
  have hP_deg : P.natDegree = p ^ d := by
    have hlt : (Polynomial.X : Polynomial L).degree < (Polynomial.X ^ (p ^ d) : Polynomial L).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr h1_lt
    have hd_eq : P.degree = (p ^ d : ℕ) := by
      dsimp only [P]
      rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg]),
          Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd_eq
  let S : Finset L := Finset.univ.image ι
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rw [← map_pow, ← hcard, FiniteField.pow_card]
  have hS_eq : S = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hS_sub
    have hcardS : S.card = p ^ d := by
      have hinj : Function.Injective (ι : K → L) := ι.toRingHom.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
    have hle1 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    omega
  have hmem_S : a ∈ S ↔ a ∈ Set.range ι := by
    simp [S]
  rw [← hmem_S, hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]

/-- Frobenius descent on `Fin c → L`: any `Frob_{p^d}`-invariant `L`-subspace `W ≤ (Fin c → L)`
is the `L`-span of `ι '' W_K` for a `K`-subspace `W_K ≤ (Fin c → K)` of the same dimension. -/
private lemma frob_descent_fin {p d c : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ d) (hd : 1 ≤ d)
    (ι : K →ₐ[ZMod p] AlgebraicClosure (ZMod p)) :
    let L := AlgebraicClosure (ZMod p)
    ∀ (W : Submodule L (Fin c → L)),
      (∀ v ∈ W, (fun i => (v i) ^ (p ^ d)) ∈ W) →
      ∃ WK : Submodule K (Fin c → K),
        Module.finrank K WK = Module.finrank L W ∧
        W = Submodule.span L ((fun (u : Fin c → K) (i : Fin c) => ι (u i)) '' (WK : Set (Fin c → K))) := by
  classical
  intro L W hW_frob
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  -- Strong induction on k = finrank L W
  suffices hmain : ∀ k : ℕ, ∀ (U : Submodule L (Fin c → L)),
      Module.finrank L U = k →
      (∀ v ∈ U, (fun i => (v i) ^ (p ^ d)) ∈ U) →
      ∃ UK : Submodule K (Fin c → K),
        Module.finrank K UK = k ∧
        U = Submodule.span L ((fun (u : Fin c → K) (i : Fin c) => ι (u i)) '' (UK : Set (Fin c → K))) by
    exact hmain (Module.finrank L W) W rfl hW_frob
  intro k
  induction k with
  | zero =>
    intro U hdim _
    have hU : U = ⊥ := Submodule.finrank_eq_zero.mp hdim
    refine ⟨⊥, by simp, ?_⟩
    rw [hU]
    symm
    rw [Submodule.span_eq_bot]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hu
    ext i; simp [hu]
  | succ k ih =>
    intro U hdim hU_frob
    have hU_ne : U ≠ ⊥ := by
      intro h0; rw [h0, finrank_bot] at hdim; omega
    -- Pick a nonzero vector v ∈ U minimizing support size |{i | v i ≠ 0}|
    let suppCard : (Fin c → L) → ℕ := fun v => (Finset.univ.filter fun i : Fin c => v i ≠ 0).card
    have hex_nz : ∃ n : ℕ, ∃ v ∈ U, v ≠ 0 ∧ suppCard v = n := by
      obtain ⟨v, hv, hvnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
      exact ⟨suppCard v, v, hv, hvnz, rfl⟩
    let minN := Nat.find hex_nz
    obtain ⟨v, hvU, hvnz, hv_card⟩ := Nat.find_spec hex_nz
    -- Pick i₀ with v i₀ ≠ 0 and rescale v' = (v i₀)⁻¹ • v
    have hi0_ex : ∃ i₀ : Fin c, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hvnz (funext hall)
    obtain ⟨i₀, hi0⟩ := hi0_ex
    let v' : Fin c → L := (v i₀)⁻¹ • v
    have hv'U : v' ∈ U := Submodule.smul_mem U _ hvU
    have hv'_i0 : v' i₀ = 1 := by simp [v', inv_mul_cancel₀ hi0]
    have hv'_supp : ∀ i, v' i ≠ 0 ↔ v i ≠ 0 := by
      intro i
      simp only [v', Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, inv_eq_zero, hi0, false_or]
    -- u = Frob(v') - v' ∈ U has strictly smaller support, hence u = 0!
    let u : Fin c → L := (fun i => (v' i) ^ (p ^ d)) - v'
    have huU : u ∈ U := Submodule.sub_mem U (hU_frob v' hv'U) hv'U
    have hu_zero : u = 0 := by
      by_contra hunz
      have hsub : (Finset.univ.filter fun i => u i ≠ 0) ⊂ (Finset.univ.filter fun i => v i ≠ 0) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, ?_⟩
          have hui0 : u i₀ = 0 := by simp [u, hv'_i0]
          simp [hui0]
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hvi0
          have hv'0 : v' i = 0 := by
            by_contra h; exact (hv'_supp i).mp h hvi0
          have hpd : p ^ d ≠ 0 := pow_ne_zero d (Fact.out : p.Prime).ne_zero
          have hui0 : u i = 0 := by simp [u, hv'0, zero_pow hpd]
          exact hi.2 hui0
      have hlt : suppCard u < minN := by
        change suppCard u < Nat.find hex_nz
        rw [← hv_card]
        exact Finset.card_lt_card hsub
      exact Nat.find_min hex_nz hlt ⟨u, huU, hunz, rfl⟩
    have hv'_fix : ∀ i, (v' i) ^ (p ^ d) = v' i := by
      intro i
      have h1 : u i = 0 := congr_fun hu_zero i
      exact sub_eq_zero.mp h1
    have hw0_ex : ∀ i : Fin c, ∃ a : K, ι a = v' i := fun i =>
      (frobPow_fixed_iff_mem_range hcard hd ι (v' i)).mp (hv'_fix i)
    choose w₀ hw0 using hw0_ex
    have hw0_i0 : w₀ i₀ = 1 :=
      ι.toRingHom.injective (by change ι (w₀ i₀) = ι 1; rw [hw0 i₀, hv'_i0, map_one])
    -- Define U' = {w ∈ U | w i₀ = 0}; prove U' is Frob-invariant and finrank U' = k
    let evalI0 : U →ₗ[L] L :=
      { toFun := fun x => x.1 i₀
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    have heval_surj : LinearMap.range evalI0 = ⊤ := by
      rw [eq_top_iff]
      intro a _
      exact ⟨a • ⟨v', hv'U⟩, by simp [evalI0, hv'_i0]⟩
    let U' : Submodule L (Fin c → L) := (LinearMap.ker evalI0).map U.subtype
    have hU'_mem : ∀ x : Fin c → L, x ∈ U' ↔ x ∈ U ∧ x i₀ = 0 := by
      intro x
      simp only [U', Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, evalI0,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨y, hyU⟩, hy0, rfl⟩; exact ⟨hyU, hy0⟩
      · rintro ⟨hxU, hx0⟩; exact ⟨⟨x, hxU⟩, hx0, rfl⟩
    have hU'_dim : Module.finrank L U' = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker evalI0
      rw [heval_surj, finrank_top, Module.finrank_self, hdim] at hrn
      have hmap_dim : Module.finrank L U' = Module.finrank L (LinearMap.ker evalI0) :=
        Submodule.finrank_map_subtype_eq U (LinearMap.ker evalI0)
      omega
    have hU'_frob : ∀ x ∈ U', (fun i => (x i) ^ (p ^ d)) ∈ U' := by
      intro x hx
      rcases (hU'_mem x).mp hx with ⟨hxU, hx0⟩
      refine (hU'_mem _).mpr ⟨hU_frob x hxU, ?_⟩
      simp [hx0, zero_pow (pow_ne_zero d (Fact.out : p.Prime).ne_zero)]
    obtain ⟨U'K, hU'K_dim, hU'K_span⟩ := ih U' hU'_dim hU'_frob
    -- Every u ∈ U'K satisfies u i₀ = 0
    have hU'K_i0 : ∀ x ∈ U'K, x i₀ = 0 := by
      intro x hx
      have hmem : (fun i => ι (x i)) ∈ U' := by
        rw [hU'K_span]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      have h0 := ((hU'_mem _).mp hmem).2
      exact ι.injective (by simpa using h0)
    -- Set UK = K • w₀ ⊔ U'K
    let UK : Submodule K (Fin c → K) := Submodule.span K {w₀} ⊔ U'K
    refine ⟨UK, ?_, ?_⟩
    · have hdisj : Disjoint (Submodule.span K {w₀}) U'K := by
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        rcases Submodule.mem_span_singleton.mp hx1 with ⟨a, rfl⟩
        have h0 := hU'K_i0 (a • w₀) hx2
        simp only [Pi.smul_apply, hw0_i0, smul_eq_mul, mul_one] at h0
        simp [h0]
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {w₀}) U'K
      rw [hdisj.eq_bot, finrank_bot, add_zero, hU'K_dim] at hdim_sup
      have hw0_nz : w₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← hw0_i0, h0]; rfl)
      rw [finrank_span_singleton hw0_nz] at hdim_sup
      change Module.finrank K ↥(Submodule.span K {w₀} ⊔ U'K) = k + 1
      omega
    · apply le_antisymm
      · intro x hxU
        have hx' : x - (x i₀) • v' ∈ U' := by
          refine (hU'_mem _).mpr ⟨Submodule.sub_mem U hxU (Submodule.smul_mem U _ hv'U), ?_⟩
          simp [hv'_i0]
        have hx'_span : x - (x i₀) • v' ∈ Submodule.span L
            ((fun (u : Fin c → K) (i : Fin c) => ι (u i)) '' (UK : Set (Fin c → K))) := by
          rw [hU'K_span] at hx'
          exact Submodule.span_mono (Set.image_mono (le_sup_right : U'K ≤ UK)) hx'
        have hv'_span : (x i₀) • v' ∈ Submodule.span L
            ((fun (u : Fin c → K) (i : Fin c) => ι (u i)) '' (UK : Set (Fin c → K))) := by
          apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨w₀, Submodule.mem_sup_left (Submodule.subset_span rfl), ?_⟩
          ext i; exact hw0 i
        have hadd := Submodule.add_mem _ hx'_span hv'_span
        rwa [sub_add_cancel] at hadd
      · rw [Submodule.span_le]
        rintro _ ⟨x, hxUK, rfl⟩
        rcases Submodule.mem_sup.mp hxUK with ⟨y, hy, z, hz, rfl⟩
        change (fun i => ι ((y + z) i)) ∈ U
        have hfun : (fun i => ι ((y + z) i)) = (fun i => ι (y i)) + (fun i => ι (z i)) := by
          ext i; simp [map_add]
        rw [hfun]
        apply Submodule.add_mem
        · rcases Submodule.mem_span_singleton.mp hy with ⟨a, rfl⟩
          have hsmul : (fun i => ι ((a • w₀) i)) = ι a • v' := by
            ext i; simp [map_mul, hw0 i]
          rw [hsmul]
          exact Submodule.smul_mem U _ hv'U
        · have hz' : (fun i => ι (z i)) ∈ U' := by
            rw [hU'K_span]; exact Submodule.subset_span ⟨z, hz, rfl⟩
          exact ((hU'_mem _).mp hz').1

/-! ## Helper 3: Base change of subspaces and linear maps along a field embedding `ι : K →+* L` -/

private lemma finrank_span_map_eq {K L : Type*} [Field K] [Field L] (ι : K →+* L) {n : ℕ}
    (S : Submodule K (Fin n → K)) :
    Module.finrank L (Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι (u i)) '' (S : Set (Fin n → K)))) =
      Module.finrank K S := by
  classical
  let s := Module.finrank K S
  let bS : Module.Basis (Fin s) K S := Module.finBasis K S
  let vL : Fin s → (Fin n → L) := fun j i => ι ((bS j).1 i)
  have hspan_eq : Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι (u i)) '' (S : Set (Fin n → K))) =
      Submodule.span L (Set.range vL) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨u, huS, rfl⟩
      have hu_eq : (⟨u, huS⟩ : S) = ∑ j : Fin s, (bS.repr ⟨u, huS⟩ j) • bS j :=
        (bS.sum_repr ⟨u, huS⟩).symm
      have hvec : (fun i => ι (u i)) = ∑ j : Fin s, ι (bS.repr ⟨u, huS⟩ j) • vL j := by
        ext i
        have hi : u i = ∑ j : Fin s, (bS.repr ⟨u, huS⟩ j) * (bS j).1 i := by
          have h1 := congr_arg (fun x : S => x.1 i) hu_eq
          rw [Submodule.coe_sum, Finset.sum_apply] at h1
          simpa [smul_eq_mul] using h1
        rw [hi, map_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        simp [vL, map_mul]
      change (fun i => ι (u i)) ∈ _
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨(bS j).1, (bS j).2, rfl⟩
  have hind : LinearIndependent L vL := by
    let A : Matrix (Fin n) (Fin s) K := Matrix.of fun i j => (bS j).1 i
    have hA_ker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro g hg
      have hcomb : ∑ j : Fin s, g j • bS j = 0 := by
        apply Subtype.ext
        ext i
        have hi := congr_fun (LinearMap.mem_ker.mp hg) i
        rw [ZeroMemClass.coe_zero, Submodule.coe_sum, Finset.sum_apply]
        simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      ext j
      exact Fintype.linearIndependent_iff.mp bS.linearIndependent g hcomb j
    have hspan_rows : Submodule.span K (Set.range fun i : Fin n => A i) = ⊤ := by
      by_contra hne
      let SR := Submodule.span K (Set.range fun i : Fin n => A i)
      have hdimQ : 0 < Module.finrank K ((Fin s → K) ⧸ SR) := by
        have hq := Submodule.finrank_quotient_add_finrank SR
        have hlt : Module.finrank K SR < Module.finrank K (Fin s → K) := by
          have hle := Submodule.finrank_le SR
          have hne_fin : Module.finrank K SR ≠ Module.finrank K (Fin s → K) :=
            fun heq => hne (Submodule.eq_top_of_finrank_eq heq)
          omega
        omega
      let bQ := Module.finBasis K ((Fin s → K) ⧸ SR)
      let φ : (Fin s → K) →ₗ[K] K := (bQ.coord ⟨0, hdimQ⟩).comp SR.mkQ
      let v : Fin s → K := fun j => φ (Pi.single j 1)
      have hv_nz : v ≠ 0 := by
        intro h0
        have hφ0 : φ = 0 := by
          apply LinearMap.ext; intro u
          have hu : u = ∑ j : Fin s, u j • Pi.single j (1 : K) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hu, map_sum]
          apply Finset.sum_eq_zero; intro j _
          rw [map_smul, show φ (Pi.single j 1) = v j from rfl, h0]; simp
        have h1 : φ (Quotient.out (bQ ⟨0, hdimQ⟩)) = 1 := by
          simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
          have hout : Submodule.Quotient.mk (Quotient.out (bQ ⟨0, hdimQ⟩)) = bQ ⟨0, hdimQ⟩ :=
            Quotient.out_eq _
          rw [hout, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
        rw [hφ0, LinearMap.zero_apply] at h1
        exact zero_ne_one h1
      have hv_ker : v ∈ LinearMap.ker (Matrix.mulVecLin A) := by
        rw [LinearMap.mem_ker]
        ext i
        have hAi : A i ∈ SR := Submodule.subset_span ⟨i, rfl⟩
        have hφAi : φ (A i) = 0 := by
          simp [φ, (Submodule.Quotient.mk_eq_zero SR).mpr hAi]
        have hexp : A i = ∑ j : Fin s, A i j • Pi.single j (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hexp, map_sum] at hφAi
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, v] using hφAi
      rw [hA_ker, Submodule.mem_bot] at hv_ker
      exact hv_nz hv_ker
    obtain ⟨sRow, hsRow_sub, hsRow_span, hsRow_ind⟩ :=
      exists_linearIndependent K (Set.range fun i : Fin n => A i)
    have hfin_row : sRow.Finite := (Set.finite_range _).subset hsRow_sub
    letI : Fintype sRow := hfin_row.fintype
    have hcard_row : Fintype.card sRow = s := by
      have h1 := finrank_span_eq_card hsRow_ind
      rw [Subtype.range_coe, hsRow_span, hspan_rows, finrank_top, Module.finrank_pi_fintype] at h1
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      exact h1.symm
    let eRow : Fin s ≃ sRow := (Fintype.equivFinOfCardEq hcard_row).symm
    choose rowIdx hrowIdx using fun i : Fin s => hsRow_sub (eRow i).2
    have hrow_ind : LinearIndependent K (fun i : Fin s => A (rowIdx i)) := by
      have hfun : (fun i : Fin s => A (rowIdx i)) = (fun x : sRow => x.1) ∘ eRow :=
        funext fun i => hrowIdx i
      rw [hfun]; exact hsRow_ind.comp eRow eRow.injective
    let subA : Matrix (Fin s) (Fin s) K := Matrix.of fun i j => A (rowIdx i) j
    have hdet_ne : subA.det ≠ 0 := by
      intro hdet0
      have hdetT : subA.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
      have hker_ne : LinearMap.ker (Matrix.mulVecLin subA.transpose) ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (Matrix.mulVecLin subA.transpose) := LinearMap.ker_eq_bot.mp hbot
        have hbij : Function.Bijective (Matrix.mulVecLin subA.transpose) :=
          ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        let eLin := LinearEquiv.ofBijective _ hbij
        let Bmat := LinearMap.toMatrix' eLin.symm.toLinearMap
        have hmul : subA.transpose * Bmat = 1 := by
          apply Matrix.toLin'.injective
          apply LinearMap.ext; intro v
          have h1 : (Matrix.toLin' (subA.transpose * Bmat)) v =
              Matrix.mulVecLin subA.transpose (eLin.symm v) := by
            rw [Matrix.toLin'_mul, LinearMap.comp_apply]
            congr 1; simp [Bmat]
          rw [h1]
          have h2 : Matrix.mulVecLin subA.transpose (eLin.symm v) = v := eLin.apply_symm_apply v
          rw [h2]; simp
        have hunit : IsUnit subA.transpose := isUnit_iff_exists_inv.mpr ⟨Bmat, hmul⟩
        exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdetT
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      apply hv_ne; ext i
      have hcomb : ∑ a : Fin s, v a • A (rowIdx a) = 0 := by
        ext j
        have hj := congr_fun (LinearMap.mem_ker.mp hv_mem) j
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hj
        simpa [subA, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hj
      exact Fintype.linearIndependent_iff.mp hrow_ind v hcomb i
    have hdetL : (subA.map ι).det ≠ 0 := by
      change (RingHom.mapMatrix ι subA).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero ι).mpr hdet_ne
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : Matrix.mulVec (subA.map ι) g = 0 := by
      ext i
      have hi := congr_fun hg (rowIdx i)
      simpa [subA, A, vL, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    have hg0 : g = 0 := by
      have h1 : Matrix.mulVec (subA.map ι)⁻¹ (Matrix.mulVec (subA.map ι) g) = 0 := by
        rw [hmul, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetL),
          Matrix.one_mulVec] at h1
      exact h1
    exact congr_fun hg0
  rw [hspan_eq, finrank_span_eq_card hind, Fintype.card_fin]

private lemma extSub_ker {K L : Type*} [Field K] [Field L] (ι : K →+* L) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι (u i)) ''
      (LinearMap.ker (Matrix.mulVecLin M) : Set (Fin n → K))) =
      LinearMap.ker (Matrix.mulVecLin (M.map ι)) := by
  have hle : Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι (u i)) ''
      (LinearMap.ker (Matrix.mulVecLin M) : Set (Fin n → K))) ≤
      LinearMap.ker (Matrix.mulVecLin (M.map ι)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    have hi := congr_fun (LinearMap.mem_ker.mp hu) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
    have hsum : ∑ j : Fin n, M i j * u j = 0 := hi
    have hmap := congr_arg ι hsum
    rw [map_sum, map_zero] at hmap
    simpa [map_mul] using hmap
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_map_eq ι]
  have hrange_eq : Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι (u i)) ''
      (LinearMap.range (Matrix.mulVecLin M) : Set (Fin n → K))) =
      LinearMap.range (Matrix.mulVecLin (M.map ι)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨fun j => ι (u j), ?_⟩
      ext i
      simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    · rintro _ ⟨v, rfl⟩
      have hv : Matrix.mulVecLin (M.map ι) v =
          ∑ j : Fin n, v j • (fun i => ι (Matrix.mulVecLin M (Pi.single j 1) i)) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, LinearMap.mem_range_self _ _, rfl⟩)
  have hrk : Module.finrank L (LinearMap.range (Matrix.mulVecLin (M.map ι))) =
      Module.finrank K (LinearMap.range (Matrix.mulVecLin M)) := by
    rw [← hrange_eq, finrank_span_map_eq ι]
  have hrnK := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have hrnL := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (M.map ι))
  rw [Module.finrank_pi_fintype] at hrnK hrnL
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hrnK hrnL
  omega

/-- Semilinear image of a subspace of `Fin c → L` under coordinatewise `Frob_{p^d}` has the same finrank. -/
private def frobSub {p d c : ℕ} [Fact p.Prime] {L : Type*} [Field L] [IsAlgClosed L] [CharP L p]
    (W : Submodule L (Fin c → L)) : Submodule L (Fin c → L) where
  carrier := {v | ∃ w ∈ W, (fun i => frobPow p d (w i)) = v}
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, Submodule.add_mem W hu hv, ?_⟩
    ext i; simp [map_add]
  zero_mem' := ⟨0, Submodule.zero_mem W, by ext i; simp⟩
  smul_mem' := by
    rintro a _ ⟨u, hu, rfl⟩
    obtain ⟨b, hb⟩ := (frobPow_bijective (p := p) (L := L) d).2 a
    refine ⟨b • u, Submodule.smul_mem W b hu, ?_⟩
    ext i; simp [map_mul, hb]

private lemma finrank_frobSub {p d c : ℕ} [Fact p.Prime] {L : Type*} [Field L] [IsAlgClosed L]
    [CharP L p] (W : Submodule L (Fin c → L)) :
    Module.finrank L (frobSub (p := p) (d := d) W) = Module.finrank L W := by
  classical
  let s := Module.finrank L W
  let bW : Module.Basis (Fin s) L W := Module.finBasis L W
  let σ : L →+* L := frobPow p d
  have hbij := frobPow_bijective (p := p) (L := L) d
  let vF : Fin s → ↥(frobSub (p := p) (d := d) W) := fun j =>
    ⟨fun i => σ ((bW j).1 i), ⟨(bW j).1, (bW j).2, rfl⟩⟩
  have hind : LinearIndependent L vF := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg_ex : ∀ j : Fin s, ∃ a : L, σ a = g j := fun j => hbij.2 (g j)
    choose a ha using hg_ex
    have hcomb : ∑ j : Fin s, a j • bW j = 0 := by
      apply Subtype.ext
      ext i
      have hi := congr_arg (fun x : ↥(frobSub (p := p) (d := d) W) => x.1 i) hg
      rw [ZeroMemClass.coe_zero, Submodule.coe_sum, Finset.sum_apply] at hi
      apply hbij.1
      rw [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Submodule.coe_sum, Finset.sum_apply, map_sum]
      have h1 : (∑ j : Fin s, (frobPow p d) ((a j • bW j).1 i)) =
          ∑ j : Fin s, g j * (frobPow p d) ((bW j).1 i) := by
        apply Finset.sum_congr rfl
        intro j _
        change (frobPow p d) (a j * (bW j).1 i) = g j * (frobPow p d) ((bW j).1 i)
        rw [map_mul, ← ha j]
      rw [h1]
      simpa [vF, σ] using hi
    intro j
    rw [← ha j, Fintype.linearIndependent_iff.mp bW.linearIndependent a hcomb j, map_zero]
  have hspan : Submodule.span L (Set.range vF) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, w, hwW, rfl⟩ _
    have hw_eq : (⟨w, hwW⟩ : W) = ∑ j : Fin s, (bW.repr ⟨w, hwW⟩ j) • bW j :=
      (bW.sum_repr ⟨w, hwW⟩).symm
    have hv_eq : (⟨fun i => σ (w i), ⟨w, hwW, rfl⟩⟩ : ↥(frobSub (p := p) (d := d) W)) =
        ∑ j : Fin s, σ (bW.repr ⟨w, hwW⟩ j) • vF j := by
      apply Subtype.ext
      ext i
      have hi : w i = ∑ j : Fin s, (bW.repr ⟨w, hwW⟩ j) * (bW j).1 i := by
        have h1 := congr_arg (fun x : W => x.1 i) hw_eq
        rw [Submodule.coe_sum, Finset.sum_apply] at h1
        simpa [smul_eq_mul] using h1
      change σ (w i) = (∑ j : Fin s, σ (bW.repr ⟨w, hwW⟩ j) • vF j).1 i
      rw [Submodule.coe_sum, Finset.sum_apply, hi, map_sum]
      apply Finset.sum_congr rfl
      intro j _; simp [vF, map_mul]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h1 := finrank_span_eq_card hind
  rw [hspan, finrank_top, Fintype.card_fin] at h1
  exact h1

/-! ## Helper 4: Supermodularity & unique largest maximizer on a finite-dimensional space -/

/-- Supermodularity + uniqueness of largest maximizer for `W ↦ dim W - dim (J W)` on `Fin c → L`. -/
private lemma exists_unique_max_subspace {L : Type*} [Field L] {c : ℕ} {ιG : Type*}
    [Fintype ιG] (ops : ιG → Module.End L (Fin c → L))
    (W₀ : Submodule L (Fin c → L)) :
    let Jmap : Submodule L (Fin c → L) → Submodule L (Fin c → L) :=
      fun W => ⨆ g : ιG, W.map (ops g)
    let f : Submodule L (Fin c → L) → ℤ :=
      fun W => (Module.finrank L W : ℤ) - (Module.finrank L (Jmap W) : ℤ)
    ∃ Wmax : Submodule L (Fin c → L),
      f W₀ ≤ f Wmax ∧
      (∀ W : Submodule L (Fin c → L), f W ≤ f Wmax) ∧
      (∀ W : Submodule L (Fin c → L), f W = f Wmax → W ≤ Wmax) := by
  classical
  intro Jmap f
  -- Every f W is bounded above by c
  have hf_bdd : ∀ W : Submodule L (Fin c → L), f W ≤ (c : ℤ) := by
    intro W
    have h1 : Module.finrank L W ≤ c := by
      have := Submodule.finrank_le W
      rw [Module.finrank_pi_fintype] at this
      simpa using this
    dsimp only [f]
    omega
  -- Supermodularity of f: f (W₁ ⊔ W₂) + f (W₁ ⊓ W₂) ≥ f W₁ + f W₂
  have hsuper : ∀ W₁ W₂ : Submodule L (Fin c → L),
      f W₁ + f W₂ ≤ f (W₁ ⊔ W₂) + f (W₁ ⊓ W₂) := by
    intro W₁ W₂
    have hdimW := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    have hJsup : Jmap (W₁ ⊔ W₂) = Jmap W₁ ⊔ Jmap W₂ := by
      dsimp only [Jmap]
      simp_rw [Submodule.map_sup]
      exact iSup_sup_eq
    have hJinf : Jmap (W₁ ⊓ W₂) ≤ Jmap W₁ ⊓ Jmap W₂ := by
      apply le_inf
      · apply iSup_le; intro g; exact le_iSup_of_le g (Submodule.map_mono inf_le_left)
      · apply iSup_le; intro g; exact le_iSup_of_le g (Submodule.map_mono inf_le_right)
    have hdimJ := Submodule.finrank_sup_add_finrank_inf_eq (Jmap W₁) (Jmap W₂)
    have hle_inf := Submodule.finrank_mono hJinf
    dsimp only [f]
    rw [hJsup]
    omega
  -- Maximize f(W) + c (a natural number in {0, ..., 2*c})
  have hf_ge : ∀ W : Submodule L (Fin c → L), -(c : ℤ) ≤ f W := by
    intro W
    have h1 : Module.finrank L (Jmap W) ≤ c := by
      have := Submodule.finrank_le (Jmap W)
      rw [Module.finrank_pi_fintype] at this
      simpa using this
    dsimp only [f]
    omega
  let vals : Set ℕ := {m : ℕ | ∃ W : Submodule L (Fin c → L), (m : ℤ) = f W + (c : ℤ)}
  have hvals_ne : vals.Nonempty := ⟨(f W₀ + (c : ℤ)).toNat, W₀, by
    have := hf_ge W₀; omega⟩
  have hvals_bdd : BddAbove vals := ⟨2 * c, by
    rintro m ⟨W, hm⟩
    have := hf_bdd W
    omega⟩
  let Mnat := sSup vals
  have hM_mem : Mnat ∈ vals := Nat.sSup_mem hvals_ne hvals_bdd
  have hM_max : ∀ W : Submodule L (Fin c → L), f W + (c : ℤ) ≤ (Mnat : ℤ) := by
    intro W
    have h1 : (f W + (c : ℤ)).toNat ∈ vals := ⟨W, by have := hf_ge W; omega⟩
    have hle : (f W + (c : ℤ)).toNat ≤ Mnat := le_csSup hvals_bdd h1
    have := hf_ge W
    omega
  -- Among maximizers of f, choose one of maximal dimension!
  let dims : Set ℕ := {k : ℕ | ∃ W : Submodule L (Fin c → L),
    f W + (c : ℤ) = (Mnat : ℤ) ∧ Module.finrank L W = k}
  have hdims_ne : dims.Nonempty := by
    rcases hM_mem with ⟨W, hW⟩
    exact ⟨Module.finrank L W, W, hW.symm, rfl⟩
  have hdims_bdd : BddAbove dims := ⟨c, by
    rintro k ⟨W, _, rfl⟩
    have := Submodule.finrank_le W
    rw [Module.finrank_pi_fintype] at this
    simpa using this⟩
  obtain ⟨Wmax, hWmax_f, hWmax_dim⟩ := Nat.sSup_mem hdims_ne hdims_bdd
  refine ⟨Wmax, ?_, ?_, ?_⟩
  · have := hM_max W₀; omega
  · intro W; have := hM_max W; omega
  · intro W hWf
    have hWf' : f W + (c : ℤ) = (Mnat : ℤ) := by omega
    have hsup_le := hM_max (W ⊔ Wmax)
    have hinf_le := hM_max (W ⊓ Wmax)
    have hs := hsuper W Wmax
    have hsup_eq : f (W ⊔ Wmax) + (c : ℤ) = (Mnat : ℤ) := by omega
    have hdim_sup_le : Module.finrank L ↥(W ⊔ Wmax) ≤ Module.finrank L Wmax := by
      rw [hWmax_dim]
      exact le_csSup hdims_bdd ⟨W ⊔ Wmax, hsup_eq, rfl⟩
    have heq : Wmax = W ⊔ Wmax :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (le_antisymm (Submodule.finrank_mono le_sup_right) hdim_sup_le)
    rw [heq]
    exact le_sup_left

/-! ## Helper 5: Group algebra base-change map `mapGroupAlg` and basis-matrix helpers -/

private lemma finsupp_sum_apply_aux {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → (α →₀ β)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private def mapGroupAlg {p h : ℕ} [Fact p.Prime] {K L : Type*} [CommRing K] [CommRing L]
    (ι : K →+* L) : GroupAlg K p h →+* GroupAlg L p h where
  toFun x := ∑ g : ElemAb p h, AddMonoidAlgebra.single g (ι (x.coeff g))
  map_one' := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def, Finset.sum_eq_single (0 : ElemAb p h)]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro g _ hg; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hg]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  map_mul' x y := by
    have hcoeff : ∀ (a : GroupAlg K p h) (g : ElemAb p h),
        (∑ u : ElemAb p h, AddMonoidAlgebra.single u (ι (a.coeff u))).coeff g = ι (a.coeff g) := by
      intro a g
      rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux, Finset.sum_eq_single g]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro u _ hug; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hug]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hexp : ∀ (a : GroupAlg K p h),
        a = ∑ g : ElemAb p h, AddMonoidAlgebra.single g (a.coeff g) := by
      intro a; ext g
      rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux, Finset.sum_eq_single g]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro u _ hug; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hug]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmul_sum : (∑ u : ElemAb p h, AddMonoidAlgebra.single u (ι (x.coeff u))) *
        (∑ v : ElemAb p h, AddMonoidAlgebra.single v (ι (y.coeff v))) =
        ∑ u : ElemAb p h, ∑ v : ElemAb p h, AddMonoidAlgebra.single (u + v) (ι (x.coeff u * y.coeff v)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [AddMonoidAlgebra.single_mul_single, map_mul]
    rw [hmul_sum]
    ext g
    rw [hcoeff (x * y) g]
    have hxy : (x * y).coeff g = ∑ u : ElemAb p h, ∑ v : ElemAb p h,
        if u + v = g then x.coeff u * y.coeff v else 0 := by
      conv_lhs => rw [hexp x, hexp y]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single]
      rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
      apply Finset.sum_congr rfl
      intro u _
      rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
      apply Finset.sum_congr rfl
      intro v _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : u + v = g
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hxy, map_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
    apply Finset.sum_congr rfl
    intro u _
    rw [map_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux]
    apply Finset.sum_congr rfl
    intro v _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : u + v = g
    · subst h; simp
    · simp [h, Ne.symm h]
  map_zero' := by simp
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    simp [AddMonoidAlgebra.single_add, map_add]

private lemma mapGroupAlg_coeff {p h : ℕ} [Fact p.Prime] {K L : Type*} [CommRing K] [CommRing L]
    (ι : K →+* L) (x : GroupAlg K p h) (g : ElemAb p h) :
    (mapGroupAlg ι x).coeff g = ι (x.coeff g) := by
  change (∑ u : ElemAb p h, AddMonoidAlgebra.single u (ι (x.coeff u))).coeff g = ι (x.coeff g)
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply_aux, Finset.sum_eq_single g]
  · simp [AddMonoidAlgebra.coeff_single]
  · intro u _ hug; simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hug]
  · intro h0; exact absurd (Finset.mem_univ _) h0

private lemma mapGroupAlg_single {p h : ℕ} [Fact p.Prime] {K L : Type*} [CommRing K] [CommRing L]
    (ι : K →+* L) (g : ElemAb p h) (a : K) :
    mapGroupAlg (p := p) (h := h) ι (AddMonoidAlgebra.single g a) =
      AddMonoidAlgebra.single g (ι a) := by
  ext g'
  rw [mapGroupAlg_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

private lemma mapGroupAlg_augDiff {p h : ℕ} [Fact p.Prime] {K L : Type*} [CommRing K] [CommRing L]
    (ι : K →+* L) (g : ElemAb p h) :
    mapGroupAlg (p := p) (h := h) ι (augDiff K p h g) = augDiff L p h g := by
  unfold augDiff
  rw [map_sub, mapGroupAlg_single, map_one, map_one]

private lemma augHom_eq_sum_coeff {p h : ℕ} [Fact p.Prime] {F : Type*} [CommRing F]
    (y : GroupAlg F p h) :
    augHom F p h y = ∑ g : ElemAb p h, y.coeff g := by
  classical
  have hy : y = ∑ g : ElemAb p h, y.coeff g • AddMonoidAlgebra.single g (1 : F) := by
    ext g; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
  conv_lhs => rw [hy]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_smul]
  change y.coeff g * (AddMonoidAlgebra.lift F F (ElemAb p h) 1) (AddMonoidAlgebra.single g 1) = y.coeff g
  simp [AddMonoidAlgebra.lift_single]

private lemma mapGroupAlg_mem_augIdeal {p h : ℕ} [Fact p.Prime] {K L : Type*} [CommRing K]
    [CommRing L] (ι : K →+* L) {x : GroupAlg K p h} (hx : x ∈ augIdeal K p h) :
    mapGroupAlg ι x ∈ augIdeal L p h := by
  classical
  have h1 : augHom K p h x = 0 := RingHom.mem_ker.mp hx
  rw [augIdeal, RingHom.mem_ker]
  change augHom L p h (mapGroupAlg ι x) = 0
  rw [augHom_eq_sum_coeff]
  simp_rw [mapGroupAlg_coeff, ← map_sum, ← augHom_eq_sum_coeff, h1, map_zero]

private lemma mulVecLin_toMatrix_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (bF : Module.Basis (Fin n) F V) (T : Module.End F V) :
    Matrix.mulVecLin (LinearMap.toMatrix bF bF T) =
      bF.equivFun.toLinearMap.comp (T.comp bF.equivFun.symm.toLinearMap) := by
  apply LinearMap.ext; intro u; ext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_apply,
      Module.Basis.equivFun_symm_apply, map_sum, map_sum, finsupp_sum_apply_aux]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, LinearMap.toMatrix_apply, smul_apply, smul_eq_mul, mul_comm]

private lemma ker_mulVecLin_toMatrix {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (bF : Module.Basis (Fin n) F V) (T : Module.End F V) :
    LinearMap.ker (Matrix.mulVecLin (LinearMap.toMatrix bF bF T)) =
      (LinearMap.ker T).map bF.equivFun.toLinearMap := by
  rw [mulVecLin_toMatrix_eq]
  ext u
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mem_map]
  constructor
  · intro hu
    exact ⟨bF.equivFun.symm u, bF.equivFun.injective (by simpa using hu), bF.equivFun.apply_symm_apply u⟩
  · rintro ⟨v, hv, rfl⟩
    rw [LinearEquiv.symm_apply_apply, hv, map_zero]

private lemma map_actExt_equivFun {p h n : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (bF : Module.Basis (Fin n) F (TensorProduct (ZMod p) F B))
    (a : GroupAlg F p h) (S : Submodule F (TensorProduct (ZMod p) F B)) :
    (S.map (actExt F B a)).map bF.equivFun.toLinearMap =
      (S.map bF.equivFun.toLinearMap).map
        (Matrix.mulVecLin (LinearMap.toMatrix bF bF (actExt F B a))) := by
  rw [mulVecLin_toMatrix_eq]
  ext u
  simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨bF.equivFun v, ⟨v, hv, rfl⟩, by rw [LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨actExt F B a v, ⟨v, hv, rfl⟩, by rw [LinearEquiv.symm_apply_apply]⟩

private lemma codim_inf_le_cut {p h : ℕ} [Fact p.Prime]
    (H₁ H₂ : Submodule (ZMod p) (ElemAb p h)) :
    Module.finrank (ZMod p) (ElemAb p h ⧸ (H₁ ⊓ H₂)) ≤
      Module.finrank (ZMod p) (ElemAb p h ⧸ H₁) + Module.finrank (ZMod p) (ElemAb p h ⧸ H₂) := by
  let f : ElemAb p h →ₗ[ZMod p] (ElemAb p h ⧸ H₁) × (ElemAb p h ⧸ H₂) :=
    H₁.mkQ.prod H₂.mkQ
  have hker : LinearMap.ker f = H₁ ⊓ H₂ := by
    ext g
    simp [f]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hq := Submodule.finrank_quotient_add_finrank (H₁ ⊓ H₂)
  rw [hker] at hrn
  have hle : Module.finrank (ZMod p) (LinearMap.range f) ≤
      Module.finrank (ZMod p) ((ElemAb p h ⧸ H₁) × (ElemAb p h ⧸ H₂)) :=
    Submodule.finrank_le _
  rw [Module.finrank_prod] at hle
  omega

private lemma descend_from_coord_model {p h d c : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (hcardK : Fintype.card K = p ^ d) (hd_pos : 1 ≤ d)
    (ι : K →ₐ[ZMod p] AlgebraicClosure (ZMod p))
    (M_g : ElemAb p h → Matrix (Fin c) (Fin c) K) (δ : ℕ)
    (W₀ : Submodule (AlgebraicClosure (ZMod p)) (Fin c → AlgebraicClosure (ZMod p)))
    (hW₀_bound : (c : ℤ) - 2 * (δ : ℤ) ≤
      (Module.finrank (AlgebraicClosure (ZMod p)) W₀ : ℤ) -
      (Module.finrank (AlgebraicClosure (ZMod p))
        ↥(⨆ g : ElemAb p h, W₀.map (Matrix.mulVecLin ((M_g g).map ι.toRingHom))) : ℤ))
    (hT_comm : ∀ g₁ g₂ : ElemAb p h,
      Matrix.mulVecLin ((M_g g₁).map ι.toRingHom) * Matrix.mulVecLin ((M_g g₂).map ι.toRingHom) =
      Matrix.mulVecLin ((M_g g₂).map ι.toRingHom) * Matrix.mulVecLin ((M_g g₁).map ι.toRingHom))
    (hG_inv : ∀ g : ElemAb p h,
      (1 + Matrix.mulVecLin ((M_g g).map ι.toRingHom)) *
        (1 + Matrix.mulVecLin ((M_g (-g)).map ι.toRingHom)) = 1 ∧
      (1 + Matrix.mulVecLin ((M_g (-g)).map ι.toRingHom)) *
        (1 + Matrix.mulVecLin ((M_g g).map ι.toRingHom)) = 1) :
    ∃ WK_fin : Submodule K (Fin c → K),
      (∀ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g)) ≤ WK_fin) ∧
      (c - Module.finrank K WK_fin) +
        Module.finrank K ↥(⨆ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g))) ≤ 2 * δ := by
  classical
  let L := AlgebraicClosure (ZMod p)
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  let T_g : ElemAb p h → Module.End L (Fin c → L) := fun g =>
    Matrix.mulVecLin ((M_g g).map ι.toRingHom)
  let Jmap : Submodule L (Fin c → L) → Submodule L (Fin c → L) :=
    fun W => ⨆ g : ElemAb p h, W.map (T_g g)
  obtain ⟨Wmax, hWmax_ge, _, hWmax_uniq⟩ := exists_unique_max_subspace T_g W₀
  have hWmax_bd : (c : ℤ) - 2 * (δ : ℤ) ≤ (Module.finrank L Wmax : ℤ) - (Module.finrank L (Jmap Wmax) : ℤ) :=
    le_trans hW₀_bound hWmax_ge
  have hWmax_E : ∀ g : ElemAb p h, Wmax.map (T_g g) ≤ Wmax := by
    intro g
    let G_op : Module.End L (Fin c → L) := 1 + T_g g
    let G_inv : Module.End L (Fin c → L) := 1 + T_g (-g)
    let eG : (Fin c → L) ≃ₗ[L] (Fin c → L) :=
      LinearEquiv.ofLinear G_op G_inv (hG_inv g).1 (hG_inv g).2
    have hdim1 : Module.finrank L (Wmax.map G_op) = Module.finrank L Wmax :=
      LinearEquiv.finrank_map_eq eG Wmax
    have hJmap_G : Jmap (Wmax.map G_op) = (Jmap Wmax).map G_op := by
      dsimp only [Jmap]
      rw [Submodule.map_iSup]
      apply iSup_congr
      intro g'
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      dsimp only [G_op]
      change T_g g' * (1 + T_g g) = (1 + T_g g) * T_g g'
      rw [mul_add, add_mul, mul_one, one_mul, hT_comm g' g]
    have hdim2 : Module.finrank L (Jmap (Wmax.map G_op)) = Module.finrank L (Jmap Wmax) := by
      rw [hJmap_G]
      exact LinearEquiv.finrank_map_eq eG (Jmap Wmax)
    have hle_G : Wmax.map G_op ≤ Wmax := by
      apply hWmax_uniq (Wmax.map G_op)
      dsimp only
      rw [hdim1, hdim2]
    rintro _ ⟨v, hv, rfl⟩
    have hvG : G_op v ∈ Wmax := hle_G ⟨v, hv, rfl⟩
    have heq : T_g g v = G_op v - v := by simp [G_op]
    rw [heq]
    exact Submodule.sub_mem Wmax hvG hv
  have hWmax_frob : ∀ v ∈ Wmax, (fun i => (v i) ^ (p ^ d)) ∈ Wmax := by
    let FW := frobSub (p := p) (d := d) Wmax
    have hdim1 : Module.finrank L FW = Module.finrank L Wmax := finrank_frobSub Wmax
    have hJ_frob : Jmap FW = frobSub (p := p) (d := d) (Jmap Wmax) := by
      have hcomm_frob : ∀ (g : ElemAb p h) (v : Fin c → L),
          T_g g (fun i => frobPow p d (v i)) = (fun i => frobPow p d (T_g g v i)) := by
        intro g v
        ext i
        simp only [T_g, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          map_sum, map_mul]
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        rw [frobPow_apply]
        exact ((frobPow_fixed_iff_mem_range hcardK hd_pos ι (ι (M_g g i j))).mpr ⟨M_g g i j, rfl⟩).symm
      apply le_antisymm
      · apply iSup_le
        intro g
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨T_g g v, Submodule.mem_iSup_of_mem g ⟨v, hv, rfl⟩, (hcomm_frob g v).symm⟩
      · rintro _ ⟨w, hw, rfl⟩
        let S_frob : Submodule L (Fin c → L) :=
          { carrier := {z | (fun i => frobPow p d (z i)) ∈ Jmap FW}
            add_mem' := fun {x y} hx hy => by
              change (fun i => frobPow p d ((x + y) i)) ∈ Jmap FW
              have hadd : (fun i => frobPow p d ((x + y) i)) =
                  (fun i => frobPow p d (x i)) + (fun i => frobPow p d (y i)) := by ext i; simp [map_add]
              rw [hadd]; exact Submodule.add_mem _ hx hy
            zero_mem' := by
              change (fun i : Fin c => frobPow p d (0 : L)) ∈ Jmap FW
              have h0 : (fun i : Fin c => frobPow p d (0 : L)) = 0 := by ext i; simp
              rw [h0]; exact Submodule.zero_mem _
            smul_mem' := fun a x hx => by
              change (fun i => frobPow p d ((a • x) i)) ∈ Jmap FW
              have hsm : (fun i => frobPow p d ((a • x) i)) =
                  frobPow p d a • (fun i => frobPow p d (x i)) := by ext i; simp [map_mul]
              rw [hsm]; exact Submodule.smul_mem _ _ hx }
        have hleS : Jmap Wmax ≤ S_frob := by
          apply iSup_le; intro g
          rintro _ ⟨v, hv, rfl⟩
          change (fun i => frobPow p d (T_g g v i)) ∈ Jmap FW
          rw [← hcomm_frob g v]
          exact Submodule.mem_iSup_of_mem g ⟨fun i => frobPow p d (v i), ⟨v, hv, rfl⟩, rfl⟩
        exact hleS hw
    have hdim2 : Module.finrank L (Jmap FW) = Module.finrank L (Jmap Wmax) := by
      rw [hJ_frob]; exact finrank_frobSub (Jmap Wmax)
    have hFW_le : FW ≤ Wmax := hWmax_uniq FW (by dsimp only; rw [hdim1, hdim2])
    intro v hv
    have hmem : (fun i => frobPow p d (v i)) ∈ FW := ⟨v, hv, rfl⟩
    have hres := hFW_le hmem
    simpa [frobPow_apply] using hres
  obtain ⟨WK_fin, hWK_dim, hWK_span⟩ := frob_descent_fin hcardK hd_pos ι Wmax hWmax_frob
  have hWK_fin_E : ∀ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g)) ≤ WK_fin := by
    intro g
    rintro _ ⟨u, hu, rfl⟩
    have huL : (fun i => ι (u i)) ∈ Wmax := by
      rw [hWK_span]; exact Submodule.subset_span ⟨u, hu, rfl⟩
    have hTuL : T_g g (fun i => ι (u i)) ∈ Wmax := hWmax_E g ⟨_, huL, rfl⟩
    have hTu_eq : T_g g (fun i => ι (u i)) = (fun i => ι (Matrix.mulVecLin (M_g g) u i)) := by
      ext i; simp [T_g, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hTu_eq] at hTuL
    by_contra hnot
    let WK' := WK_fin ⊔ Submodule.span K {Matrix.mulVecLin (M_g g) u}
    have hdim_gt : Module.finrank K WK_fin < Module.finrank K WK' := by
      have hne : WK_fin ≠ WK' := fun h => hnot (by rw [h]; exact Submodule.mem_sup_right (Submodule.subset_span rfl))
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left hne)
    have hspan_le : Submodule.span L ((fun (v : Fin c → K) (i : Fin c) => ι.toRingHom (v i)) '' (WK' : Set (Fin c → K))) ≤ Wmax := by
      rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨a, ha, b, hb, rfl⟩
      change (fun i => ι ((a + b) i)) ∈ Wmax
      have hadd : (fun i => ι ((a + b) i)) = (fun i => ι (a i)) + (fun i => ι (b i)) := by ext i; simp [map_add]
      rw [hadd]
      apply Submodule.add_mem Wmax
      · rw [hWK_span]; exact Submodule.subset_span ⟨a, ha, rfl⟩
      · rcases Submodule.mem_span_singleton.mp hb with ⟨α, rfl⟩
        have hsm : (fun i => ι ((α • Matrix.mulVecLin (M_g g) u) i)) =
            ι α • (fun i => ι (Matrix.mulVecLin (M_g g) u i)) := by ext i; simp [map_mul]
        rw [hsm]; exact Submodule.smul_mem Wmax _ hTuL
    have hdim_le := Submodule.finrank_mono hspan_le
    rw [finrank_span_map_eq ι.toRingHom, ← hWK_dim] at hdim_le
    omega
  let JW_fin : Submodule K (Fin c → K) := ⨆ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g))
  have hJW_span : Jmap Wmax =
      Submodule.span L ((fun (u : Fin c → K) (i : Fin c) => ι.toRingHom (u i)) '' (JW_fin : Set (Fin c → K))) := by
    apply le_antisymm
    · apply iSup_le
      intro g
      rw [hWK_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hTu : T_g g (fun i => ι (u i)) = (fun i => ι.toRingHom (Matrix.mulVecLin (M_g g) u i)) := by
        ext i; simp [T_g, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [hTu]
      exact Submodule.subset_span ⟨Matrix.mulVecLin (M_g g) u,
        Submodule.mem_iSup_of_mem g ⟨u, hu, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      let S_jw : Submodule K (Fin c → K) :=
        { carrier := {z | (fun i => ι.toRingHom (z i)) ∈ Jmap Wmax}
          add_mem' := fun {a b} ha hb => by
            change (fun i => ι.toRingHom ((a + b) i)) ∈ Jmap Wmax
            have hadd : (fun i => ι.toRingHom ((a + b) i)) =
                (fun i => ι.toRingHom (a i)) + (fun i => ι.toRingHom (b i)) := by ext i; simp [map_add]
            rw [hadd]; exact Submodule.add_mem _ ha hb
          zero_mem' := by
            change (fun i : Fin c => ι.toRingHom (0 : K)) ∈ Jmap Wmax
            have h0 : (fun i : Fin c => ι.toRingHom (0 : K)) = 0 := by ext i; simp
            rw [h0]; exact Submodule.zero_mem _
          smul_mem' := fun α a ha => by
            change (fun i => ι.toRingHom ((α • a) i)) ∈ Jmap Wmax
            have hsm : (fun i => ι.toRingHom ((α • a) i)) =
                ι α • (fun i => ι.toRingHom (a i)) := by ext i; simp [map_mul]
            rw [hsm]; exact Submodule.smul_mem _ _ ha }
      have hleS : JW_fin ≤ S_jw := by
        apply iSup_le; intro g
        rintro _ ⟨u, hu, rfl⟩
        change (fun i => ι.toRingHom (Matrix.mulVecLin (M_g g) u i)) ∈ Jmap Wmax
        have hTu : (fun i => ι.toRingHom (Matrix.mulVecLin (M_g g) u i)) = T_g g (fun i => ι (u i)) := by
          ext i; simp [T_g, Matrix.mulVec, dotProduct, map_sum, map_mul]
        rw [hTu]
        exact Submodule.mem_iSup_of_mem g ⟨fun i => ι (u i), by rw [hWK_span]; exact Submodule.subset_span ⟨u, hu, rfl⟩, rfl⟩
      exact hleS hv
  have hJW_dim : Module.finrank K JW_fin = Module.finrank L (Jmap Wmax) := by
    rw [hJW_span, finrank_span_map_eq ι.toRingHom]
  have hWle : Module.finrank L Wmax ≤ c := by
    have := Submodule.finrank_le Wmax
    rw [Module.finrank_pi_fintype] at this; simpa using this
  have hWK_eq : Module.finrank K WK_fin = Module.finrank L Wmax := hWK_dim
  refine ⟨WK_fin, hWK_fin_E, ?_⟩
  change (c - Module.finrank K WK_fin) + Module.finrank K JW_fin ≤ 2 * δ
  omega

private lemma stabilizer_cut_from_subspace {p h d c : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    (hd : Module.finrank (ZMod p) K = d)
    {C_K : Type*} [AddCommGroup C_K] [Module K C_K] [FiniteDimensional K C_K]
    (bC : Module.Basis (Fin c) K C_K)
    (actC : GroupAlg K p h →ₐ[K] Module.End K C_K)
    (M_g : ElemAb p h → Matrix (Fin c) (Fin c) K)
    (hMg : ∀ g : ElemAb p h, M_g g = LinearMap.toMatrix bC bC (actC (augDiff K p h g)))
    (δ : ℕ) (WK_fin : Submodule K (Fin c → K))
    (hWK_fin_E : ∀ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g)) ≤ WK_fin)
    (hsum_le : (c - Module.finrank K WK_fin) +
      Module.finrank K ↥(⨆ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g))) ≤ 2 * δ) :
    ∃ H : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ H) ≤ 2 * d * δ ∧
      ∀ g : Fin 5 → ElemAb p h, (∀ i, g i ∈ H) →
        (List.ofFn (fun i => actC (augDiff K p h (g i)))).prod = 0 := by
  classical
  letI : Module (GroupAlg K p h) C_K := Module.compHom C_K actC.toRingHom
  haveI : IsScalarTower K (GroupAlg K p h) C_K :=
    { smul_assoc := fun r a q => by
        change actC (r • a) q = r • actC a q
        rw [map_smul, LinearMap.smul_apply] }
  let W_K : Submodule K C_K := WK_fin.map bC.equivFun.symm.toLinearMap
  let JW_fin : Submodule K (Fin c → K) := ⨆ g : ElemAb p h, WK_fin.map (Matrix.mulVecLin (M_g g))
  let JW_K : Submodule K C_K := JW_fin.map bC.equivFun.symm.toLinearMap
  have hWK_conj : ∀ (g : ElemAb p h) (q : C_K),
      bC.equivFun (actC (augDiff K p h g) q) = Matrix.mulVecLin (M_g g) (bC.equivFun q) := by
    intro g q
    rw [hMg g, mulVecLin_toMatrix_eq bC (actC (augDiff K p h g))]
    simp
  have hWK_smul : ∀ (a : GroupAlg K p h) (q : C_K), q ∈ W_K → a • q ∈ W_K := by
    intro a q hq
    have ha : a = ∑ g : ElemAb p h, a.coeff g • AddMonoidAlgebra.single g (1 : K) := by
      ext g; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
    rw [ha, Finset.sum_smul]
    apply Submodule.sum_mem W_K
    intro g _
    rw [smul_assoc]
    apply Submodule.smul_mem W_K
    have hsg : AddMonoidAlgebra.single g (1 : K) = augDiff K p h g + 1 := by
      unfold augDiff; rw [sub_add_cancel]
    rw [hsg, add_smul, one_smul]
    apply Submodule.add_mem W_K _ hq
    rcases hq with ⟨u, hu, rfl⟩
    refine ⟨Matrix.mulVecLin (M_g g) u, hWK_fin_E g ⟨u, hu, rfl⟩, ?_⟩
    apply bC.equivFun.injective
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change Matrix.mulVecLin (M_g g) u = bC.equivFun (actC (augDiff K p h g) (bC.equivFun.symm u))
    rw [hWK_conj g, LinearEquiv.apply_symm_apply]
  let W_mod : Submodule (GroupAlg K p h) C_K :=
    { carrier := (W_K : Set C_K)
      add_mem' := fun ha hb => Submodule.add_mem W_K ha hb
      zero_mem' := Submodule.zero_mem W_K
      smul_mem' := hWK_smul }
  have hJW_smul : ∀ (a : GroupAlg K p h) (q : C_K), q ∈ JW_K → a • q ∈ JW_K := by
    intro a q hq
    rcases hq with ⟨v, hv, rfl⟩
    let S_a : Submodule K (Fin c → K) :=
      { carrier := {z | a • bC.equivFun.symm z ∈ JW_K}
        add_mem' := fun {w₁ w₂} h₁ h₂ => by
          change a • bC.equivFun.symm (w₁ + w₂) ∈ JW_K
          rw [map_add, smul_add]; exact Submodule.add_mem JW_K h₁ h₂
        zero_mem' := by change a • bC.equivFun.symm 0 ∈ JW_K; simp [Submodule.zero_mem]
        smul_mem' := fun r w hw => by
          change a • bC.equivFun.symm (r • w) ∈ JW_K
          rw [map_smul, smul_comm]; exact Submodule.smul_mem JW_K r hw }
    have hleS : JW_fin ≤ S_a := by
      apply iSup_le; intro g
      rintro _ ⟨u, hu, rfl⟩
      change a • bC.equivFun.symm (Matrix.mulVecLin (M_g g) u) ∈ JW_K
      have heq : bC.equivFun.symm (Matrix.mulVecLin (M_g g) u) =
          augDiff K p h g • bC.equivFun.symm u := by
        apply bC.equivFun.injective
        rw [LinearEquiv.apply_symm_apply]
        change Matrix.mulVecLin (M_g g) u = bC.equivFun (actC (augDiff K p h g) (bC.equivFun.symm u))
        rw [hWK_conj g, LinearEquiv.apply_symm_apply]
      rw [heq, ← mul_smul, mul_comm, mul_smul]
      have hau : a • bC.equivFun.symm u ∈ W_K := hWK_smul a _ ⟨u, hu, rfl⟩
      rcases hau with ⟨u', hu', hu'eq⟩
      rw [← hu'eq]
      refine ⟨Matrix.mulVecLin (M_g g) u', Submodule.mem_iSup_of_mem g ⟨u', hu', rfl⟩, ?_⟩
      apply bC.equivFun.injective
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change Matrix.mulVecLin (M_g g) u' = bC.equivFun (actC (augDiff K p h g) (bC.equivFun.symm u'))
      rw [hWK_conj g, LinearEquiv.apply_symm_apply]
    exact hleS hv
  let JW_mod : Submodule (GroupAlg K p h) C_K :=
    { carrier := (JW_K : Set C_K)
      add_mem' := fun ha hb => Submodule.add_mem JW_K ha hb
      zero_mem' := Submodule.zero_mem JW_K
      smul_mem' := hJW_smul }
  let Q1 := C_K ⧸ W_mod
  let toQ1_fun : Q1 → (C_K ⧸ W_K) :=
    Quotient.lift (Submodule.Quotient.mk (p := W_K)) (fun a b hab => by
      rw [Submodule.Quotient.eq]
      exact (Submodule.quotientRel_def W_mod).mp hab)
  let toQ1 : Q1 →ₗ[K] (C_K ⧸ W_K) :=
    { toFun := toQ1_fun
      map_add' := fun x y => by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with | H b => rfl
      map_smul' := fun r x => by
        induction x using Submodule.Quotient.induction_on with
        | H a => rfl }
  let eQ1 : Q1 ≃ₗ[K] (C_K ⧸ W_K) :=
    LinearEquiv.ofBijective toQ1
      ⟨fun x y hxy => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          induction y using Submodule.Quotient.induction_on with
          | H b =>
            rw [Submodule.Quotient.eq]
            exact (Submodule.Quotient.eq W_K).mp hxy,
       fun y => by
        induction y using Submodule.Quotient.induction_on with
        | H a => exact ⟨Submodule.Quotient.mk a, rfl⟩⟩
  haveI : FiniteDimensional K Q1 := LinearEquiv.finiteDimensional eQ1.symm
  let Q2 := ↥JW_mod
  let eQ2 : Q2 ≃ₗ[K] ↥JW_K :=
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun q => ⟨q.1, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional K Q2 := LinearEquiv.finiteDimensional eQ2.symm
  obtain ⟨H₁, hH₁_codim, hH₁_kill⟩ := stabilizer_bound_ext (p := p) (h := h) (K := K) (Y := Q1)
  obtain ⟨H₂, hH₂_codim, hH₂_kill⟩ := stabilizer_bound_ext (p := p) (h := h) (K := K) (Y := Q2)
  refine ⟨H₁ ⊓ H₂, ?_, ?_⟩
  · have hcod := codim_inf_le_cut H₁ H₂
    have hdimC : Module.finrank K C_K = c := by
      rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]
    have hdimQ1 : Module.finrank K Q1 = c - Module.finrank K WK_fin := by
      rw [LinearEquiv.finrank_eq eQ1]
      have hq := Submodule.finrank_quotient_add_finrank W_K
      have hW_eq : Module.finrank K W_K = Module.finrank K WK_fin :=
        LinearEquiv.finrank_map_eq bC.equivFun.symm WK_fin
      omega
    have hdimQ2 : Module.finrank K Q2 = Module.finrank K JW_fin := by
      rw [LinearEquiv.finrank_eq eQ2]
      exact LinearEquiv.finrank_map_eq bC.equivFun.symm JW_fin
    rw [hd, hdimQ1] at hH₁_codim
    rw [hd, hdimQ2] at hH₂_codim
    calc Module.finrank (ZMod p) (ElemAb p h ⧸ (H₁ ⊓ H₂))
        ≤ Module.finrank (ZMod p) (ElemAb p h ⧸ H₁) + Module.finrank (ZMod p) (ElemAb p h ⧸ H₂) := hcod
      _ ≤ d * (c - Module.finrank K WK_fin) + d * Module.finrank K JW_fin :=
          Nat.add_le_add hH₁_codim hH₂_codim
      _ = d * ((c - Module.finrank K WK_fin) + Module.finrank K JW_fin) := (Nat.mul_add _ _ _).symm
      _ ≤ d * (2 * δ) := Nat.mul_le_mul_left d hsum_le
      _ = 2 * d * δ := by ring
  · intro g hg
    apply LinearMap.ext; intro q
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      LinearMap.zero_apply]
    change actC (augDiff K p h (g 0)) (actC (augDiff K p h (g 1)) (actC (augDiff K p h (g 2))
      (actC (augDiff K p h (g 3)) (actC (augDiff K p h (g 4)) q)))) = 0
    have hstepA : augDiff K p h (g 3) • (augDiff K p h (g 4) • q) ∈ W_K := by
      have hmem1 : augDiff K p h (g 3) * augDiff K p h (g 4) ∈ (subgroupAugIdeal K p h H₁) ^ 2 := by
        rw [sq]
        exact Ideal.mul_mem_mul (Ideal.subset_span ⟨g 3, (hg 3).1, rfl⟩)
          (Ideal.subset_span ⟨g 4, (hg 4).1, rfl⟩)
      have hq0 : (augDiff K p h (g 3) * augDiff K p h (g 4)) • (Submodule.Quotient.mk q : Q1) = 0 := by
        have hmem_bot : (augDiff K p h (g 3) * augDiff K p h (g 4)) • (Submodule.Quotient.mk q : Q1) ∈
            (⊥ : Submodule (GroupAlg K p h) Q1) := by
          rw [← hH₁_kill]
          exact Submodule.smul_mem_smul hmem1 trivial
        exact (Submodule.mem_bot _).mp hmem_bot
      have hmk : Submodule.Quotient.mk (p := W_mod) ((augDiff K p h (g 3) * augDiff K p h (g 4)) • q) = 0 := hq0
      have hin := (Submodule.Quotient.mk_eq_zero W_mod).mp hmk
      rw [mul_smul] at hin
      exact hin
    have hstepB : augDiff K p h (g 2) • (augDiff K p h (g 3) • (augDiff K p h (g 4) • q)) ∈ JW_K := by
      rcases hstepA with ⟨u, hu, hu_eq⟩
      rw [← hu_eq]
      refine ⟨Matrix.mulVecLin (M_g (g 2)) u, Submodule.mem_iSup_of_mem (g 2) ⟨u, hu, rfl⟩, ?_⟩
      apply bC.equivFun.injective
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change Matrix.mulVecLin (M_g (g 2)) u = bC.equivFun (actC (augDiff K p h (g 2)) (bC.equivFun.symm u))
      rw [hWK_conj (g 2), LinearEquiv.apply_symm_apply]
    have hmem2 : augDiff K p h (g 0) * augDiff K p h (g 1) ∈ (subgroupAugIdeal K p h H₂) ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨g 0, (hg 0).2, rfl⟩)
        (Ideal.subset_span ⟨g 1, (hg 1).2, rfl⟩)
    let w : Q2 := ⟨augDiff K p h (g 2) • (augDiff K p h (g 3) • (augDiff K p h (g 4) • q)), hstepB⟩
    have hw0 : (augDiff K p h (g 0) * augDiff K p h (g 1)) • w = 0 := by
      have hmem_bot : (augDiff K p h (g 0) * augDiff K p h (g 1)) • w ∈
          (⊥ : Submodule (GroupAlg K p h) Q2) := by
        rw [← hH₂_kill]
        exact Submodule.smul_mem_smul hmem2 trivial
      exact (Submodule.mem_bot _).mp hmem_bot
    have hval : actC (augDiff K p h (g 0) * augDiff K p h (g 1))
        (actC (augDiff K p h (g 2)) (actC (augDiff K p h (g 3)) (actC (augDiff K p h (g 4)) q))) = 0 :=
      congr_arg Subtype.val hw0
    rw [map_mul] at hval
    exact hval

private lemma step2_build_W0 {p h c : ℕ} [Fact p.Prime]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (l δ : ℕ) (xL : GroupAlg (AlgebraicClosure (ZMod p)) p h)
    (T_g : ElemAb p h → Module.End (AlgebraicClosure (ZMod p)) (Fin c → AlgebraicClosure (ZMod p)))
    (eCbar : (Fin c → AlgebraicClosure (ZMod p)) ≃ₗ[AlgebraicClosure (ZMod p)]
      MultSpaceExt (AlgebraicClosure (ZMod p)) B xL l)
    (hintertwine : ∀ (g : ElemAb p h) (u : Fin c → AlgebraicClosure (ZMod p)),
      actMultSpace (AlgebraicClosure (ZMod p)) B xL (augDiff (AlgebraicClosure (ZMod p)) p h g) l (eCbar u) =
        eCbar (T_g g u))
    (hact_rk_le : ∀ y ∈ augIdeal (AlgebraicClosure (ZMod p)) p h,
      Module.finrank (AlgebraicClosure (ZMod p))
        (LinearMap.range (actMultSpace (AlgebraicClosure (ZMod p)) B xL y l)) ≤ δ) :
    let L := AlgebraicClosure (ZMod p)
    ∃ W₀ : Submodule L (Fin c → L),
      ((c : ℤ) - 2 * (δ : ℤ) ≤
        (Module.finrank L W₀ : ℤ) - (Module.finrank L ↥(⨆ g : ElemAb p h, W₀.map (T_g g)) : ℤ)) ∧
      (∀ g₁ g₂ : ElemAb p h, T_g g₁ * T_g g₂ = T_g g₂ * T_g g₁) ∧
      (∀ g : ElemAb p h, (1 + T_g g) * (1 + T_g (-g)) = 1 ∧ (1 + T_g (-g)) * (1 + T_g g) = 1) := by
  classical
  let L := AlgebraicClosure (ZMod p)
  letI : AddCommGroup (TensorProduct (ZMod p) L B) := inferInstance
  letI : HasQuotient (↥(kerPowExt L B xL l)) (Submodule L (↥(kerPowExt L B xL l))) :=
    Submodule.hasQuotient
  let C_bar := MultSpaceExt L B xL l
  let rkSet : Set ℕ := {r : ℕ | ∃ y ∈ augIdeal L p h,
    Module.finrank L (LinearMap.range (actMultSpace L B xL y l)) = r}
  have hrkSet_ne : rkSet.Nonempty := ⟨0, 0, Submodule.zero_mem _, by
    have h0 : actMultSpace L B xL 0 l = 0 := by
      apply LinearMap.ext; intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk (⟨actExt L B (0 : GroupAlg L p h) v.1, _⟩ : ↥(kerPowExt L B xL l)) = 0
        have : (⟨actExt L B (0 : GroupAlg L p h) v.1, by simp [kerPowExt]⟩ : ↥(kerPowExt L B xL l)) = 0 := by
          apply Subtype.ext; simp
        rw [this, Submodule.Quotient.mk_zero]
    rw [h0, LinearMap.range_zero, finrank_bot]⟩
  have hrkSet_bdd : BddAbove rkSet := ⟨δ, by rintro r ⟨y, hy, rfl⟩; exact hact_rk_le y hy⟩
  obtain ⟨y_max, hy_max_mem, hy_max_rk⟩ := Nat.sSup_mem hrkSet_ne hrkSet_bdd
  have hr0_le_δ : sSup rkSet ≤ δ := csSup_le hrkSet_ne (fun r hr => by
    rcases hr with ⟨y, hy, rfl⟩; exact hact_rk_le y hy)
  let Y_op : Module.End L (Fin c → L) :=
    eCbar.symm.toLinearMap.comp ((actMultSpace L B xL y_max l).comp eCbar.toLinearMap)
  have hY_rk : Module.finrank L (LinearMap.range Y_op) ≤ δ := by
    have hr : LinearMap.range Y_op = (LinearMap.range (actMultSpace L B xL y_max l)).map eCbar.symm.toLinearMap := by
      dsimp only [Y_op]
      rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hr, LinearEquiv.finrank_map_eq, hy_max_rk]
    exact hr0_le_δ
  have hTg_eq : ∀ g : ElemAb p h, T_g g = eCbar.symm.toLinearMap.comp
      ((actMultSpace L B xL (augDiff L p h g) l).comp eCbar.toLinearMap) := by
    intro g
    apply LinearMap.ext; intro u
    have h1 := hintertwine g u
    have h2 := congr_arg eCbar.symm h1
    rw [LinearEquiv.symm_apply_apply] at h2
    exact h2.symm
  have hTg_ker : ∀ g : ElemAb p h, (LinearMap.ker Y_op).map (T_g g) ≤ LinearMap.range Y_op := by
    intro g
    have hcomm_C : actMultSpace L B xL y_max l * actMultSpace L B xL (augDiff L p h g) l =
        actMultSpace L B xL (augDiff L p h g) l * actMultSpace L B xL y_max l := by
      apply LinearMap.ext; intro q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk (⟨actExt L B y_max (actExt L B (augDiff L p h g) v.1), _⟩ : ↥(kerPowExt L B xL l)) =
          Submodule.Quotient.mk (⟨actExt L B (augDiff L p h g) (actExt L B y_max v.1), _⟩ : ↥(kerPowExt L B xL l))
        apply congr_arg Submodule.Quotient.mk
        apply Subtype.ext
        have h1 : actExt L B y_max * actExt L B (augDiff L p h g) =
            actExt L B (augDiff L p h g) * actExt L B y_max := by
          rw [← map_mul, ← map_mul, mul_comm]
        exact LinearMap.congr_fun h1 v.1
    have hcomm_YT : Y_op * T_g g = T_g g * Y_op := by
      apply LinearMap.ext; intro u
      have h1 : (Y_op * T_g g) u = eCbar.symm ((actMultSpace L B xL y_max l *
          actMultSpace L B xL (augDiff L p h g) l) (eCbar u)) := by
        rw [mul_apply_eq_comp, hTg_eq g]
        simp [Y_op]
      have h2 : (T_g g * Y_op) u = eCbar.symm ((actMultSpace L B xL (augDiff L p h g) l *
          actMultSpace L B xL y_max l) (eCbar u)) := by
        rw [mul_apply_eq_comp, hTg_eq g]
        simp [Y_op]
      rw [h1, h2, hcomm_C]
    obtain ⟨t, ht⟩ := rank_add_smul_pow_ge Y_op (T_g g) hcomm_YT 1 le_rfl (by simp)
    have hmax_le : Module.finrank L (LinearMap.range ((Y_op + t • T_g g) ^ 1)) ≤
        Module.finrank L (LinearMap.range (Y_op ^ 1)) := by
      rw [pow_one, pow_one]
      have hsum_op : Y_op + t • T_g g = eCbar.symm.toLinearMap.comp
          ((actMultSpace L B xL (y_max + t • augDiff L p h g) l).comp eCbar.toLinearMap) := by
        apply LinearMap.ext; intro u
        have hact_sum : actMultSpace L B xL (y_max + t • augDiff L p h g) l (eCbar u) =
            actMultSpace L B xL y_max l (eCbar u) + t • actMultSpace L B xL (augDiff L p h g) l (eCbar u) := by
          generalize eCbar u = q
          induction q using Submodule.Quotient.induction_on with
          | H v =>
            change Submodule.Quotient.mk (⟨actExt L B (y_max + t • augDiff L p h g) v.1, _⟩ : ↥(kerPowExt L B xL l)) =
              Submodule.Quotient.mk (⟨actExt L B y_max v.1, _⟩ : ↥(kerPowExt L B xL l)) +
              t • Submodule.Quotient.mk (⟨actExt L B (augDiff L p h g) v.1, _⟩ : ↥(kerPowExt L B xL l))
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
            apply congr_arg Submodule.Quotient.mk
            apply Subtype.ext
            simp [map_add, map_smul]
        rw [LinearMap.add_apply, LinearMap.smul_apply, hTg_eq g]
        simp only [Y_op, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hact_sum, map_add, map_smul]
      have hr1 : Module.finrank L (LinearMap.range (Y_op + t • T_g g)) =
          Module.finrank L (LinearMap.range (actMultSpace L B xL (y_max + t • augDiff L p h g) l)) := by
        rw [hsum_op, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
            LinearEquiv.finrank_map_eq]
      have hr2 : Module.finrank L (LinearMap.range Y_op) = sSup rkSet := by
        dsimp only [Y_op]
        rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
            LinearEquiv.finrank_map_eq, hy_max_rk]
      rw [hr1, hr2]
      exact le_csSup hrkSet_bdd ⟨y_max + t • augDiff L p h g, by
        apply Ideal.add_mem _ hy_max_mem
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (augDiff_mem_augIdeal L p h g), rfl⟩
    have hψ_zero : Module.finrank L (LinearMap.range
        ((LinearMap.range (Y_op ^ 1)).mkQ.comp ((Y_op ^ (1 - 1) * T_g g).comp (LinearMap.ker (Y_op ^ 1)).subtype))) = 0 := by
      omega
    have hbot := Submodule.finrank_eq_zero.mp hψ_zero
    rintro _ ⟨v, hv, rfl⟩
    have hmem : Submodule.Quotient.mk (p := LinearMap.range (Y_op ^ 1)) ((Y_op ^ (1 - 1) * T_g g) v) ∈
        (⊥ : Submodule L ((Fin c → L) ⧸ LinearMap.range (Y_op ^ 1))) := by
      rw [← hbot]
      exact ⟨⟨v, by rwa [pow_one]⟩, rfl⟩
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, pow_one] at hmem
    simpa using hmem
  let W₀ : Submodule L (Fin c → L) := LinearMap.ker Y_op
  refine ⟨W₀, ?_, ?_, ?_⟩
  · have hrn : Module.finrank L (LinearMap.range Y_op) + Module.finrank L W₀ = c := by
      simpa [W₀] using LinearMap.finrank_range_add_finrank_ker Y_op
    have hJle : (⨆ g : ElemAb p h, W₀.map (T_g g)) ≤ LinearMap.range Y_op := iSup_le fun g => hTg_ker g
    have hJdim : Module.finrank L ↥(⨆ g : ElemAb p h, W₀.map (T_g g)) ≤
        Module.finrank L (LinearMap.range Y_op) := Submodule.finrank_mono hJle
    change (c : ℤ) - 2 * (δ : ℤ) ≤
      (Module.finrank L W₀ : ℤ) - (Module.finrank L ↥(⨆ g : ElemAb p h, W₀.map (T_g g)) : ℤ)
    omega
  · intro g₁ g₂
    apply LinearMap.ext; intro u
    have h1 := hintertwine g₁ (T_g g₂ u)
    have h2 := hintertwine g₂ (T_g g₁ u)
    have h3 : actMultSpace L B xL (augDiff L p h g₁) l (actMultSpace L B xL (augDiff L p h g₂) l (eCbar u)) =
        actMultSpace L B xL (augDiff L p h g₂) l (actMultSpace L B xL (augDiff L p h g₁) l (eCbar u)) := by
      generalize eCbar u = q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk (⟨actExt L B (augDiff L p h g₁) (actExt L B (augDiff L p h g₂) v.1), _⟩ : ↥(kerPowExt L B xL l)) =
          Submodule.Quotient.mk (⟨actExt L B (augDiff L p h g₂) (actExt L B (augDiff L p h g₁) v.1), _⟩ : ↥(kerPowExt L B xL l))
        apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
        have hc : actExt L B (augDiff L p h g₁) * actExt L B (augDiff L p h g₂) =
            actExt L B (augDiff L p h g₂) * actExt L B (augDiff L p h g₁) := by
          rw [← map_mul, ← map_mul, mul_comm]
        exact LinearMap.congr_fun hc v.1
    rw [hintertwine g₂ u, h1] at h3
    rw [hintertwine g₁ u, h2] at h3
    exact eCbar.injective h3
  · intro g
    have hact_single : ∀ a : ElemAb p h, ∀ u : Fin c → L,
        eCbar ((1 + T_g a) u) = actMultSpace L B xL (AddMonoidAlgebra.single a (1 : L)) l (eCbar u) := by
      intro a u
      simp only [LinearMap.add_apply, Module.End.one_apply, map_add, ← hintertwine a u]
      generalize eCbar u = q
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk v + Submodule.Quotient.mk (⟨actExt L B (augDiff L p h a) v.1, _⟩ : ↥(kerPowExt L B xL l)) =
          Submodule.Quotient.mk (⟨actExt L B (AddMonoidAlgebra.single a 1) v.1, _⟩ : ↥(kerPowExt L B xL l))
        rw [← Submodule.Quotient.mk_add]
        apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
        change v.1 + actExt L B (AddMonoidAlgebra.single a 1 - 1) v.1 =
          actExt L B (AddMonoidAlgebra.single a 1) v.1
        simp [map_sub]
    constructor
    · apply LinearMap.ext; intro u
      have h1 : eCbar (((1 + T_g g) * (1 + T_g (-g))) u) = eCbar u := by
        rw [mul_apply_eq_comp, hact_single g, hact_single (-g)]
        generalize eCbar u = q
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (⟨actExt L B (AddMonoidAlgebra.single g 1)
              (actExt L B (AddMonoidAlgebra.single (-g) 1) v.1), _⟩ : ↥(kerPowExt L B xL l)) = Submodule.Quotient.mk v
          apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
          have hmul : actExt L B (AddMonoidAlgebra.single g (1 : L)) *
              actExt L B (AddMonoidAlgebra.single (-g) 1) = 1 := by
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
                ← AddMonoidAlgebra.one_def, map_one]
          exact LinearMap.congr_fun hmul v.1
      exact eCbar.injective h1
    · apply LinearMap.ext; intro u
      have h1 : eCbar (((1 + T_g (-g)) * (1 + T_g g)) u) = eCbar u := by
        rw [mul_apply_eq_comp, hact_single (-g), hact_single g]
        generalize eCbar u = q
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change Submodule.Quotient.mk (⟨actExt L B (AddMonoidAlgebra.single (-g) 1)
              (actExt L B (AddMonoidAlgebra.single g 1) v.1), _⟩ : ↥(kerPowExt L B xL l)) = Submodule.Quotient.mk v
          apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
          have hmul : actExt L B (AddMonoidAlgebra.single (-g) (1 : L)) *
              actExt L B (AddMonoidAlgebra.single g 1) = 1 := by
            rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
                ← AddMonoidAlgebra.one_def, map_one]
          exact LinearMap.congr_fun hmul v.1
      exact eCbar.injective h1

/-! ## Algebra hom for `actMultSpace` -/

private def actMultSpaceAlgHom {p h : ℕ}
    (K : Type*) [Field K] [Algebra (ZMod p) K]
    (B : Type*) [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (x : GroupAlg K p h) (l : ℕ) :
    GroupAlg K p h →ₐ[K] Module.End K (MultSpaceExt K B x l) where
  toFun a := actMultSpace K B x a l
  map_one' := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (⟨actExt K B 1 v.1, _⟩ : ↥(kerPowExt K B x l)) = Submodule.Quotient.mk v
      apply congr_arg Submodule.Quotient.mk; apply Subtype.ext; simp
  map_mul' a b := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (⟨actExt K B (a * b) v.1, _⟩ : ↥(kerPowExt K B x l)) =
        Submodule.Quotient.mk (⟨actExt K B a (actExt K B b v.1), _⟩ : ↥(kerPowExt K B x l))
      apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
      simp [map_mul]
  map_zero' := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk (⟨actExt K B (0 : GroupAlg K p h) v.1, _⟩ : ↥(kerPowExt K B x l)) = 0
      have : (⟨actExt K B (0 : GroupAlg K p h) v.1, by simp [kerPowExt]⟩ : ↥(kerPowExt K B x l)) = 0 := by
        apply Subtype.ext; simp
      rw [this, Submodule.Quotient.mk_zero]
  map_add' a b := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [LinearMap.add_apply]
      change Submodule.Quotient.mk (⟨actExt K B (a + b) v.1, _⟩ : ↥(kerPowExt K B x l)) =
        Submodule.Quotient.mk (⟨actExt K B a v.1, _⟩ : ↥(kerPowExt K B x l)) +
        Submodule.Quotient.mk (⟨actExt K B b v.1, _⟩ : ↥(kerPowExt K B x l))
      rw [← Submodule.Quotient.mk_add]; apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
      simp [map_add]
  commutes' r := by
    apply LinearMap.ext; intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [Module.algebraMap_end_apply]
      change Submodule.Quotient.mk (⟨actExt K B (algebraMap K (GroupAlg K p h) r) v.1, _⟩ : ↥(kerPowExt K B x l)) =
        r • Submodule.Quotient.mk v
      rw [← Submodule.Quotient.mk_smul]; apply congr_arg Submodule.Quotient.mk; apply Subtype.ext
      change actExt K B (algebraMap K (GroupAlg K p h) r) v.1 = r • v.1
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; simp

/-! ## Main Theorem: Lemma 6.3 (`jres:small`) -/

set_option maxHeartbeats 400000 in
/-- **Lemma 6.3 (`jres:small`).**
Let `p` be a prime, `E = (ℤ/p)^h`, `B` a finite-dimensional `ZMod p[E]`-module,
and `K` a finite field of cardinality `p^d` (`[K : ZMod p] = d`).
For any `x ∈ J_K` and integer `1 ≤ l < p`, with `δ_l = genericRankPow B l - rankPow K B x l`,
there exists a subgroup `H_l ≤ E` of codimension at most `2 * d * δ_l` such that
`J_{H_l}^5` annihilates the Jordan multiplicity space `C_l = B_l / (B_{l-1} + x B_{l+1})`. -/
theorem jres_small {p h : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d l : ℕ) (hd : Module.finrank (ZMod p) K = d)
    (hl1 : 1 ≤ l) (hlp : l < p)
    (x : GroupAlg K p h) (hx : x ∈ augIdeal K p h) :
    ∃ H : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ H) ≤
        2 * d * (genericRankPow p h B l - rankPow K B x l) ∧
      ∀ g : Fin 5 → ElemAb p h, (∀ i, g i ∈ H) →
        (List.ofFn (fun i => actMultSpace K B x (augDiff K p h (g i)) l)).prod = 0 := by
  classical
  let L := AlgebraicClosure (ZMod p)
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  haveI : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  let ι : K →ₐ[ZMod p] L := IsAlgClosed.lift
  have hd_pos : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos (R := ZMod p) (M := K)
  have hcardK : Fintype.card K = p ^ d := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hd] at h1
    exact h1
  have hlL : (l : L) ≠ 0 := by
    intro h0
    have hdvd : p ∣ l := (CharP.cast_eq_zero_iff L p l).mp h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  -- Set up bases of B, K ⊗ B, L ⊗ B
  let n := Module.finrank (ZMod p) B
  let bB : Module.Basis (Fin n) (ZMod p) B := Module.finBasis (ZMod p) B
  let bK : Module.Basis (Fin n) K (TensorProduct (ZMod p) K B) := bB.baseChange K
  let bL : Module.Basis (Fin n) L (TensorProduct (ZMod p) L B) := bB.baseChange L
  let xL : GroupAlg L p h := mapGroupAlg ι.toRingHom x
  have hxL : xL ∈ augIdeal L p h := mapGroupAlg_mem_augIdeal ι.toRingHom hx
  -- Matrix correspondence: toMatrix bL bL (actExt L B (mapGroupAlg ι a)) = (toMatrix bK bK (actExt K B a)).map ι
  have hmat_map : ∀ a : GroupAlg K p h,
      LinearMap.toMatrix bL bL (actExt L B (mapGroupAlg ι.toRingHom a)) =
        (LinearMap.toMatrix bK bK (actExt K B a)).map ι.toRingHom := by
    intro a
    have ha : a = ∑ g : ElemAb p h, a.coeff g • AddMonoidAlgebra.single g (1 : K) := by
      ext g; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single]
    conv_lhs => rw [ha]
    conv_rhs => rw [ha]
    have hmap_sum : mapGroupAlg ι.toRingHom (∑ g : ElemAb p h, a.coeff g • AddMonoidAlgebra.single g (1 : K)) =
        ∑ g : ElemAb p h, ι (a.coeff g) • AddMonoidAlgebra.single g (1 : L) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g _
      ext g'
      rw [mapGroupAlg_coeff, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
          AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hmap_sum, map_sum, map_sum, map_sum, map_sum]
    have hmat_sum : (∑ g : ElemAb p h, LinearMap.toMatrix bK bK
        (actExt K B (a.coeff g • AddMonoidAlgebra.single g (1 : K)))).map ι.toRingHom =
        ∑ g : ElemAb p h, (LinearMap.toMatrix bK bK
          (actExt K B (a.coeff g • AddMonoidAlgebra.single g (1 : K)))).map ι.toRingHom := by
      ext r c; simp [Matrix.sum_apply, map_sum]
    rw [hmat_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [map_smul, map_smul, map_smul, map_smul]
    ext r c
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply,
      bK, bL, Module.Basis.baseChange_apply, actExt, AddMonoidAlgebra.lift_single,
      one_smul, groupElemExtHom, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul, map_mul]
    congr 1
    change _ • (1 : L) = ι (_ • (1 : K))
    rw [map_smul, map_one]
  -- Step 0: Show rankPow L B xL l = rankPow K B x l
  have hmat_pow_map : ∀ k : ℕ,
      LinearMap.toMatrix bL bL ((actExt L B xL) ^ k) =
        (LinearMap.toMatrix bK bK ((actExt K B x) ^ k)).map ι.toRingHom := by
    intro k
    have hL : LinearMap.toMatrix bL bL ((actExt L B xL) ^ k) =
        (LinearMap.toMatrix bL bL (actExt L B xL)) ^ k :=
      map_pow (LinearMap.toMatrixAlgEquiv bL) (actExt L B xL) k
    have hK : LinearMap.toMatrix bK bK ((actExt K B x) ^ k) =
        (LinearMap.toMatrix bK bK (actExt K B x)) ^ k :=
      map_pow (LinearMap.toMatrixAlgEquiv bK) (actExt K B x) k
    rw [hL, hK, hmat_map x]
    change _ = (RingHom.mapMatrix ι.toRingHom) ((LinearMap.toMatrix bK bK (actExt K B x)) ^ k)
    rw [map_pow]; rfl
  have hrank_x : rankPow L B xL l = rankPow K B x l := by
    unfold rankPow
    let MK := LinearMap.toMatrix bK bK ((actExt K B x) ^ l)
    let ML := LinearMap.toMatrix bL bL ((actExt L B xL) ^ l)
    have hML : ML = MK.map ι.toRingHom := hmat_pow_map l
    have hK_eq : Module.finrank K (LinearMap.range ((actExt K B x) ^ l)) =
        Module.finrank K (LinearMap.range (Matrix.mulVecLin MK)) := by
      rw [mulVecLin_toMatrix_eq bK ((actExt K B x) ^ l),
          LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
          LinearEquiv.finrank_map_eq]
    have hL_eq : Module.finrank L (LinearMap.range ((actExt L B xL) ^ l)) =
        Module.finrank L (LinearMap.range (Matrix.mulVecLin ML)) := by
      rw [mulVecLin_toMatrix_eq bL ((actExt L B xL) ^ l),
          LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
          LinearEquiv.finrank_map_eq]
    rw [hK_eq, hL_eq, hML]
    have hrange_eq : Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
        (LinearMap.range (Matrix.mulVecLin MK) : Set (Fin n → K))) =
        LinearMap.range (Matrix.mulVecLin (MK.map ι.toRingHom)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨fun j => ι (u j), by ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]⟩
      · rintro _ ⟨v, rfl⟩
        have hv : Matrix.mulVecLin (MK.map ι.toRingHom) v =
            ∑ j : Fin n, v j • (fun i => ι.toRingHom (Matrix.mulVecLin MK (Pi.single j 1) i)) := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply, mul_comm]
        rw [hv]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, LinearMap.mem_range_self _ _, rfl⟩)
    rw [← hrange_eq, finrank_span_map_eq ι.toRingHom]
  -- Step 1: Every y ∈ augIdeal L p h induces an operator of rank ≤ δ_l on C_bar = MultSpaceExt L B xL l!
  set δ := genericRankPow p h B l - rankPow K B x l
  let XL : Module.End L (TensorProduct (ZMod p) L B) := actExt L B xL
  letI : AddCommGroup (TensorProduct (ZMod p) L B) := inferInstance
  letI : HasQuotient (↥(kerPowExt L B xL l)) (Submodule L (↥(kerPowExt L B xL l))) :=
    Submodule.hasQuotient
  let C_bar := MultSpaceExt L B xL l
  have hact_rk_le : ∀ y ∈ augIdeal L p h,
      Module.finrank L (LinearMap.range (actMultSpace L B xL y l)) ≤ δ := by
    intro y hy
    -- Define injective map φ : C_bar →ₗ[L] ((L ⊗ B) ⧸ range(XL^l)) sending [v] ↦ [XL^(l-1) v]
    let numMap : ↥(kerPowExt L B xL l) →ₗ[L] ((TensorProduct (ZMod p) L B) ⧸ LinearMap.range (XL ^ l)) :=
      (LinearMap.range (XL ^ l)).mkQ.comp ((XL ^ (l - 1)).comp (kerPowExt L B xL l).subtype)
    have hker_num : ((kerPowExt L B xL (l - 1) ⊔
        (kerPowExt L B xL (l + 1)).map (actExt L B xL)).comap (kerPowExt L B xL l).subtype) =
        LinearMap.ker numMap := by
      ext ⟨v, hv⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_sup, LinearMap.mem_ker,
        numMap, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
      constructor
      · rintro ⟨a, ha, b, ⟨u, hu, rfl⟩, hsum⟩
        refine ⟨u, ?_⟩
        rw [← hsum, map_add]
        have ha0 : (XL ^ (l - 1)) a = 0 := LinearMap.mem_ker.mp ha
        rw [ha0, zero_add]
        have hpow : XL ^ (l - 1) * XL = XL ^ l := by
          rw [← pow_succ, Nat.sub_add_cancel hl1]
        exact (LinearMap.congr_fun hpow u).symm
      · rintro ⟨u, hu⟩
        have hu_ker : u ∈ kerPowExt L B xL (l + 1) := by
          simp only [kerPowExt, LinearMap.mem_ker]
          have h1 : (XL ^ (l + 1)) u = XL ((XL ^ l) u) := by
            rw [pow_succ', mul_apply_eq_comp]
          rw [h1, hu]
          have hpow : XL * XL ^ (l - 1) = XL ^ l := by
            rw [← pow_succ', Nat.sub_add_cancel hl1]
          have h2 := LinearMap.congr_fun hpow v
          simp only [mul_apply_eq_comp] at h2
          rw [h2]
          exact LinearMap.mem_ker.mp hv
        refine ⟨v - XL u, ?_, XL u, ⟨u, hu_ker, rfl⟩, sub_add_cancel v (XL u)⟩
        simp only [kerPowExt, LinearMap.mem_ker, map_sub, sub_eq_zero]
        have hpow : XL ^ (l - 1) * XL = XL ^ l := by
          rw [← pow_succ, Nat.sub_add_cancel hl1]
        have h2 := LinearMap.congr_fun hpow u
        simp only [mul_apply_eq_comp] at h2
        rw [h2, hu]
    let φ : C_bar →ₗ[L] ((TensorProduct (ZMod p) L B) ⧸ LinearMap.range (XL ^ l)) :=
      Submodule.liftQ _ numMap (le_of_eq hker_num)
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hq
      induction q₁ using Submodule.Quotient.induction_on with
      | H v₁ =>
        induction q₂ using Submodule.Quotient.induction_on with
        | H v₂ =>
          rw [Submodule.Quotient.eq]
          have hsub : numMap (v₁ - v₂) = 0 := by
            rw [map_sub, sub_eq_zero]
            exact hq
          have hmem : v₁ - v₂ ∈ LinearMap.ker numMap := LinearMap.mem_ker.mpr hsub
          rwa [← hker_num] at hmem
    let YL := actExt L B y
    let ψ : ↥(LinearMap.ker (XL ^ l)) →ₗ[L] ((TensorProduct (ZMod p) L B) ⧸ LinearMap.range (XL ^ l)) :=
      (LinearMap.range (XL ^ l)).mkQ.comp ((XL ^ (l - 1) * YL).comp (LinearMap.ker (XL ^ l)).subtype)
    have hcomp_eq : φ.comp ((actMultSpace L B xL y l).comp (Submodule.mkQ _)) = ψ := by
      apply LinearMap.ext; rintro ⟨v, hv⟩; rfl
    have hrange_eq : (LinearMap.range (actMultSpace L B xL y l)).map φ = LinearMap.range ψ := by
      have h1 : LinearMap.range (φ.comp ((actMultSpace L B xL y l).comp (Submodule.mkQ _))) =
          (LinearMap.range (actMultSpace L B xL y l)).map φ := by
        rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
      rw [← h1, hcomp_eq]
      rfl
    have hrk_eq : Module.finrank L (LinearMap.range (actMultSpace L B xL y l)) =
        Module.finrank L (LinearMap.range ψ) := by
      rw [← hrange_eq]
      exact (Submodule.equivMapOfInjective φ hφ_inj _).finrank_eq
    have hXY : XL * YL = YL * XL := by
      simp only [XL, YL, ← map_mul, mul_comm]
    obtain ⟨t, ht⟩ := rank_add_smul_pow_ge XL YL hXY l hl1 hlL
    change Module.finrank L (LinearMap.range (XL ^ l)) + Module.finrank L (LinearMap.range ψ) ≤ _ at ht
    have hmem_aug : xL + t • y ∈ augIdeal L p h := by
      apply Ideal.add_mem _ hxL
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy
    have hgen_ge : Module.finrank L (LinearMap.range ((XL + t • YL) ^ l)) ≤ genericRankPow p h B l := by
      have hact_sum : XL + t • YL = actExt L B (xL + t • y) := by
        simp [XL, YL, map_add, map_smul]
      rw [hact_sum]
      unfold genericRankPow
      apply le_csSup
      · refine ⟨n, ?_⟩
        rintro r ⟨z, _, rfl⟩
        unfold rankPow
        have hdimL : Module.finrank L (TensorProduct (ZMod p) L B) = n := by
          rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
        exact le_trans (Submodule.finrank_le _) (le_of_eq hdimL)
      · exact ⟨xL + t • y, hmem_aug, rfl⟩
    have hXL_rk : Module.finrank L (LinearMap.range (XL ^ l)) = rankPow K B x l := by
      rw [← hrank_x]; rfl
    have hδ_def : δ = genericRankPow p h B l - rankPow K B x l := rfl
    rw [hrk_eq, hδ_def]
    omega
  -- Step 2: Build explicit coordinate model (Fin c → L) of C_bar matching C_K = MultSpaceExt K B x l!
  letI : AddCommGroup (TensorProduct (ZMod p) K B) := inferInstance
  letI : HasQuotient (↥(kerPowExt K B x l)) (Submodule K (↥(kerPowExt K B x l))) :=
    Submodule.hasQuotient
  let C_K := MultSpaceExt K B x l
  let c := Module.finrank K C_K
  let bC : Module.Basis (Fin c) K C_K := Module.finBasis K C_K
  -- Operator matrices M_g on C_K in basis bC
  let M_g : ElemAb p h → Matrix (Fin c) (Fin c) K := fun g =>
    LinearMap.toMatrix bC bC (actMultSpace K B x (augDiff K p h g) l)
  -- Coordinate isomorphism eCbar : C_bar ≃ₗ[L] (Fin c → L) intertwining actMultSpace with M_g.map ι!
  -- First lift bC j : C_K to representative rep j ∈ kerPowExt K B x l
  have hrep_ex : ∀ j : Fin c, ∃ v : ↥(kerPowExt K B x l), Submodule.Quotient.mk v = bC j :=
    fun j => Submodule.Quotient.mk_surjective _ (bC j)
  choose rep hrep using hrep_ex
  -- Embed TensorProduct (ZMod p) K B → TensorProduct (ZMod p) L B coordinatewise via bK, bL
  let embV : TensorProduct (ZMod p) K B → TensorProduct (ZMod p) L B :=
    fun v => bL.equivFun.symm (fun i => ι (bK.equivFun v i))
  have hembV_add : ∀ u v, embV (u + v) = embV u + embV v := by
    intro u v; simp only [embV, ← map_add]; congr 1; ext i; simp [map_add]
  have hembV_smul : ∀ (a : K) v, embV (a • v) = ι a • embV v := by
    intro a v; simp only [embV, ← map_smul]; congr 1; ext i; simp [map_mul]
  have hembV_act : ∀ (a : GroupAlg K p h) (v : TensorProduct (ZMod p) K B),
      actExt L B (mapGroupAlg ι.toRingHom a) (embV v) = embV (actExt K B a v) := by
    intro a v
    apply bL.equivFun.injective
    ext i
    simp only [embV, LinearEquiv.apply_symm_apply]
    have h1 : bL.equivFun (actExt L B (mapGroupAlg ι.toRingHom a)
        (bL.equivFun.symm (fun j => ι (bK.equivFun v j)))) i =
        (Matrix.mulVec (LinearMap.toMatrix bL bL (actExt L B (mapGroupAlg ι.toRingHom a)))
          (fun j => ι (bK.equivFun v j))) i := by
      have h := LinearMap.congr_fun (mulVecLin_toMatrix_eq bL (actExt L B (mapGroupAlg ι.toRingHom a)))
        (fun j => ι (bK.equivFun v j))
      exact (congr_fun h i).symm
    have h2 : bK.equivFun (actExt K B a v) i =
        (Matrix.mulVec (LinearMap.toMatrix bK bK (actExt K B a)) (bK.equivFun v)) i := by
      have h := LinearMap.congr_fun (mulVecLin_toMatrix_eq bK (actExt K B a)) (bK.equivFun v)
      simpa using (congr_fun h i).symm
    rw [h1, h2, hmat_map a]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hembV_pow : ∀ (k : ℕ) (v : TensorProduct (ZMod p) K B),
      (XL ^ k) (embV v) = embV (((actExt K B x) ^ k) v) := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, hembV_act x, pow_succ', mul_apply_eq_comp]
  have hrepL_mem : ∀ j : Fin c, embV (rep j).1 ∈ kerPowExt L B xL l := by
    intro j
    simp only [kerPowExt, LinearMap.mem_ker]
    rw [hembV_pow l, LinearMap.mem_ker.mp (rep j).2]
    simp [embV]
  let repL : Fin c → C_bar := fun j => Submodule.Quotient.mk ⟨embV (rep j).1, hrepL_mem j⟩
  have hker_coord : ∀ k : ℕ, (kerPowExt L B xL k).map bL.equivFun.toLinearMap =
      Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
        (((kerPowExt K B x k).map bK.equivFun.toLinearMap) : Set (Fin n → K))) := by
    intro k
    let MK := LinearMap.toMatrix bK bK ((actExt K B x) ^ k)
    have hML : LinearMap.toMatrix bL bL (XL ^ k) = MK.map ι.toRingHom := hmat_pow_map k
    have hkK : LinearMap.ker (Matrix.mulVecLin MK) = (kerPowExt K B x k).map bK.equivFun.toLinearMap :=
      ker_mulVecLin_toMatrix bK ((actExt K B x) ^ k)
    have hkL : LinearMap.ker (Matrix.mulVecLin (MK.map ι.toRingHom)) =
        (kerPowExt L B xL k).map bL.equivFun.toLinearMap := by
      rw [← hML]
      exact ker_mulVecLin_toMatrix bL (XL ^ k)
    rw [← hkL, ← hkK, extSub_ker ι.toRingHom MK]
  have hdim_Cbar : Module.finrank L C_bar = c := by
    have hker_dim : ∀ k : ℕ, Module.finrank L (kerPowExt L B xL k) =
        Module.finrank K (kerPowExt K B x k) := by
      intro k
      rw [← LinearEquiv.finrank_map_eq bL.equivFun (kerPowExt L B xL k),
          ← LinearEquiv.finrank_map_eq bK.equivFun (kerPowExt K B x k),
          hker_coord k, finrank_span_map_eq ι.toRingHom]
    let denomK : Submodule K (TensorProduct (ZMod p) K B) :=
      kerPowExt K B x (l - 1) ⊔ (kerPowExt K B x (l + 1)).map (actExt K B x)
    let denomL : Submodule L (TensorProduct (ZMod p) L B) :=
      kerPowExt L B xL (l - 1) ⊔ (kerPowExt L B xL (l + 1)).map (actExt L B xL)
    have hdenom_eq : (denomL.map bL.equivFun.toLinearMap) =
        Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
          ((denomK.map bK.equivFun.toLinearMap) : Set (Fin n → K))) := by
      have hmap_x : (((kerPowExt L B xL (l + 1)).map (actExt L B xL)).map bL.equivFun.toLinearMap) =
          Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
            ((((kerPowExt K B x (l + 1)).map (actExt K B x)).map bK.equivFun.toLinearMap) : Set (Fin n → K))) := by
        let MX := LinearMap.toMatrix bK bK (actExt K B x)
        rw [map_actExt_equivFun bL xL, map_actExt_equivFun bK x, hmat_map x, hker_coord (l + 1)]
        rw [Submodule.map_span]
        congr 1
        ext w
        simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨Matrix.mulVecLin MX u, ⟨u, hu, rfl⟩, ?_⟩
          ext i; simp [MX, Matrix.mulVec, dotProduct, map_sum, map_mul]
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨fun i => ι (u i), ⟨u, hu, rfl⟩, ?_⟩
          ext i; simp [MX, Matrix.mulVec, dotProduct, map_sum, map_mul]
      dsimp only [denomL, denomK]
      rw [Submodule.map_sup, Submodule.map_sup, hker_coord (l - 1), hmap_x, ← Submodule.span_union]
      apply le_antisymm
      · apply Submodule.span_mono
        rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact ⟨u, Submodule.mem_sup_left hu, rfl⟩
        · exact ⟨u, Submodule.mem_sup_right hu, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨u, hu, rfl⟩
        rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
        change (fun i => ι.toRingHom ((u1 + u2) i)) ∈ _
        have hadd : (fun i => ι.toRingHom ((u1 + u2) i)) =
            (fun i => ι.toRingHom (u1 i)) + (fun i => ι.toRingHom (u2 i)) := by
          ext i; simp [map_add]
        rw [hadd]
        exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨u1, hu1, rfl⟩))
          (Submodule.subset_span (Or.inr ⟨u2, hu2, rfl⟩))
    have hdenom_dim : Module.finrank L denomL = Module.finrank K denomK := by
      rw [← LinearEquiv.finrank_map_eq bL.equivFun denomL,
          ← LinearEquiv.finrank_map_eq bK.equivFun denomK,
          hdenom_eq, finrank_span_map_eq ι.toRingHom]
    have hdenomK_le : denomK ≤ kerPowExt K B x l := by
      apply sup_le
      · intro v hv
        simp only [kerPowExt, LinearMap.mem_ker] at hv ⊢
        rw [← Nat.sub_add_cancel hl1, pow_succ', mul_apply_eq_comp, hv, map_zero]
      · rintro _ ⟨v, hv, rfl⟩
        simp only [kerPowExt, LinearMap.mem_ker] at hv ⊢
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact hv
    have hdenomL_le : denomL ≤ kerPowExt L B xL l := by
      apply sup_le
      · intro v hv
        simp only [kerPowExt, LinearMap.mem_ker] at hv ⊢
        rw [← Nat.sub_add_cancel hl1, pow_succ', mul_apply_eq_comp, hv, map_zero]
      · rintro _ ⟨v, hv, rfl⟩
        simp only [kerPowExt, LinearMap.mem_ker] at hv ⊢
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact hv
    have hqK := Submodule.finrank_quotient_add_finrank (denomK.comap (kerPowExt K B x l).subtype)
    have hqL := Submodule.finrank_quotient_add_finrank (denomL.comap (kerPowExt L B xL l).subtype)
    have hcK := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hdenomK_le)
    have hcL := LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hdenomL_le)
    have hkl := hker_dim l
    have h1K : Module.finrank K C_K + Module.finrank K denomK = Module.finrank K (kerPowExt K B x l) := by
      rw [← hcK]; exact hqK
    have h1L : Module.finrank L C_bar + Module.finrank L denomL = Module.finrank L (kerPowExt L B xL l) := by
      rw [← hcL]; exact hqL
    change Module.finrank L C_bar = Module.finrank K C_K
    omega
  have hrepL_span : Submodule.span L (Set.range repL) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      have hv_in : bL.equivFun v.1 ∈
          Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
            (((kerPowExt K B x l).map bK.equivFun.toLinearMap) : Set (Fin n → K))) := by
        rw [← hker_coord l]
        exact ⟨v.1, v.2, rfl⟩
      have hmem_of : ∀ w ∈ Submodule.span L ((fun (u : Fin n → K) (i : Fin n) => ι.toRingHom (u i)) ''
          (((kerPowExt K B x l).map bK.equivFun.toLinearMap) : Set (Fin n → K))),
          bL.equivFun.symm w ∈ kerPowExt L B xL l := by
        intro w hw
        rw [← hker_coord l] at hw
        rcases hw with ⟨z, hz, rfl⟩
        simpa using hz
      refine Submodule.span_induction
        (p := fun w hw => ∀ (hv' : bL.equivFun.symm w ∈ kerPowExt L B xL l),
          Submodule.Quotient.mk ⟨bL.equivFun.symm w, hv'⟩ ∈ Submodule.span L (Set.range repL))
        ?_ ?_ ?_ ?_ hv_in (by simp [v.2]) |> fun h => by
          simpa using h
      · rintro _ ⟨_, ⟨u, huK, rfl⟩, rfl⟩ hv'
        let pK := (kerPowExt K B x (l - 1) ⊔ (kerPowExt K B x (l + 1)).map (actExt K B x)).comap
          (kerPowExt K B x l).subtype
        let pL := (kerPowExt L B xL (l - 1) ⊔ (kerPowExt L B xL (l + 1)).map (actExt L B xL)).comap
          (kerPowExt L B xL l).subtype
        let qK : C_K := pK.mkQ ⟨u, huK⟩
        have hqK_eq : qK = ∑ j : Fin c, (bC.repr qK j) • bC j := (bC.sum_repr qK).symm
        have hdiff_mem : u - ∑ j : Fin c, (bC.repr qK j) • (rep j).1 ∈
            kerPowExt K B x (l - 1) ⊔ (kerPowExt K B x (l + 1)).map (actExt K B x) := by
          have hq_sub : pK.mkQ (⟨u, huK⟩ - ∑ j : Fin c, (bC.repr qK j) • rep j) = 0 := by
            rw [map_sub, map_sum]
            have hsum_q : ∑ j : Fin c, pK.mkQ ((bC.repr qK j) • rep j) = qK := by
              simp_rw [map_smul, Submodule.mkQ_apply, hrep]; exact hqK_eq.symm
            change qK - ∑ j : Fin c, pK.mkQ ((bC.repr qK j) • rep j) = 0
            rw [hsum_q, sub_self]
          have hmem := (Submodule.Quotient.mk_eq_zero pK).mp hq_sub
          simpa [pK, Submodule.coe_sum] using hmem
        have hemb_diff : embV u - ∑ j : Fin c, ι (bC.repr qK j) • embV (rep j).1 ∈
            kerPowExt L B xL (l - 1) ⊔ (kerPowExt L B xL (l + 1)).map (actExt L B xL) := by
          have hsub_eq : embV u - ∑ j : Fin c, ι (bC.repr qK j) • embV (rep j).1 =
              embV (u - ∑ j : Fin c, (bC.repr qK j) • (rep j).1) := by
            have hsum_emb : ∀ s : Finset (Fin c),
                embV (∑ j ∈ s, (bC.repr qK j) • (rep j).1) =
                  ∑ j ∈ s, ι (bC.repr qK j) • embV (rep j).1 := by
              intro s
              induction s using Finset.induction with
              | empty => simp [embV]
              | insert j s' hjs ihs =>
                rw [Finset.sum_insert hjs, Finset.sum_insert hjs, hembV_add, hembV_smul, ihs]
            have hneg : ∀ w, embV (-w) = -embV w := by
              intro w; rw [show -w = (-1 : K) • w by simp, hembV_smul, map_neg, map_one, neg_one_smul]
            rw [sub_eq_add_neg, sub_eq_add_neg, hembV_add, hneg, hsum_emb]
          rw [hsub_eq]
          rcases Submodule.mem_sup.mp hdiff_mem with ⟨a, ha, b, ⟨z, hz, rfl⟩, hsum⟩
          rw [← hsum, hembV_add]
          apply Submodule.add_mem_sup
          · simp only [kerPowExt, LinearMap.mem_ker] at ha ⊢
            rw [hembV_pow (l - 1), ha]; simp [embV]
          · refine ⟨embV z, ?_, hembV_act x z⟩
            change (XL ^ (l + 1)) (embV z) = 0
            rw [hembV_pow (l + 1), LinearMap.mem_ker.mp hz]; simp [embV]
        have hq_eq : Submodule.Quotient.mk (⟨bL.equivFun.symm (fun i => ι (bK.equivFun u i)), hv'⟩ : ↥(kerPowExt L B xL l)) =
            ∑ j : Fin c, ι (bC.repr qK j) • repL j := by
          have hsum_mk : ∑ j : Fin c, ι (bC.repr qK j) • repL j =
              pL.mkQ (∑ j : Fin c, ι (bC.repr qK j) • (⟨embV (rep j).1, hrepL_mem j⟩ : ↥(kerPowExt L B xL l))) := by
            rw [map_sum]; apply Finset.sum_congr rfl; intro j _; rw [map_smul]; rfl
          rw [hsum_mk]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
              Submodule.coe_sub, Submodule.coe_sum]
          exact hemb_diff
        change Submodule.Quotient.mk (⟨bL.equivFun.symm (fun i => ι (bK.equivFun u i)), hv'⟩ : ↥(kerPowExt L B xL l)) ∈ _
        rw [hq_eq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro hv'
        have h0 : (⟨bL.equivFun.symm 0, hv'⟩ : ↥(kerPowExt L B xL l)) = 0 := by
          apply Subtype.ext; simp
        rw [h0, Submodule.Quotient.mk_zero]
        exact Submodule.zero_mem _
      · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂ hv'
        have hm1 := hmem_of w₁ hw₁
        have hm2 := hmem_of w₂ hw₂
        have hadd_eq : (⟨bL.equivFun.symm (w₁ + w₂), hv'⟩ : ↥(kerPowExt L B xL l)) =
            ⟨bL.equivFun.symm w₁, hm1⟩ + ⟨bL.equivFun.symm w₂, hm2⟩ := by
          apply Subtype.ext; simp [map_add]
        rw [hadd_eq, Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ (ih₁ hm1) (ih₂ hm2)
      · intro a w hw ihw hv'
        have hm := hmem_of w hw
        have hsmul_eq : (⟨bL.equivFun.symm (a • w), hv'⟩ : ↥(kerPowExt L B xL l)) =
            a • ⟨bL.equivFun.symm w, hm⟩ := by
          apply Subtype.ext; simp [map_smul]
        rw [hsmul_eq, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ a (ihw hm)
  -- Build L-linear equivalence eCbar : (Fin c → L) ≃ₗ[L] C_bar sending Pi.single j 1 ↦ repL j
  let toCbar : (Fin c → L) →ₗ[L] C_bar :=
    { toFun := fun u => ∑ j : Fin c, u j • repL j
      map_add' := fun u v => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have htoCbar_surj : Function.Surjective toCbar := by
    intro q
    have hq : q ∈ Submodule.span L (Set.range repL) := by rw [hrepL_span]; trivial
    refine Submodule.span_induction (p := fun y _ => ∃ u : Fin c → L, toCbar u = y) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      dsimp only [toCbar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    · exact ⟨0, map_zero toCbar⟩
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, map_add toCbar u v⟩
    · rintro a _ _ ⟨u, rfl⟩; exact ⟨a • u, map_smul toCbar a u⟩
  have htoCbar_bij : Function.Bijective toCbar := by
    have hfin_eq : Module.finrank L (Fin c → L) = Module.finrank L C_bar := by
      rw [hdim_Cbar, Module.finrank_pi_fintype]; simp
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr htoCbar_surj,
           htoCbar_surj⟩
  let eCbar : (Fin c → L) ≃ₗ[L] C_bar := LinearEquiv.ofBijective toCbar htoCbar_bij
  -- Intertwining: actMultSpace L B xL (augDiff L p h g) l (eCbar u) = eCbar (mulVecLin ((M_g g).map ι) u)
  let T_g : ElemAb p h → Module.End L (Fin c → L) := fun g =>
    Matrix.mulVecLin ((M_g g).map ι.toRingHom)
  have hintertwine : ∀ (g : ElemAb p h) (u : Fin c → L),
      actMultSpace L B xL (augDiff L p h g) l (eCbar u) = eCbar (T_g g u) := by
    intro g u
    have hrep_act : ∀ j : Fin c,
        actMultSpace L B xL (augDiff L p h g) l (repL j) = ∑ i : Fin c, ι (M_g g i j) • repL i := by
      intro j
      have hK_act : actMultSpace K B x (augDiff K p h g) l (bC j) = ∑ i : Fin c, M_g g i j • bC i := by
        have h1 := (bC.sum_repr (actMultSpace K B x (augDiff K p h g) l (bC j))).symm
        simpa [M_g, LinearMap.toMatrix_apply] using h1
      have hdiffK : actExt K B (augDiff K p h g) (rep j).1 - ∑ i : Fin c, M_g g i j • (rep i).1 ∈
          kerPowExt K B x (l - 1) ⊔ (kerPowExt K B x (l + 1)).map (actExt K B x) := by
        let pK := (kerPowExt K B x (l - 1) ⊔ (kerPowExt K B x (l + 1)).map (actExt K B x)).comap
          (kerPowExt K B x l).subtype
        have hmem_l : actExt K B (augDiff K p h g) (rep j).1 ∈ kerPowExt K B x l := by
          simp only [kerPowExt, LinearMap.mem_ker]
          have hcomm : (actExt K B x) ^ l * actExt K B (augDiff K p h g) =
              actExt K B (augDiff K p h g) * (actExt K B x) ^ l := by
            rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
          have h1 := LinearMap.congr_fun hcomm (rep j).1
          simp only [mul_apply_eq_comp] at h1
          rw [h1, LinearMap.mem_ker.mp (rep j).2, map_zero]
        have hq0 : pK.mkQ (⟨actExt K B (augDiff K p h g) (rep j).1, hmem_l⟩ -
            ∑ i : Fin c, M_g g i j • rep i) = 0 := by
          rw [map_sub, map_sum]
          have hL : pK.mkQ ⟨actExt K B (augDiff K p h g) (rep j).1, hmem_l⟩ =
              actMultSpace K B x (augDiff K p h g) l (bC j) := by
            rw [← hrep j]; rfl
          have hR : ∑ i : Fin c, pK.mkQ (M_g g i j • rep i) = ∑ i : Fin c, M_g g i j • bC i := by
            apply Finset.sum_congr rfl; intro i _; rw [map_smul, Submodule.mkQ_apply, hrep i]
          rw [hL, hR, hK_act, sub_self]
        have hmem := (Submodule.Quotient.mk_eq_zero pK).mp hq0
        simpa [pK, Submodule.coe_sum] using hmem
      have hemb_diff : actExt L B (augDiff L p h g) (embV (rep j).1) -
          ∑ i : Fin c, ι (M_g g i j) • embV (rep i).1 ∈
          kerPowExt L B xL (l - 1) ⊔ (kerPowExt L B xL (l + 1)).map (actExt L B xL) := by
        have hactL : actExt L B (augDiff L p h g) (embV (rep j).1) =
            embV (actExt K B (augDiff K p h g) (rep j).1) := by
          rw [← mapGroupAlg_augDiff ι.toRingHom g, hembV_act]
        have hsum_emb : ∀ s : Finset (Fin c),
            embV (∑ i ∈ s, M_g g i j • (rep i).1) = ∑ i ∈ s, ι (M_g g i j) • embV (rep i).1 := by
          intro s
          induction s using Finset.induction with
          | empty => simp [embV]
          | insert i s' his ihs =>
            rw [Finset.sum_insert his, Finset.sum_insert his, hembV_add, hembV_smul, ihs]
        have hneg : ∀ w, embV (-w) = -embV w := by
          intro w; rw [show -w = (-1 : K) • w by simp, hembV_smul, map_neg, map_one, neg_one_smul]
        have hsub : actExt L B (augDiff L p h g) (embV (rep j).1) -
            ∑ i : Fin c, ι (M_g g i j) • embV (rep i).1 =
            embV (actExt K B (augDiff K p h g) (rep j).1 - ∑ i : Fin c, M_g g i j • (rep i).1) := by
          rw [hactL, sub_eq_add_neg, sub_eq_add_neg, hembV_add, hneg, hsum_emb]
        rw [hsub]
        rcases Submodule.mem_sup.mp hdiffK with ⟨a, ha, b, ⟨z, hz, rfl⟩, hsum⟩
        rw [← hsum, hembV_add]
        apply Submodule.add_mem_sup
        · simp only [kerPowExt, LinearMap.mem_ker] at ha ⊢
          rw [hembV_pow (l - 1), ha]; simp [embV]
        · refine ⟨embV z, ?_, hembV_act x z⟩
          change (XL ^ (l + 1)) (embV z) = 0
          rw [hembV_pow (l + 1), LinearMap.mem_ker.mp hz]; simp [embV]
      let pL := (kerPowExt L B xL (l - 1) ⊔ (kerPowExt L B xL (l + 1)).map (actExt L B xL)).comap
        (kerPowExt L B xL l).subtype
      have hsum_mk : ∑ i : Fin c, ι (M_g g i j) • repL i =
          pL.mkQ (∑ i : Fin c, ι (M_g g i j) • (⟨embV (rep i).1, hrepL_mem i⟩ : ↥(kerPowExt L B xL l))) := by
        rw [map_sum]; apply Finset.sum_congr rfl; intro i _; rw [map_smul]; rfl
      rw [hsum_mk]
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
          Submodule.coe_sub, Submodule.coe_sum]
      exact hemb_diff
    change actMultSpace L B xL (augDiff L p h g) l (∑ j : Fin c, u j • repL j) =
      ∑ i : Fin c, (T_g g u i) • repL i
    rw [map_sum]
    simp_rw [map_smul, hrep_act, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul]
    congr 1
    simp only [T_g, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  -- Step 2: Build maximal-rank subspace W₀ on Fin c → L!
  obtain ⟨W₀, hW₀_bound, hT_comm, hG_inv⟩ :=
    step2_build_W0 l δ xL T_g eCbar hintertwine hact_rk_le
  -- Step 3: Supermodularity + Frobenius descent!
  obtain ⟨WK_fin, hWK_fin_E, hsum_le⟩ :=
    descend_from_coord_model hcardK hd_pos ι M_g δ W₀ hW₀_bound hT_comm hG_inv
  -- Step 4: Stabilizer cut on C_K!
  exact stabilizer_cut_from_subspace hd bC (actMultSpaceAlgHom K B x l) M_g (fun _ => rfl) δ WK_fin hWK_fin_E hsum_le

end CarlssonExcess
