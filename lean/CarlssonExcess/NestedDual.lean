-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

private lemma exists_dual_ne_zero {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {v : W} (hv : v ≠ 0) : ∃ φ : Module.Dual k W, φ v ≠ 0 := by
  let b := Module.finBasis k W
  have hne : b.repr v ≠ 0 := fun h => hv (b.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext fun i => hall i)
  exact ⟨b.coord i, hi⟩

private lemma exists_eval_ne_zero_mvPoly {k : Type*} [Field k] [Infinite k] :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) k), P ≠ 0 →
      ∃ a : Fin m → k, MvPolynomial.eval a P ≠ 0
  | 0, P, hP => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hP
    have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      clear hP h0
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add, map_add]
        conv_lhs => rw [hp, hq]
      | mul_X _ i _ => exact i.elim0
    rw [hconst, h0, map_zero]
  | m + 1, P, hP => by
    classical
    let e := MvPolynomial.finSuccEquiv k m
    let Q : Polynomial (MvPolynomial (Fin m) k) := e P
    have hQ : Q ≠ 0 := fun h => hP (e.injective (by simpa [Q] using h))
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨b, hb⟩ := exists_eval_ne_zero_mvPoly Q.leadingCoeff hlc
    let q : Polynomial k := Q.map (MvPolynomial.eval b)
    have hq : q ≠ 0 := by
      intro hq0
      have hcoeff : q.coeff Q.natDegree = 0 := by rw [hq0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hb hcoeff
    obtain ⟨t, ht⟩ : ∃ t : k, q.eval t ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinf : (Set.univ : Set k).Infinite := Set.infinite_univ
      have hfin : {t : k | q.eval t = 0}.Finite :=
        q.roots.toFinset.finite_toSet.subset fun t ht =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr ht)
      exact hinf (hfin.subset fun t _ => hall t)
    refine ⟨Fin.cons t b, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons t b) P = q.eval t := by
      simpa [q, Q, e, Polynomial.eval_map] using MvPolynomial.eval_eq_eval_mv_eval' b t P
    rw [heval]
    exact ht

private lemma exists_dual_linIndep_det_ne_zero {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {r : ℕ} (u : Fin r → Module.Dual k W) (hu : LinearIndependent k u) :
    ∃ x : Fin r → W, Matrix.det (Matrix.of fun a b : Fin r => u a (x b)) ≠ 0 := by
  classical
  let ev : W →ₗ[k] (Fin r → k) :=
    { toFun := fun w a => u a w
      map_add' := fun w₁ w₂ => by ext a; simp
      map_smul' := fun c w => by ext a; simp }
  have hsurj : Function.Surjective ev := by
    by_contra hns
    have hne_top : LinearMap.range ev ≠ ⊤ := by
      intro htop
      apply hns
      intro y
      have hy : y ∈ LinearMap.range ev := by rw [htop]; trivial
      exact hy
    have : Nontrivial ((Fin r → k) ⧸ LinearMap.range ev) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    obtain ⟨v, hv⟩ := exists_ne (0 : (Fin r → k) ⧸ LinearMap.range ev)
    obtain ⟨φ, hφ⟩ := exists_dual_ne_zero (k := k) hv
    let ψ : Module.Dual k (Fin r → k) := φ.comp (LinearMap.range ev).mkQ
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun h0 (Quotient.out v)
      simp only [ψ, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply] at this
      change φ ⟦Quotient.out v⟧ = 0 at this
      rw [Quotient.out_eq v] at this
      exact hφ this
    have hψ_zero : ∀ y ∈ LinearMap.range ev, ψ y = 0 := by
      rintro _ ⟨w, rfl⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self ev w), map_zero]
    let c : Fin r → k := fun a => ψ (Pi.single a 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hψ_ne
      apply LinearMap.ext
      intro f
      have hf : f = ∑ a : Fin r, f a • Pi.single a (1 : k) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      rw [hf, map_sum]
      simp [map_smul, show ∀ a, ψ (Pi.single a 1) = 0 from fun a => congr_fun hc0 a]
    have hlin : ∑ a : Fin r, c a • u a = 0 := by
      ext w
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have h0 : ψ (ev w) = 0 := hψ_zero (ev w) ⟨w, rfl⟩
      have hev : ev w = ∑ a : Fin r, (u a w) • Pi.single a (1 : k) := by
        ext b; simp [ev, Finset.sum_apply, Pi.single_apply]
      rw [hev, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [c, mul_comm] using h0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp hu c hlin))
  choose x hx using fun b : Fin r => hsurj (Pi.single b 1)
  refine ⟨x, ?_⟩
  have hmat : Matrix.of (fun a b : Fin r => u a (x b)) = (1 : Matrix (Fin r) (Fin r) k) := by
    ext a b
    have h1 := congr_fun (hx b) a
    simpa [ev, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
  rw [hmat, Matrix.det_one]
  exact one_ne_zero

private def evalSub {k D Y : Type*} [Field k]
    [AddCommGroup D] [Module k D] [AddCommGroup Y] [Module k Y]
    (act : D →ₗ[k] Module.End k Y) (S : Submodule k Y) (φ : Module.Dual k Y) :
    D →ₗ[k] Module.Dual k S where
  toFun d :=
    { toFun := fun x => φ (act d x.1)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  map_add' d₁ d₂ := by ext x; simp
  map_smul' c d := by ext x; simp

private def dualOfCoord {k Y : Type*} [Field k] [AddCommGroup Y] [Module k Y]
    {m : ℕ} (bY : Module.Basis (Fin m) k Y) (c : Fin m → k) : Module.Dual k Y :=
  ∑ j : Fin m, c j • bY.coord j

private lemma dualOfCoord_apply {k Y : Type*} [Field k] [AddCommGroup Y] [Module k Y]
    {m : ℕ} (bY : Module.Basis (Fin m) k Y) (c : Fin m → k) (j : Fin m) :
    dualOfCoord bY c (bY j) = c j := by
  classical
  simp only [dualOfCoord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rw [Finsupp.single_eq_of_ne hlj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma exists_range_basis_preimage {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : V →ₗ[k] W) {r : ℕ} (hr : Module.finrank k (LinearMap.range f) = r) :
    ∃ dVec : Fin r → V, LinearIndependent k (fun a : Fin r => f (dVec a)) := by
  let bR : Module.Basis (Fin r) k (LinearMap.range f) :=
    (Module.finBasis k (LinearMap.range f)).reindex (finCongr hr)
  choose dVec hdVec using fun a : Fin r => (bR a).2
  refine ⟨dVec, ?_⟩
  have hsub : (fun a : Fin r => f (dVec a)) = (LinearMap.range f).subtype ∘ bR := by
    ext a; exact hdVec a
  rw [hsub]
  exact bR.linearIndependent.map' _ (Submodule.ker_subtype _)

private lemma finrank_range_ge_of_det_ne_zero {k D W : Type*} [Field k]
    [AddCommGroup D] [Module k D] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {r : ℕ} (f : D →ₗ[k] Module.Dual k W) (dVec : Fin r → D) (xVec : Fin r → W)
    (hdet : Matrix.det (Matrix.of fun a b : Fin r => f (dVec a) (xVec b)) ≠ 0) :
    r ≤ Module.finrank k (LinearMap.range f) := by
  have hind : LinearIndependent k (fun a : Fin r => f (dVec a)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let M : Matrix (Fin r) (Fin r) k := Matrix.of fun a b => f (dVec a) (xVec b)
    have hvec : Matrix.vecMul g M = 0 := by
      ext b
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      have h1 := congr_arg (fun v : Module.Dual k W => v (xVec b)) hg
      simpa [LinearMap.sum_apply, smul_eq_mul] using h1
    have hM : g = 0 := by
      have h1 : Matrix.vecMul (Matrix.vecMul g M) M⁻¹ = 0 := by
        rw [hvec, Matrix.zero_vecMul]
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
        Matrix.vecMul_one] at h1
      exact h1
    exact congr_fun hM
  have hle : Submodule.span k (Set.range fun a : Fin r => f (dVec a)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact LinearMap.mem_range_self f (dVec a)
  calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ = Module.finrank k (Submodule.span k (Set.range fun a : Fin r => f (dVec a))) :=
        (finrank_span_eq_card hind).symm
    _ ≤ Module.finrank k (LinearMap.range f) := Submodule.finrank_mono hle

private lemma exists_rank_poly {k D Y : Type*} [Field k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (act : D →ₗ[k] Module.End k Y) (S : Submodule k Y)
    (bY : Module.Basis (Fin (Module.finrank k Y)) k Y)
    (R : ℕ) (φ₀ : Module.Dual k Y)
    (hφ₀ : Module.finrank k (LinearMap.range (evalSub act S φ₀)) = R)
    (hR_le : ∀ φ : Module.Dual k Y, Module.finrank k (LinearMap.range (evalSub act S φ)) ≤ R) :
    ∃ P : MvPolynomial (Fin (Module.finrank k Y)) k, P ≠ 0 ∧
      ∀ c : Fin (Module.finrank k Y) → k, MvPolynomial.eval c P ≠ 0 →
        Module.finrank k (LinearMap.range (evalSub act S (dualOfCoord bY c))) = R := by
  classical
  let m := Module.finrank k Y
  obtain ⟨dVec, hind⟩ := exists_range_basis_preimage (evalSub act S φ₀) hφ₀
  obtain ⟨xVec, hxDet⟩ := exists_dual_linIndep_det_ne_zero (fun a => evalSub act S φ₀ (dVec a)) hind
  let M : Matrix (Fin R) (Fin R) (MvPolynomial (Fin m) k) :=
    Matrix.of fun a b => ∑ j : Fin m,
      MvPolynomial.C (bY.repr (act (dVec a) (xVec b).1) j) * MvPolynomial.X j
  have heval_det : ∀ (φ : Module.Dual k Y) (c : Fin m → k),
      (∀ j, φ (bY j) = c j) →
      MvPolynomial.eval c M.det =
        Matrix.det (Matrix.of fun a b : Fin R => evalSub act S φ (dVec a) (xVec b)) := by
    intro φ c hc
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, evalSub, LinearMap.coe_mk, AddHom.coe_mk]
    have hrepr := bY.sum_repr (act (dVec a) (xVec b).1)
    conv_rhs => rw [← hrepr, map_sum]
    simp only [map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j]
  refine ⟨M.det, ?_, ?_⟩
  · intro hdet0
    have h1 := heval_det φ₀ (fun j => φ₀ (bY j)) (fun _ => rfl)
    rw [hdet0, map_zero] at h1
    exact hxDet h1.symm
  · intro c hc
    let φ : Module.Dual k Y := dualOfCoord bY c
    apply le_antisymm (hR_le φ)
    have hdet_ne : Matrix.det (Matrix.of fun a b : Fin R => evalSub act S φ (dVec a) (xVec b)) ≠ 0 := by
      rw [← heval_det φ c (dualOfCoord_apply bY c)]
      exact hc
    exact finrank_range_ge_of_det_ne_zero (evalSub act S φ) dVec xVec hdet_ne

/-- **Lemma 4.6 (`nest:dual`).**
Over an algebraically closed field `k`, for finite-dimensional vector spaces `D` and `Y`,
a commuting linear action `act : D →ₗ[k] End k Y`, and a finite family `X` of `D`-invariant
submodules of `Y`, there exists a single linear functional `φ : Dual k Y` such that for
every member `X i`, the subspace `H i = {d ∈ D | ∀ x ∈ X i, φ (act d x) = 0}` has
codimension at most `dim (X i)` and satisfies `H i ^ 2 (X i) = 0`, and `X i ≤ X j → H j ≤ H i`. -/
theorem nest_dual {k D Y ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    [Fintype ι]
    (act : D →ₗ[k] Module.End k Y)
    (hcomm : ∀ d₁ d₂ : D, act d₁ * act d₂ = act d₂ * act d₁)
    (X : ι → Submodule k Y)
    (hinv : ∀ i (d : D), ∀ y ∈ X i, act d y ∈ X i) :
    ∃ φ : Module.Dual k Y,
      ∀ i : ι,
        let H : Submodule k D :=
          { carrier := {d : D | ∀ x ∈ X i, φ (act d x) = 0}
            add_mem' := fun {a b} ha hb x hx =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_add act a b)) x).trans
                (LinearMap.add_apply (act a) (act b) x))).trans
                ((map_add φ (act a x) (act b x)).trans
                  ((congrArg₂ (· + ·) (ha x hx) (hb x hx)).trans (add_zero 0)))
            zero_mem' := fun x _ =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_zero act)) x).trans
                (LinearMap.zero_apply x))).trans (map_zero φ)
            smul_mem' := fun c {a} ha x hx =>
              (congrArg φ ((congrFun (congrArg DFunLike.coe (map_smul act c a)) x).trans
                (LinearMap.smul_apply c (act a) x))).trans
                ((map_smul φ c (act a x)).trans
                  ((congrArg (c • ·) (ha x hx)).trans (smul_zero c))) }
        Module.finrank k (D ⧸ H) ≤ Module.finrank k (X i) ∧
        (∀ d₁ ∈ H, ∀ d₂ ∈ H, ∀ x ∈ X i, act d₁ (act d₂ x) = 0) ∧
        (∀ j : ι, X i ≤ X j → ∀ d : D, (∀ x ∈ X j, φ (act d x) = 0) → d ∈ H) := by
  classical
  have hmax : ∀ i : ι, ∃ R : ℕ, (∃ φ₀ : Module.Dual k Y,
      Module.finrank k (LinearMap.range (evalSub act (X i) φ₀)) = R) ∧
      ∀ φ : Module.Dual k Y, Module.finrank k (LinearMap.range (evalSub act (X i) φ)) ≤ R := by
    intro i
    let S : Set ℕ := {r | ∃ φ : Module.Dual k Y, Module.finrank k (LinearMap.range (evalSub act (X i) φ)) = r}
    have hne : S.Nonempty := ⟨_, 0, rfl⟩
    have hbdd : BddAbove S := ⟨Module.finrank k (Module.Dual k (X i)), by
      rintro r ⟨φ, rfl⟩; exact Submodule.finrank_le _⟩
    exact ⟨sSup S, Nat.sSup_mem hne hbdd, fun φ => le_csSup hbdd ⟨φ, rfl⟩⟩
  choose R hR_att hR_le using hmax
  let bY : Module.Basis (Fin (Module.finrank k Y)) k Y := Module.finBasis k Y
  have hpoly : ∀ i : ι, ∃ P : MvPolynomial (Fin (Module.finrank k Y)) k, P ≠ 0 ∧
      ∀ c, MvPolynomial.eval c P ≠ 0 →
        Module.finrank k (LinearMap.range (evalSub act (X i) (dualOfCoord bY c))) = R i := by
    intro i
    obtain ⟨φ₀, hφ₀⟩ := hR_att i
    exact exists_rank_poly act (X i) bY (R i) φ₀ hφ₀ (hR_le i)
  choose P hP_ne hP_rank using hpoly
  have hprod_ne : (∏ i : ι, P i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hP_ne i
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_mvPoly (∏ i : ι, P i) hprod_ne
  let φ : Module.Dual k Y := dualOfCoord bY c
  have hφ_max : ∀ i : ι, Module.finrank k (LinearMap.range (evalSub act (X i) φ)) = R i := by
    intro i
    apply hP_rank i c
    intro h0
    apply hc
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  refine ⟨φ, fun i => ?_⟩
  let H : Submodule k D := LinearMap.ker (evalSub act (X i) φ)
  have hH_eq : H = { carrier := {d : D | ∀ x ∈ X i, φ (act d x) = 0}
                     add_mem' := fun {a b} ha hb x hx => by
                       rw [map_add, LinearMap.add_apply, map_add, ha x hx, hb x hx, add_zero]
                     zero_mem' := fun x _ => by simp
                     smul_mem' := fun c {a} ha x hx => by
                       rw [map_smul, LinearMap.smul_apply, map_smul, ha x hx, smul_zero] } := by
    ext d
    simp only [H, LinearMap.mem_ker, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq, LinearMap.ext_iff, evalSub,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Subtype.forall]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hH_eq]
    have h1 : Module.finrank k (D ⧸ LinearMap.ker (evalSub act (X i) φ)) =
        Module.finrank k (LinearMap.range (evalSub act (X i) φ)) :=
      LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (evalSub act (X i) φ))
    rw [h1]
    calc Module.finrank k (LinearMap.range (evalSub act (X i) φ))
        ≤ Module.finrank k (Module.Dual k (X i)) := Submodule.finrank_le _
      _ = Module.finrank k (X i) := Subspace.dual_finrank_eq
  · intro d₁ hd₁ d₂ hd₂ x hx
    rw [← hH_eq] at hd₁ hd₂
    by_contra hne
    obtain ⟨ψ, hψ_ne⟩ := exists_dual_ne_zero (k := k) hne
    have hfv : evalSub act (X i) ψ d₁ ∈ LinearMap.range (evalSub act (X i) φ) := by
      by_contra hnotin
      let r := R i
      obtain ⟨bVec, hind_b⟩ := exists_range_basis_preimage (evalSub act (X i) φ) (hφ_max i)
      let u : Fin (r + 1) → Module.Dual k (X i) :=
        Fin.cons (evalSub act (X i) ψ d₁) (fun a => evalSub act (X i) φ (bVec a))
      have hu_ind : LinearIndependent k u := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_succ] at hg
        have hg0 : g 0 = 0 := by
          by_contra h0
          apply hnotin
          have heq : evalSub act (X i) ψ d₁ =
              -(g 0)⁻¹ • ∑ a : Fin r, g a.succ • evalSub act (X i) φ (bVec a) := by
            have h1 : g 0 • evalSub act (X i) ψ d₁ =
                -∑ a : Fin r, g a.succ • evalSub act (X i) φ (bVec a) :=
              eq_neg_of_add_eq_zero_left hg
            rw [← inv_smul_smul₀ h0 (evalSub act (X i) ψ d₁), h1, smul_neg, ← neg_smul]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
            Submodule.smul_mem _ _ ⟨bVec a, rfl⟩)
        rw [hg0, zero_smul, zero_add] at hg
        have htail : ∀ a : Fin r, g a.succ = 0 :=
          Fintype.linearIndependent_iff.mp hind_b (fun a => g a.succ) hg
        intro a
        cases a using Fin.cases with
        | zero => exact hg0
        | succ a' => exact htail a'
      obtain ⟨xVec, hxDet⟩ := exists_dual_linIndep_det_ne_zero u hu_ind
      let dAll : Fin (r + 1) → D := Fin.cons d₁ bVec
      let A : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) :=
        Matrix.of fun a b =>
          Polynomial.C (evalSub act (X i) φ (dAll a) (xVec b)) +
          Polynomial.C (evalSub act (X i) ψ (dAll a) (xVec b)) * Polynomial.X
      let B : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial k) :=
        Matrix.of fun a b =>
          Fin.cases (Polynomial.C (evalSub act (X i) ψ d₁ (xVec b)))
            (fun a' => Polynomial.C (evalSub act (X i) φ (bVec a') (xVec b)) +
              Polynomial.C (evalSub act (X i) ψ (bVec a') (xVec b)) * Polynomial.X) a
      have hA_eq : A = Matrix.updateRow B (0 : Fin (r + 1)) ((Polynomial.X : Polynomial k) • B 0) := by
        ext a b
        cases a using Fin.cases with
        | zero =>
          have h0 : evalSub act (X i) φ d₁ (xVec b) = 0 := by
            rw [LinearMap.mem_ker] at hd₁
            exact congr_arg (fun f : Module.Dual k (X i) => f (xVec b)) hd₁
          simp only [A, B, dAll, Matrix.of_apply, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
            Fin.cases_zero, Fin.cons_zero, h0, map_zero, zero_add, mul_comm]
        | succ a' =>
          simp only [A, B, dAll, Matrix.of_apply, Matrix.updateRow_ne (Fin.succ_ne_zero a'),
            Fin.cases_succ, Fin.cons_succ]
      have hdet_A : A.det = Polynomial.X * B.det := by
        rw [hA_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      have hB0 : B.det.eval 0 = Matrix.det (Matrix.of fun a b => u a (xVec b)) := by
        change (Polynomial.evalRingHom (0 : k)) B.det = _
        rw [RingHom.map_det]
        congr 1
        ext a b
        cases a using Fin.cases with
        | zero => simp [B, u]
        | succ a' => simp [B, u]
      have hdet_ne : A.det ≠ 0 := by
        intro h0
        have hB0' : B.det = 0 := by
          have : Polynomial.X * B.det = 0 := by rw [← hdet_A, h0]
          exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
        rw [hB0', Polynomial.eval_zero] at hB0
        exact hxDet hB0.symm
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : k, A.det.eval t₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hinf : (Set.univ : Set k).Infinite := Set.infinite_univ
        have hfin : {t : k | A.det.eval t = 0}.Finite :=
          A.det.roots.toFinset.finite_toSet.subset fun t ht =>
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdet_ne).mpr ht)
        exact hinf (hfin.subset fun t _ => hall t)
      let φ' : Module.Dual k Y := φ + t₀ • ψ
      have hdet_φ' : Matrix.det (Matrix.of fun a b : Fin (r + 1) =>
          evalSub act (X i) φ' (dAll a) (xVec b)) ≠ 0 := by
        have hev : A.det.eval t₀ = Matrix.det (Matrix.of fun a b : Fin (r + 1) =>
            evalSub act (X i) φ' (dAll a) (xVec b)) := by
          change (Polynomial.evalRingHom t₀) A.det = _
          rw [RingHom.map_det]
          congr 1
          ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, A,
            Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, φ', evalSub, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        rw [← hev]
        exact ht₀
      have hcard : r + 1 ≤ Module.finrank k (LinearMap.range (evalSub act (X i) φ')) :=
        finrank_range_ge_of_det_ne_zero (evalSub act (X i) φ') dAll xVec hdet_φ'
      have hle := hR_le i φ'
      omega
    rcases hfv with ⟨e, he⟩
    have h2 : ψ (act d₁ (act d₂ x)) = φ (act e (act d₂ x)) := by
      have hx2 : act d₂ x ∈ X i := hinv i d₂ x hx
      have h1 := congr_arg (fun f : Module.Dual k (X i) => f ⟨act d₂ x, hx2⟩) he
      simpa [evalSub] using h1.symm
    have hcomm_apply : act e (act d₂ x) = act d₂ (act e x) := by
      have h1 := LinearMap.congr_fun (hcomm e d₂) x
      simpa [mul_apply_eq_comp] using h1
    have h3 : φ (act d₂ (act e x)) = 0 := by
      rw [LinearMap.mem_ker] at hd₂
      have hxe : act e x ∈ X i := hinv i e x hx
      have h1 := congr_arg (fun f : Module.Dual k (X i) => f ⟨act e x, hxe⟩) hd₂
      simpa [evalSub] using h1
    rw [h2, hcomm_apply, h3] at hψ_ne
    exact hψ_ne rfl
  · intro j hij d hd x hx
    exact hd x (hij hx)

end CarlssonExcess
