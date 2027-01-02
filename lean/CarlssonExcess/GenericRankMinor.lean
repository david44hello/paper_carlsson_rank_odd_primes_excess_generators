-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Helper 1: Order of vanishing and Schwartz-Zippel with multiplicities -/

private def monomialDeg {m : ℕ} (d : Fin m →₀ ℕ) : ℕ :=
  d.sum fun _ k => k

private lemma monomialDeg_zero {m : ℕ} : monomialDeg (0 : Fin m →₀ ℕ) = 0 := by
  simp [monomialDeg]

private lemma monomialDeg_add {m : ℕ} (d₁ d₂ : Fin m →₀ ℕ) :
    monomialDeg (d₁ + d₂) = monomialDeg d₁ + monomialDeg d₂ := by
  unfold monomialDeg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma monomialDeg_le_totalDegree {L : Type*} [CommSemiring L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} {d : Fin m →₀ ℕ} (hd : d ∈ P.support) :
    monomialDeg d ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree monomialDeg
  exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hd

private lemma totalDegree_sum_le {L : Type*} [CommSemiring L] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) L) (k : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ k) :
    (∑ i ∈ s, f i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' his ih =>
    rw [Finset.sum_insert his]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf i (Finset.mem_insert_self i s'))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma support_nonempty_of_ne_zero {L : Type*} [CommSemiring L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} (hP : P ≠ 0) : P.support.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hP
  ext d
  by_contra hne
  have hmem : d ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  rw [hemp] at hmem
  exact Finset.notMem_empty d hmem

private def shiftAlgHom {L : Type*} [CommRing L] {m : ℕ} (a : Fin m → L) :
    MvPolynomial (Fin m) L →ₐ[L] MvPolynomial (Fin m) L :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))

private lemma shiftAlgHom_comp_neg {L : Type*} [CommRing L] {m : ℕ} (a : Fin m → L)
    (P : MvPolynomial (Fin m) L) :
    shiftAlgHom (-a) (shiftAlgHom a P) = P := by
  have h : (shiftAlgHom (-a)).comp (shiftAlgHom a) = AlgHom.id L (MvPolynomial (Fin m) L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftAlgHom, map_add]
  exact AlgHom.congr_fun h P

private lemma shiftAlgHom_ne_zero {L : Type*} [CommRing L] {m : ℕ} (a : Fin m → L)
    {P : MvPolynomial (Fin m) L} (hP : P ≠ 0) :
    shiftAlgHom a P ≠ 0 := by
  intro h0
  apply hP
  rw [← shiftAlgHom_comp_neg a P, h0, map_zero]

private lemma eval_zero_shiftAlgHom {L : Type*} [CommRing L] {m : ℕ} (a : Fin m → L)
    (P : MvPolynomial (Fin m) L) :
    MvPolynomial.eval (0 : Fin m → L) (shiftAlgHom a P) = MvPolynomial.eval a P := by
  have h : (MvPolynomial.eval (0 : Fin m → L)).comp (shiftAlgHom a).toRingHom =
      MvPolynomial.eval a := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [shiftAlgHom]
    · intro i; simp [shiftAlgHom]
  exact RingHom.congr_fun h P

private def polyOrd {L : Type*} [CommRing L] {m : ℕ} (P : MvPolynomial (Fin m) L)
    (a : Fin m → L) : ℕ :=
  letI := Classical.decEq (Fin m →₀ ℕ)
  if h : (shiftAlgHom a P).support.Nonempty then
    ((shiftAlgHom a P).support.image monomialDeg).min' (h.image _)
  else 0

private lemma polyOrd_le_of_mem_support {L : Type*} [CommRing L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} {a : Fin m → L} {d : Fin m →₀ ℕ}
    (hd : d ∈ (shiftAlgHom a P).support) :
    polyOrd P a ≤ monomialDeg d := by
  classical
  unfold polyOrd
  have hne : (shiftAlgHom a P).support.Nonempty := ⟨d, hd⟩
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem monomialDeg hd)

private lemma exists_mem_support_polyOrd {L : Type*} [CommRing L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} (hP : P ≠ 0) (a : Fin m → L) :
    ∃ d ∈ (shiftAlgHom a P).support, monomialDeg d = polyOrd P a := by
  classical
  have hne : (shiftAlgHom a P).support.Nonempty :=
    support_nonempty_of_ne_zero (shiftAlgHom_ne_zero a hP)
  have hmem := Finset.min'_mem ((shiftAlgHom a P).support.image monomialDeg) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨d, hd, hdeg⟩
  refine ⟨d, hd, ?_⟩
  unfold polyOrd
  split_ifs
  exact hdeg

private lemma le_polyOrd_of_forall {L : Type*} [CommRing L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} (hP : P ≠ 0) {a : Fin m → L} {k : ℕ}
    (hk : ∀ d ∈ (shiftAlgHom a P).support, k ≤ monomialDeg d) :
    k ≤ polyOrd P a := by
  obtain ⟨d, hd, hdeg⟩ := exists_mem_support_polyOrd hP a
  rw [← hdeg]
  exact hk d hd

/-! ### Support degree bounds under multiplication and determinant -/

private lemma support_mul_deg_ge {L : Type*} [CommRing L] {m : ℕ}
    {f g : MvPolynomial (Fin m) L} {kf kg : ℕ}
    (hf : ∀ d ∈ f.support, kf ≤ monomialDeg d)
    (hg : ∀ d ∈ g.support, kg ≤ monomialDeg d) :
    ∀ d ∈ (f * g).support, kf + kg ≤ monomialDeg d := by
  intro d hd
  have h1 := MvPolynomial.support_mul f g hd
  rcases Finset.mem_add.mp h1 with ⟨df, hdf, dg, hdg, rfl⟩
  rw [monomialDeg_add]
  exact add_le_add (hf df hdf) (hg dg hdg)

private lemma support_prod_deg_ge {L : Type*} [CommRing L] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) L) (k : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, k i ≤ monomialDeg d) :
    ∀ d ∈ (∏ i ∈ s, f i).support, (∑ i ∈ s, k i) ≤ monomialDeg d := by
  classical
  induction s using Finset.induction with
  | empty => intro d _; simp
  | insert i s' his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact support_mul_deg_ge (hf i (Finset.mem_insert_self i s'))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma support_sum_deg_ge {L : Type*} [CommRing L] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) L) (k : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, k ≤ monomialDeg d) :
    ∀ d ∈ (∑ i ∈ s, f i).support, k ≤ monomialDeg d := by
  classical
  intro d hd
  have h1 : d ∈ s.biUnion (fun i => (f i).support) := MvPolynomial.support_sum hd
  rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hdi⟩
  exact hf i hi d hdi

private lemma support_deg_ge_one_of_eval_zero {L : Type*} [CommRing L] {m : ℕ}
    {f : MvPolynomial (Fin m) L} (h0 : MvPolynomial.eval (0 : Fin m → L) f = 0) :
    ∀ d ∈ f.support, 1 ≤ monomialDeg d := by
  intro d hd
  by_contra hlt
  have hd0 : monomialDeg d = 0 := by omega
  have hzero : d = 0 := by
    ext i
    have hle : d i ≤ monomialDeg d := by
      unfold monomialDeg
      by_cases hi : i ∈ d.support
      · exact Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi
      · simp only [Finsupp.notMem_support_iff.mp hi, Nat.zero_le]
    have hdi : d i = 0 := by omega
    simpa using hdi
  rw [hzero, MvPolynomial.mem_support_iff] at hd
  have hc0 : f.coeff 0 = MvPolynomial.eval (0 : Fin m → L) f := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hc0] at hd
  exact hd h0

private lemma det_support_deg_ge {L : Type*} [CommRing L] {m r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) L))
    (Z : Finset (Fin r))
    (hZ : ∀ j ∈ Z, ∀ i : Fin r, MvPolynomial.eval (0 : Fin m → L) (M i j) = 0) :
    ∀ d ∈ M.det.support, Z.card ≤ monomialDeg d := by
  classical
  rw [Matrix.det_apply]
  apply support_sum_deg_ge
  intro σ _ d hd
  have hmem : d ∈ (∏ j : Fin r, M (σ j) j).support := by
    rw [MvPolynomial.mem_support_iff] at hd ⊢
    intro h0
    apply hd
    rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (MvPolynomial.C : L →+* MvPolynomial (Fin m) L),
        MvPolynomial.coeff_C_mul, h0, mul_zero]
  have hprod := support_prod_deg_ge (s := Finset.univ) (f := fun j : Fin r => M (σ j) j)
    (k := fun j => if j ∈ Z then 1 else 0)
    (fun j _ d' hd' => by
      split_ifs with hj
      · exact support_deg_ge_one_of_eval_zero (hZ j hj (σ j)) d' hd'
      · exact Nat.zero_le _)
    d hmem
  have hsum_card : ∑ j : Fin r, (if j ∈ Z then 1 else 0) = Z.card := by simp
  rwa [hsum_card] at hprod

/-! ### Univariate root multiplicity helper -/

private lemma coeff_comp_X_add_C_rootMultiplicity_ne_zero {L : Type*} [Field L]
    {g : Polynomial L} (hg : g ≠ 0) (y : L) :
    (g.comp (Polynomial.X + Polynomial.C y)).coeff (g.rootMultiplicity y) ≠ 0 := by
  set μ := g.rootMultiplicity y
  set gs := g.comp (Polynomial.X + Polynomial.C y)
  have hdvd : Polynomial.X ^ μ ∣ gs := by
    have h1 : (Polynomial.X - Polynomial.C y) ^ μ ∣ g := Polynomial.pow_rootMultiplicity_dvd g y
    rcases h1 with ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X + Polynomial.C y), ?_⟩
    have h2 := congr_arg (fun p : Polynomial L => p.comp (Polynomial.X + Polynomial.C y)) hq
    simpa [gs, Polynomial.mul_comp, Polynomial.pow_comp] using h2
  have hndvd : ¬ Polynomial.X ^ (μ + 1) ∣ gs := by
    intro h1
    rcases h1 with ⟨q, hq⟩
    have h2 : (Polynomial.X - Polynomial.C y) ^ (μ + 1) ∣ g := by
      refine ⟨q.comp (Polynomial.X - Polynomial.C y), ?_⟩
      have h3 := congr_arg (fun p : Polynomial L => p.comp (Polynomial.X - Polynomial.C y)) hq
      have hgs_back : gs.comp (Polynomial.X - Polynomial.C y) = g := by
        simp [gs, Polynomial.comp_assoc, Polynomial.X_comp, Polynomial.C_comp]
      simpa [hgs_back, Polynomial.mul_comp, Polynomial.pow_comp] using h3
    have hle := (Polynomial.le_rootMultiplicity_iff hg).mpr h2
    omega
  intro hc0
  apply hndvd
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  by_cases hlt : d < μ
  · exact (Polynomial.X_pow_dvd_iff.mp hdvd) d hlt
  · have hdeq : d = μ := by omega
    rwa [hdeq]

private lemma sum_rootMultiplicity_le_natDegree {L : Type*} [Field L]
    {g : Polynomial L} (hg : g ≠ 0) (S : Finset L) :
    ∑ y ∈ S, g.rootMultiplicity y ≤ g.natDegree := by
  classical
  have h1 : ∀ y ∈ S, g.rootMultiplicity y = g.roots.count y := fun y _ =>
    (Polynomial.count_roots g).symm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ y ∈ S, g.roots.count y ≤ g.roots.card := by
    have hle : (∑ y ∈ S, g.roots.count y) = (g.roots.filter (· ∈ S)).card := by
      clear h1 hg
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hpart : g.roots.filter (· ∈ insert a s) =
            g.roots.filter (· = a) + g.roots.filter (· ∈ s) := by
          ext x
          rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
          by_cases hxa : x = a
          · subst hxa; simp [ha]
          · simp [hxa]
        have hcnt : (g.roots.filter (· = a)).card = g.roots.count a := by
          have : g.roots.filter (· = a) = Multiset.replicate (g.roots.count a) a := by
            ext x
            rw [Multiset.count_filter, Multiset.count_replicate]
            by_cases hxa : x = a
            · subst hxa; simp
            · simp [hxa, Ne.symm hxa]
          rw [this, Multiset.card_replicate]
        rw [hpart, Multiset.card_add, hcnt]
    rw [hle]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  exact le_trans h2 (Polynomial.card_roots' g)

/-! ### Schwartz-Zippel with multiplicities (Paper Lemma 6.2 induction) -/

private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (μ : ℕ) :
    (∑ i ∈ s, f i).coeff μ = ∑ i ∈ s, (f i).coeff μ :=
  map_sum (Polynomial.lcoeff R μ) f s

private lemma finSuccEquiv_shift_coeff {L : Type*} [CommRing L] {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) L) (y : L) (b : Fin m → L) (μ : ℕ) (α : Fin m →₀ ℕ) :
    (shiftAlgHom (Fin.cons y b) P).coeff (Finsupp.cons μ α) =
      ((∑ k ∈ Finset.range ((MvPolynomial.finSuccEquiv L m P).natDegree + 1),
          Polynomial.monomial k ((shiftAlgHom b ((MvPolynomial.finSuccEquiv L m P).coeff k)).coeff α)).comp
        (Polynomial.X + Polynomial.C y)).coeff μ := by
  classical
  let e := MvPolynomial.finSuccEquiv L m
  have hshift_e : e (shiftAlgHom (Fin.cons y b) P) =
      ((e P).map (shiftAlgHom b).toRingHom).comp
        (Polynomial.X + Polynomial.C (MvPolynomial.C y)) := by
    let φ₁ : MvPolynomial (Fin (m + 1)) L →+* Polynomial (MvPolynomial (Fin m) L) :=
      e.toRingHom.comp (shiftAlgHom (Fin.cons y b)).toRingHom
    let φ₂ : MvPolynomial (Fin (m + 1)) L →+* Polynomial (MvPolynomial (Fin m) L) :=
      ((Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C y))).comp
        (Polynomial.mapRingHom (shiftAlgHom b).toRingHom)).comp e.toRingHom
    have hcomp : φ₁ = φ₂ := by
      have heC : ∀ c : L, e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := fun c =>
        e.commutes c
      apply MvPolynomial.ringHom_ext
      · intro c
        change e (shiftAlgHom (Fin.cons y b) (MvPolynomial.C c)) =
          Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C y))
            ((e (MvPolynomial.C c)).map (shiftAlgHom b).toRingHom)
        have h1 : shiftAlgHom (Fin.cons y b) (MvPolynomial.C c) = MvPolynomial.C c := by
          simp [shiftAlgHom]
        rw [h1, heC c, Polynomial.map_C]
        have h3 : (shiftAlgHom b).toRingHom (MvPolynomial.C c) = MvPolynomial.C c := by
          simp [shiftAlgHom]
        rw [h3, Polynomial.eval₂_C]
      · intro i
        cases i using Fin.cases with
        | zero =>
          change e (shiftAlgHom (Fin.cons y b) (MvPolynomial.X 0)) =
            Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C y))
              ((e (MvPolynomial.X 0)).map (shiftAlgHom b).toRingHom)
          have h1 : shiftAlgHom (Fin.cons y b) (MvPolynomial.X 0) =
              MvPolynomial.X 0 + MvPolynomial.C y := by simp [shiftAlgHom]
          rw [h1, map_add, MvPolynomial.finSuccEquiv_X_zero, heC y,
              Polynomial.map_X, Polynomial.eval₂_X]
        | succ j =>
          change e (shiftAlgHom (Fin.cons y b) (MvPolynomial.X j.succ)) =
            Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (MvPolynomial.C y))
              ((e (MvPolynomial.X j.succ)).map (shiftAlgHom b).toRingHom)
          have h1 : shiftAlgHom (Fin.cons y b) (MvPolynomial.X j.succ) =
              MvPolynomial.X j.succ + MvPolynomial.C (b j) := by simp [shiftAlgHom]
          rw [h1, map_add, MvPolynomial.finSuccEquiv_X_succ, heC (b j),
              Polynomial.map_C, Polynomial.eval₂_C]
          simp [shiftAlgHom]
    have h1 := RingHom.congr_fun hcomp P
    exact h1
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
  change ((e (shiftAlgHom (Fin.cons y b) P)).coeff μ).coeff α = _
  rw [hshift_e]
  let Q := (e P).map (shiftAlgHom b).toRingHom
  let g : Polynomial L :=
    ∑ k ∈ Finset.range ((e P).natDegree + 1),
      Polynomial.monomial k ((shiftAlgHom b ((e P).coeff k)).coeff α)
  have hQ_eq : Q = ∑ k ∈ Finset.range ((e P).natDegree + 1),
      Polynomial.monomial k (shiftAlgHom b ((e P).coeff k)) := by
    ext k
    simp only [Q, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < (e P).natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · have hgt : (e P).natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
      · intro j hj
        have hlt : j < (e P).natDegree + 1 := Finset.mem_range.mp hj
        simp [show j ≠ k by omega]
  have hLHS : Q.comp (Polynomial.X + Polynomial.C (MvPolynomial.C y)) =
      ∑ k ∈ Finset.range ((e P).natDegree + 1),
        Polynomial.C (shiftAlgHom b ((e P).coeff k)) *
          (Polynomial.X + Polynomial.C (MvPolynomial.C y)) ^ k := by
    rw [hQ_eq, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
  have hRHS : g.comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ Finset.range ((e P).natDegree + 1),
        Polynomial.C ((shiftAlgHom b ((e P).coeff k)).coeff α) *
          (Polynomial.X + Polynomial.C y) ^ k := by
    dsimp only [g]
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
  change ((Q.comp (Polynomial.X + Polynomial.C (MvPolynomial.C y))).coeff μ).coeff α =
    (g.comp (Polynomial.X + Polynomial.C y)).coeff μ
  rw [hLHS, hRHS, poly_finset_sum_coeff, poly_finset_sum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro k _
  set c := shiftAlgHom b ((e P).coeff k)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hpow : ((Polynomial.X + Polynomial.C (MvPolynomial.C (σ := Fin m) y)) ^ k).coeff μ =
      MvPolynomial.C (σ := Fin m) (((Polynomial.X + Polynomial.C y) ^ k).coeff μ) := by
    have hmap : ((Polynomial.X + Polynomial.C y) ^ k).map (MvPolynomial.C (R := L) (σ := Fin m)) =
        (Polynomial.X + Polynomial.C (MvPolynomial.C (σ := Fin m) y)) ^ k := by
      simp [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [← hmap, Polynomial.coeff_map]
  rw [hpow, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma sum_polyOrd_le {L : Type*} [Field L] (S : Finset L) :
    ∀ (m : ℕ) (P : MvPolynomial (Fin m) L) (D : ℕ),
      P ≠ 0 → P.totalDegree ≤ D →
      S.card * ∑ a : Fin m → S, polyOrd P (fun i => (a i).1) ≤ D * S.card ^ m := by
  intro m
  induction m with
  | zero =>
    intro P D hP _
    have hord0 : ∀ a : Fin 0 → S, polyOrd P (fun i => (a i).1) = 0 := by
      intro a
      obtain ⟨d, _, hdeg⟩ := exists_mem_support_polyOrd hP (fun i => (a i).1)
      have hd0 : d = 0 := by ext i; exact Fin.elim0 i
      rw [← hdeg, hd0, monomialDeg_zero]
    simp [hord0]
  | succ m ih =>
    intro P D hP hdeg
    let e := MvPolynomial.finSuccEquiv L m
    let Q := e P
    have hQ_ne : Q ≠ 0 := fun h0 => hP (e.injective (by simpa [Q] using h0))
    let a_deg := Q.natDegree
    let F := Q.leadingCoeff
    have hF_ne : F ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hdeg_sum : a_deg + F.totalDegree ≤ D := by
      have hF_deg : ∀ d' ∈ F.support, a_deg + monomialDeg d' ≤ D := by
        intro d' hd'
        have hmem : Finsupp.cons a_deg d' ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← MvPolynomial.finSuccEquiv_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd'
        have hle := le_trans (monomialDeg_le_totalDegree hmem) hdeg
        have hcons_deg : monomialDeg (Finsupp.cons a_deg d') = a_deg + monomialDeg d' := by
          unfold monomialDeg
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_succ]
          simp [Finsupp.cons_zero, Finsupp.cons_succ]
        rwa [hcons_deg] at hle
      have hF_le : F.totalDegree ≤ D - a_deg := by
        unfold MvPolynomial.totalDegree
        apply Finset.sup_le
        intro d' hd'
        have h1 := hF_deg d' hd'
        change monomialDeg d' ≤ D - a_deg
        omega
      have ha_le : a_deg ≤ D := by
        obtain ⟨d', hd'⟩ := support_nonempty_of_ne_zero hF_ne
        have := hF_deg d' hd'
        omega
      omega
    let eFin : (Fin (m + 1) → S) ≃ S × (Fin m → S) :=
      { toFun := fun a => (a 0, fun i => a i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun a => by ext i; cases i using Fin.cases <;> simp
        right_inv := fun ⟨y, b⟩ => by ext <;> simp }
    have hsplit : ∑ a : Fin (m + 1) → S, polyOrd P (fun i => (a i).1) =
        ∑ b : Fin m → S, ∑ y : S, polyOrd P (Fin.cons y.1 (fun i => (b i).1)) := by
      rw [← Equiv.sum_comp eFin.symm, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      ext i
      cases i using Fin.cases <;> simp [eFin]
    have hrow : ∀ b : Fin m → S,
        ∑ y : S, polyOrd P (Fin.cons y.1 (fun i => (b i).1)) ≤
          a_deg + S.card * polyOrd F (fun i => (b i).1) := by
      intro b
      obtain ⟨α, hα_supp, hα_deg⟩ := exists_mem_support_polyOrd hF_ne (fun i => (b i).1)
      let g : Polynomial L :=
        ∑ k ∈ Finset.range (a_deg + 1),
          Polynomial.monomial k ((shiftAlgHom (fun i => (b i).1) (Q.coeff k)).coeff α)
      have hg_coeff : ∀ k : ℕ, g.coeff k =
          if k < a_deg + 1 then (shiftAlgHom (fun i => (b i).1) (Q.coeff k)).coeff α
          else 0 := by
        intro k
        dsimp only [g]
        rw [poly_finset_sum_coeff]
        split_ifs with hk
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
          · intro h; exact absurd (Finset.mem_range.mpr hk) h
        · rw [Finset.sum_eq_zero]
          intro j hj
          have hlt := Finset.mem_range.mp hj
          simp [Polynomial.coeff_monomial, show j ≠ k by omega]
      have hg_lead : g.coeff a_deg ≠ 0 := by
        rw [hg_coeff]
        simp only [Nat.lt_succ_self, ↓reduceIte]
        exact MvPolynomial.mem_support_iff.mp hα_supp
      have hg_ne : g ≠ 0 := fun h0 => hg_lead (by simp [h0])
      have hg_deg : g.natDegree ≤ a_deg := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hg_coeff]
        split_ifs with hlt
        · omega
        · rfl
      have hpt : ∀ y : S, polyOrd P (Fin.cons y.1 (fun i => (b i).1)) ≤
          g.rootMultiplicity y.1 + polyOrd F (fun i => (b i).1) := by
        intro y
        set μ := g.rootMultiplicity y.1
        have hnz : (shiftAlgHom (Fin.cons y.1 (fun i => (b i).1)) P).coeff (Finsupp.cons μ α) ≠ 0 := by
          rw [finSuccEquiv_shift_coeff]
          exact coeff_comp_X_add_C_rootMultiplicity_ne_zero hg_ne y.1
        have hle := polyOrd_le_of_mem_support (MvPolynomial.mem_support_iff.mpr hnz)
        have hcons_deg : monomialDeg (Finsupp.cons μ α) = μ + monomialDeg α := by
          unfold monomialDeg
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Fin.sum_univ_succ]
          simp [Finsupp.cons_zero, Finsupp.cons_succ]
        rw [hcons_deg, hα_deg] at hle
        exact hle
      calc ∑ y : S, polyOrd P (Fin.cons y.1 (fun i => (b i).1))
          ≤ ∑ y : S, (g.rootMultiplicity y.1 + polyOrd F (fun i => (b i).1)) :=
            Finset.sum_le_sum fun y _ => hpt y
        _ = (∑ y : S, g.rootMultiplicity y.1) + ∑ _y : S, polyOrd F (fun i => (b i).1) :=
            Finset.sum_add_distrib
        _ = (∑ y ∈ S, g.rootMultiplicity y) + S.card * polyOrd F (fun i => (b i).1) := by
            rw [Finset.sum_coe_sort S (fun y => g.rootMultiplicity y),
                Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ ≤ g.natDegree + S.card * polyOrd F (fun i => (b i).1) :=
            Nat.add_le_add_right (sum_rootMultiplicity_le_natDegree hg_ne S) _
        _ ≤ a_deg + S.card * polyOrd F (fun i => (b i).1) :=
            Nat.add_le_add_right hg_deg _
    have hIH := ih F (D - a_deg) hF_ne (by omega)
    have hcard_b : (Finset.univ : Finset (Fin m → S)).card = S.card ^ m := by
      simp [Fintype.card_pi, Fintype.card_coe]
    calc S.card * ∑ a : Fin (m + 1) → S, polyOrd P (fun i => (a i).1)
        = S.card * ∑ b : Fin m → S, ∑ y : S, polyOrd P (Fin.cons y.1 (fun i => (b i).1)) := by
          rw [hsplit]
      _ ≤ S.card * ∑ b : Fin m → S, (a_deg + S.card * polyOrd F (fun i => (b i).1)) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun b _ => hrow b)
      _ = S.card * (S.card ^ m * a_deg + S.card * ∑ b : Fin m → S, polyOrd F (fun i => (b i).1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_b, smul_eq_mul, ← Finset.mul_sum]
      _ = a_deg * S.card ^ (m + 1) + S.card * (S.card * ∑ b : Fin m → S, polyOrd F (fun i => (b i).1)) := by
          ring
      _ ≤ a_deg * S.card ^ (m + 1) + S.card * ((D - a_deg) * S.card ^ m) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hIH) _
      _ = (a_deg + (D - a_deg)) * S.card ^ (m + 1) := by ring
      _ = D * S.card ^ (m + 1) := by
          rw [Nat.add_sub_of_le (by omega : a_deg ≤ D)]

/-! ## Helper 2: Matrix rank, submatrices, and base change -/

private lemma det_ne_zero_of_linIndep_rows {L : Type*} [Field L] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) L) (hrow : LinearIndependent L (fun i : Fin r => M i)) :
    M.det ≠ 0 := by
  intro hdet0
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  have hker_ne : LinearMap.ker (Matrix.mulVecLin M.transpose) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (Matrix.mulVecLin M.transpose) := LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective (Matrix.mulVecLin M.transpose) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eLin := LinearEquiv.ofBijective _ hbij
    let Bmat := LinearMap.toMatrix' eLin.symm.toLinearMap
    have hmul : M.transpose * Bmat = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have h1 : (Matrix.toLin' (M.transpose * Bmat)) v =
          Matrix.mulVecLin M.transpose (eLin.symm v) := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply]
        congr 1
        simp [Bmat]
      rw [h1]
      have h2 : Matrix.mulVecLin M.transpose (eLin.symm v) = v := eLin.apply_symm_apply v
      rw [h2]
      simp
    have hunit : IsUnit M.transpose := isUnit_iff_exists_inv.mpr ⟨Bmat, hmul⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hdetT
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  apply hv_ne
  ext i
  have hcomb : ∑ a : Fin r, v a • M a = 0 := by
    ext j
    have hj := congr_fun (LinearMap.mem_ker.mp hv_mem) j
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hj
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hj
  exact Fintype.linearIndependent_iff.mp hrow v hcomb i

private lemma rank_ge_of_submatrix_det_ne_zero {L : Type*} [Field L] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) L) (rowIdx colIdx : Fin r → Fin n)
    (hdet : (M.submatrix rowIdx colIdx).det ≠ 0) :
    r ≤ Module.finrank L (LinearMap.range (Matrix.mulVecLin M)) := by
  have hind : LinearIndependent L (fun j : Fin r => Matrix.mulVecLin M (Pi.single (colIdx j) 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let subM := M.submatrix rowIdx colIdx
    have hmul : Matrix.mulVec subM g = 0 := by
      ext i
      have hi := congr_fun hg (rowIdx i)
      simp only [Matrix.mulVec, dotProduct, subM, Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
      have h1 : (∑ j : Fin r, g j • Matrix.mulVecLin M (Pi.single (colIdx j) 1)) (rowIdx i) =
          ∑ j : Fin r, M (rowIdx i) (colIdx j) * g j := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
          Matrix.mulVec_single, mul_comm]
      rw [← h1, hi]
    have hg0 : g = 0 := by
      have h1 : Matrix.mulVec subM⁻¹ (Matrix.mulVec subM g) = 0 := by
        rw [hmul, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul subM (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec] at h1
      exact h1
    exact congr_fun hg0
  have hle : Submodule.span L (Set.range fun j : Fin r => Matrix.mulVecLin M (Pi.single (colIdx j) 1)) ≤
      LinearMap.range (Matrix.mulVecLin M) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range_self _ _
  calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ = Module.finrank L (Submodule.span L (Set.range fun j : Fin r => Matrix.mulVecLin M (Pi.single (colIdx j) 1))) :=
        (finrank_span_eq_card hind).symm
    _ ≤ Module.finrank L (LinearMap.range (Matrix.mulVecLin M)) := Submodule.finrank_mono hle

private lemma exists_submatrix_det_ne_zero_of_rank {L : Type*} [Field L] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) L) :
    let r := Module.finrank L (LinearMap.range (Matrix.mulVecLin M))
    ∃ rowIdx colIdx : Fin r → Fin n, (M.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  intro r
  have hspan_cols : Submodule.span L (Set.range fun j : Fin n => M.transpose j) =
      LinearMap.range (Matrix.mulVecLin M) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_single]
    · rintro _ ⟨v, rfl⟩
      have hv : Matrix.mulVecLin M v = ∑ j : Fin n, v j • M.transpose j := by
        ext i
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨sCol, hsCol_sub, hsCol_span, hsCol_ind⟩ :=
    exists_linearIndependent L (Set.range fun j : Fin n => M.transpose j)
  have hfin_col : sCol.Finite := (Set.finite_range _).subset hsCol_sub
  letI : Fintype sCol := hfin_col.fintype
  have hcard_col : Fintype.card sCol = r := by
    have h1 := finrank_span_eq_card hsCol_ind
    rw [Subtype.range_coe, hsCol_span, hspan_cols] at h1
    exact h1.symm
  let eCol : Fin r ≃ sCol := (Fintype.equivFinOfCardEq hcard_col).symm
  choose colIdx hcolIdx using fun j : Fin r => hsCol_sub (eCol j).2
  have hcol_ind : LinearIndependent L (fun j : Fin r => M.transpose (colIdx j)) := by
    have hfun : (fun j : Fin r => M.transpose (colIdx j)) = (fun x : sCol => x.1) ∘ eCol :=
      funext fun j => hcolIdx j
    rw [hfun]
    exact hsCol_ind.comp eCol eCol.injective
  let A : Matrix (Fin n) (Fin r) L := Matrix.of fun i j => M i (colIdx j)
  have hA_inj : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcomb : ∑ j : Fin r, v j • M.transpose (colIdx j) = 0 := by
      ext i
      have hi := congr_fun hv i
      simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    ext j
    exact Fintype.linearIndependent_iff.mp hcol_ind v hcomb j
  -- Rows of A span Fin r → L (since A has trivial kernel, its dual/coordinate functionals span (Fin r → L)* ≃ Fin r → L)!
  have hspan_rows : Submodule.span L (Set.range fun i : Fin n => A i) = ⊤ := by
    by_contra hne
    let S := Submodule.span L (Set.range fun i : Fin n => A i)
    have hdimQ : 0 < Module.finrank L ((Fin r → L) ⧸ S) := by
      have hq := Submodule.finrank_quotient_add_finrank S
      have hlt : Module.finrank L S < Module.finrank L (Fin r → L) := by
        have hle := Submodule.finrank_le S
        have hne_fin : Module.finrank L S ≠ Module.finrank L (Fin r → L) :=
          fun heq => hne (Submodule.eq_top_of_finrank_eq heq)
        omega
      omega
    let bQ := Module.finBasis L ((Fin r → L) ⧸ S)
    let φ : (Fin r → L) →ₗ[L] L := (bQ.coord ⟨0, hdimQ⟩).comp S.mkQ
    let v : Fin r → L := fun j => φ (Pi.single j 1)
    have hv_nz : v ≠ 0 := by
      intro h0
      have hφ0 : φ = 0 := by
        apply LinearMap.ext; intro u
        have hu : u = ∑ j : Fin r, u j • Pi.single j (1 : L) := by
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
      have hAi : A i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have hφAi : φ (A i) = 0 := by
        simp [φ, (Submodule.Quotient.mk_eq_zero S).mpr hAi]
      have hexp : A i = ∑ j : Fin r, A i j • Pi.single j (1 : L) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum] at hφAi
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, v] using hφAi
    rw [hA_inj, Submodule.mem_bot] at hv_ker
    exact hv_nz hv_ker
  obtain ⟨sRow, hsRow_sub, hsRow_span, hsRow_ind⟩ :=
    exists_linearIndependent L (Set.range fun i : Fin n => A i)
  have hfin_row : sRow.Finite := (Set.finite_range _).subset hsRow_sub
  letI : Fintype sRow := hfin_row.fintype
  have hcard_row : Fintype.card sRow = r := by
    have h1 := finrank_span_eq_card hsRow_ind
    rw [Subtype.range_coe, hsRow_span, hspan_rows, finrank_top, Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h1
    exact h1.symm
  let eRow : Fin r ≃ sRow := (Fintype.equivFinOfCardEq hcard_row).symm
  choose rowIdx hrowIdx using fun i : Fin r => hsRow_sub (eRow i).2
  have hrow_ind : LinearIndependent L (fun i : Fin r => A (rowIdx i)) := by
    have hfun : (fun i : Fin r => A (rowIdx i)) = (fun x : sRow => x.1) ∘ eRow :=
      funext fun i => hrowIdx i
    rw [hfun]
    exact hsRow_ind.comp eRow eRow.injective
  exact ⟨rowIdx, colIdx, det_ne_zero_of_linIndep_rows (M.submatrix rowIdx colIdx) hrow_ind⟩

private lemma rank_map_fieldHom {K L : Type*} [Field K] [Field L] (ι : K →+* L) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    Module.finrank L (LinearMap.range (Matrix.mulVecLin (M.map ι))) =
      Module.finrank K (LinearMap.range (Matrix.mulVecLin M)) := by
  apply le_antisymm
  · obtain ⟨rowIdx, colIdx, hdet⟩ := exists_submatrix_det_ne_zero_of_rank (M.map ι)
    have hdetK : (M.submatrix rowIdx colIdx).det ≠ 0 := by
      intro h0
      apply hdet
      change (RingHom.mapMatrix ι (M.submatrix rowIdx colIdx)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    exact rank_ge_of_submatrix_det_ne_zero M rowIdx colIdx hdetK
  · obtain ⟨rowIdx, colIdx, hdet⟩ := exists_submatrix_det_ne_zero_of_rank M
    have hdetL : ((M.map ι).submatrix rowIdx colIdx).det ≠ 0 := by
      change (RingHom.mapMatrix ι (M.submatrix rowIdx colIdx)).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero ι).mpr hdet
    exact rank_ge_of_submatrix_det_ne_zero (M.map ι) rowIdx colIdx hdetL

/-! ### Order of vanishing at a point ≥ r - rank(M(0)) via constant column operations -/

private lemma rank_drop_le_polyOrd_det {L : Type*} [Field L] {m r : ℕ}
    (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) L))
    (a : Fin m → L) (hdet : M.det ≠ 0) :
    r - Module.finrank L (LinearMap.range (Matrix.mulVecLin (M.map (MvPolynomial.eval a)))) ≤
      polyOrd M.det a := by
  classical
  let M0 : Matrix (Fin r) (Fin r) L := M.map (MvPolynomial.eval a)
  let Kker := LinearMap.ker (Matrix.mulVecLin M0)
  set k := Module.finrank L Kker
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M0)
  rw [Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hrn
  have hrn' : Module.finrank L (LinearMap.range (Matrix.mulVecLin M0)) + k = r := hrn
  have hk_eq : k = r - Module.finrank L (LinearMap.range (Matrix.mulVecLin M0)) := by omega
  rw [← hk_eq]
  let bKer : Module.Basis (Fin k) L Kker := Module.finBasis L Kker
  obtain ⟨U, hU_compl⟩ := Submodule.exists_isCompl Kker
  have hdimU : Module.finrank L U = r - k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Kker U
    rw [hU_compl.codisjoint.eq_top, hU_compl.disjoint.eq_bot, finrank_top, finrank_bot,
        Module.finrank_pi_fintype, add_zero] at h1
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h1
    omega
  let bU : Module.Basis (Fin (r - k)) L U := (Module.finBasis L U).reindex (finCongr hdimU)
  let colVec : Fin r → (Fin r → L) := fun j =>
    if hj : j.val < k then (bKer ⟨j.val, hj⟩).1
    else (bU ⟨j.val - k, by have := j.isLt; omega⟩).1
  have hcol_ind : LinearIndependent L colVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), g j • colVec j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < k), g j • colVec j) = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact hg
    have hmem1 : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), g j • colVec j) ∈ Kker := by
      apply Submodule.sum_mem
      intro j hj
      have hlt : j.val < k := (Finset.mem_filter.mp hj).2
      exact Submodule.smul_mem _ _ (by simp [colVec, hlt])
    have hmem2 : (∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < k), g j • colVec j) ∈ U := by
      apply Submodule.sum_mem
      intro j hj
      have hge : ¬ j.val < k := (Finset.mem_filter.mp hj).2
      have hval : colVec j = (bU ⟨j.val - k, by have := j.isLt; omega⟩).1 := by
        simp [colVec, hge]
      rw [hval]
      exact Submodule.smul_mem _ _ (bU _).2
    have h1_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), g j • colVec j) = 0 := by
      have hmem1_U : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), g j • colVec j) ∈ U := by
        have heq := eq_neg_of_add_eq_zero_left hsplit
        rw [heq]; exact Submodule.neg_mem _ hmem2
      exact (Submodule.mem_bot L).mp (hU_compl.disjoint.le_bot ⟨hmem1, hmem1_U⟩)
    have h2_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < k), g j • colVec j) = 0 := by
      rw [h1_zero, zero_add] at hsplit; exact hsplit
    intro j
    by_cases hj : j.val < k
    · have hk_le : k ≤ r := by omega
      have hsum_k : ∑ t : Fin k, g ⟨t.val, by omega⟩ • bKer t = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, Submodule.coe_sum, ← h1_zero]
        apply Finset.sum_nbij (fun t : Fin k => (⟨t.val, by omega⟩ : Fin r))
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
        · intro t₁ _ t₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro u hu
          have hlt : u.val < k := (Finset.mem_filter.mp hu).2
          exact ⟨⟨u.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro t _; simp [colVec, t.isLt]
      exact Fintype.linearIndependent_iff.mp bKer.linearIndependent
        (fun t : Fin k => g ⟨t.val, by omega⟩) hsum_k ⟨j.val, hj⟩
    · have hsum_u : ∑ t : Fin (r - k), g ⟨t.val + k, by omega⟩ • bU t = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, Submodule.coe_sum, ← h2_zero]
        apply Finset.sum_nbij (fun t : Fin (r - k) => (⟨t.val + k, by omega⟩ : Fin r))
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · intro t₁ _ t₂ _ h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)
        · intro u hu
          have hge : ¬ u.val < k := (Finset.mem_filter.mp hu).2
          exact ⟨⟨u.val - k, by have := u.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
        · intro t _
          have hnot : ¬ (t.val + k < k) := by omega
          simp [colVec, hnot]
      have hval := Fintype.linearIndependent_iff.mp bU.linearIndependent
        (fun t : Fin (r - k) => g ⟨t.val + k, by omega⟩) hsum_u ⟨j.val - k, by have := j.isLt; omega⟩
      have hidx : (⟨j.val - k + k, by have := j.isLt; omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
      rwa [hidx] at hval
  let C : Matrix (Fin r) (Fin r) L := Matrix.of fun i j => colVec j i
  have hC_det_ne : C.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact det_ne_zero_of_linIndep_rows C.transpose hcol_ind
  let M_shift : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) L) := M.map (shiftAlgHom a)
  let N : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) L) := M_shift * C.map MvPolynomial.C
  have hN_det : N.det = MvPolynomial.C C.det * shiftAlgHom a M.det := by
    rw [Matrix.det_mul]
    have h1 : M_shift.det = shiftAlgHom a M.det := by
      change (RingHom.mapMatrix (shiftAlgHom a).toRingHom M).det = (shiftAlgHom a).toRingHom M.det
      rw [← RingHom.map_det]
    have h2 : (C.map (MvPolynomial.C : L →+* MvPolynomial (Fin m) L)).det = MvPolynomial.C C.det := by
      change (RingHom.mapMatrix (MvPolynomial.C : L →+* MvPolynomial (Fin m) L) C).det = _
      rw [← RingHom.map_det]
    rw [h1, h2, mul_comm]
  let Z : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j.val < k)
  have hZ_card : Z.card = k := by
    have hk_le : k ≤ r := by omega
    trans (Finset.univ : Finset (Fin k)).card
    · apply Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin k))
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        have hv : j₁.val = j₂.val := congr_arg (fun t : Fin k => t.val) h
        exact Fin.ext hv
      · intro t _
        exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
    · simp
  have hZ_zero : ∀ j ∈ Z, ∀ i : Fin r, MvPolynomial.eval (0 : Fin m → L) (N i j) = 0 := by
    intro j hj i
    have hlt : j.val < k := (Finset.mem_filter.mp hj).2
    have hev : N.map (MvPolynomial.eval (0 : Fin m → L)) = M0 * C := by
      change (RingHom.mapMatrix (MvPolynomial.eval (0 : Fin m → L))) (M_shift * C.map MvPolynomial.C) = M0 * C
      rw [map_mul]
      congr 1
      · ext x y
        change MvPolynomial.eval (0 : Fin m → L) (shiftAlgHom a (M x y)) = MvPolynomial.eval a (M x y)
        exact eval_zero_shiftAlgHom a (M x y)
      · ext x y
        simp [C]
    have h1 : MvPolynomial.eval (0 : Fin m → L) (N i j) = (M0 * C) i j := by
      simpa using congr_fun (congr_fun hev i) j
    rw [h1]
    have hcol_mem : colVec j ∈ Kker := by simp [colVec, hlt]
    have h0 := congr_fun (LinearMap.mem_ker.mp hcol_mem) i
    simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C] using h0
  have hdeg_N := det_support_deg_ge N Z hZ_zero
  rw [hZ_card] at hdeg_N
  have hsupp_eq : N.det.support = (shiftAlgHom a M.det).support := by
    rw [hN_det]
    ext d
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, ne_eq, mul_eq_zero,
      hC_det_ne, false_or]
  apply le_polyOrd_of_forall hdet
  intro d hd
  rw [← hsupp_eq] at hd
  exact hdeg_N d hd

/-! ## Helper 3: Matrix representation of `actExt` and basis of `augIdeal` -/

private lemma augIdeal_eq_sum_augDiff {p h : ℕ} [Fact p.Prime] {F : Type*} [CommRing F]
    (x : GroupAlg F p h) (hx : x ∈ augIdeal F p h) :
    x = ∑ g : {g : ElemAb p h // g ≠ 0}, x.coeff g.1 • augDiff F p h g.1 := by
  classical
  have haug : ∑ g : ElemAb p h, x.coeff g = 0 := by
    have h1 : augHom F p h x = 0 := RingHom.mem_ker.mp hx
    have h2 : augHom F p h x = ∑ g : ElemAb p h, x.coeff g := by
      have hx_sum : x = ∑ g : ElemAb p h, x.coeff g • AddMonoidAlgebra.single g (1 : F) := by
        ext g
        simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single]
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_smul]
      change x.coeff g * (AddMonoidAlgebra.lift F F (ElemAb p h) 1) (AddMonoidAlgebra.single g 1) = x.coeff g
      simp [AddMonoidAlgebra.lift_single]
    rwa [h2] at h1
  ext g
  have hsum_apply : ∀ (s : Finset {g : ElemAb p h // g ≠ 0}) (f : {g : ElemAb p h // g ≠ 0} → (ElemAb p h →₀ F)),
      (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [AddMonoidAlgebra.coeff_sum, hsum_apply]
  have hterm : ∀ u : {g : ElemAb p h // g ≠ 0},
      (x.coeff u.1 • augDiff F p h u.1).coeff g =
        x.coeff u.1 * ((if u.1 = g then (1 : F) else 0) - (if (0 : ElemAb p h) = g then 1 else 0)) := by
    intro u
    simp only [augDiff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, smul_apply,
      sub_apply, Finsupp.single_apply, smul_eq_mul, eq_comm]
  simp_rw [hterm]
  by_cases hg : g = 0
  · subst hg
    have h0 : x.coeff 0 = - ∑ g' ∈ Finset.univ.erase (0 : ElemAb p h), x.coeff g' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ElemAb p h))] at haug
      exact eq_neg_of_add_eq_zero_left haug
    rw [h0]
    have hsum : ∑ u : {g : ElemAb p h // g ≠ 0},
        x.coeff u.1 * ((if u.1 = 0 then (1 : F) else 0) - (if (0 : ElemAb p h) = 0 then 1 else 0)) =
        - ∑ u : {g : ElemAb p h // g ≠ 0}, x.coeff u.1 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u _
      simp [u.2]
    rw [hsum]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : ElemAb p h)) (fun g' => x.coeff g')]
    apply Finset.sum_nbij (fun g' => ⟨g'.1, (Finset.mem_erase.mp g'.2).1⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Subtype.ext (congr_arg (fun u : {g : ElemAb p h // g ≠ 0} => u.1) hab)
    · intro u _
      exact ⟨⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  · rw [Finset.sum_eq_single (⟨g, hg⟩ : {g : ElemAb p h // g ≠ 0})]
    · simp [Ne.symm hg]
    · intro u _ hne
      have h1 : u.1 ≠ g := fun h => hne (Subtype.ext h)
      simp [h1, Ne.symm hg]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma totalDegree_pow_mat_le {L : Type*} [CommRing L] {m n : ℕ}
    (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) L))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) :
    ∀ l : ℕ, ∀ i j, ((G ^ l) i j).totalDegree ≤ l := by
  intro l
  induction l with
  | zero =>
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ l ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    apply totalDegree_sum_le
    intro k _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 := ih i k
    have h2 := hG k j
    omega

private lemma totalDegree_prod_le {L : Type*} [CommRing L] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin m) L) (k : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ k i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s' his ih =>
    rw [Finset.prod_insert his, Finset.sum_insert his]
    exact le_trans (MvPolynomial.totalDegree_mul _ _)
      (add_le_add (hf i (Finset.mem_insert_self i s'))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma totalDegree_det_le {L : Type*} [CommRing L] {m r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) L)) (l : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ l) :
    A.det.totalDegree ≤ l * r := by
  classical
  rw [Matrix.det_apply]
  apply totalDegree_sum_le
  intro σ _
  have h1 : (Equiv.Perm.sign σ • ∏ j : Fin r, A (σ j) j).totalDegree ≤
      (∏ j : Fin r, A (σ j) j).totalDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) L).totalDegree = 0 := by
      rw [← map_intCast (MvPolynomial.C : L →+* MvPolynomial (Fin m) L), MvPolynomial.totalDegree_C]
    rw [hC, zero_add]
  refine le_trans h1 ?_
  refine le_trans (totalDegree_prod_le Finset.univ (fun j : Fin r => A (σ j) j) (fun _ => l)
    (fun j _ => hA (σ j) j)) ?_
  simp [mul_comm]

private def xOfCoords {p h m : ℕ} (eE : Fin m ≃ {g : ElemAb p h // g ≠ 0})
    (F : Type*) [Field F] [Algebra (ZMod p) F] (a : Fin m → F) : GroupAlg F p h :=
  ∑ i : Fin m, a i • augDiff F p h (eE i).1

private lemma xOfCoords_mem {p h m : ℕ} (eE : Fin m ≃ {g : ElemAb p h // g ≠ 0})
    (F : Type*) [Field F] [Algebra (ZMod p) F] (a : Fin m → F) :
    xOfCoords eE F a ∈ augIdeal F p h := by
  apply Ideal.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (augDiff_mem_augIdeal F p h (eE i).1)

private lemma xOfCoords_surj {p h m : ℕ} [Fact p.Prime] (eE : Fin m ≃ {g : ElemAb p h // g ≠ 0})
    (F : Type*) [Field F] [Algebra (ZMod p) F] (x : GroupAlg F p h) (hx : x ∈ augIdeal F p h) :
    ∃ a : Fin m → F, xOfCoords eE F a = x := by
  refine ⟨fun i => x.coeff (eE i).1, ?_⟩
  unfold xOfCoords
  rw [Equiv.sum_comp eE (fun u : {g : ElemAb p h // g ≠ 0} => x.coeff u.1 • augDiff F p h u.1)]
  exact (augIdeal_eq_sum_augDiff x hx).symm

private lemma toMatrix_actExt_xOfCoords {p h m n : ℕ} [Fact p.Prime]
    (eE : Fin m ≃ {g : ElemAb p h // g ≠ 0})
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (bB : Module.Basis (Fin n) (ZMod p) B)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (a : Fin m → F) :
    LinearMap.toMatrix (bB.baseChange F) (bB.baseChange F) (actExt F B (xOfCoords eE F a)) =
      ∑ i : Fin m, a i • (LinearMap.toMatrix bB bB (groupElemLin B (eE i).1) - 1).map (algebraMap (ZMod p) F) := by
  unfold xOfCoords
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul]
  congr 1
  unfold augDiff
  rw [map_sub, map_sub]
  have h1 : LinearMap.toMatrix (bB.baseChange F) (bB.baseChange F)
      (actExt F B (AddMonoidAlgebra.single (eE i).1 (1 : F))) =
      (LinearMap.toMatrix bB bB (groupElemLin B (eE i).1)).map (algebraMap (ZMod p) F) := by
    ext r c
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, Module.Basis.baseChange_apply,
      actExt, AddMonoidAlgebra.lift_single, one_smul, groupElemExtHom, MonoidHom.coe_mk,
      OneHom.coe_mk, LinearMap.baseChange_tmul]
    rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    rfl
  have h0 : LinearMap.toMatrix (bB.baseChange F) (bB.baseChange F)
      (actExt F B (1 : GroupAlg F p h)) = 1 := by
    rw [map_one, LinearMap.toMatrix_one]
  rw [h1, h0]
  ext r c
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc]

private lemma rankPow_xOfCoords_eq {p h m n : ℕ} [Fact p.Prime]
    (eE : Fin m ≃ {g : ElemAb p h // g ≠ 0})
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    (bB : Module.Basis (Fin n) (ZMod p) B)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (a : Fin m → F) (l : ℕ) :
    rankPow F B (xOfCoords eE F a) l =
      Module.finrank F (LinearMap.range (Matrix.mulVecLin
        ((∑ i : Fin m, a i • (LinearMap.toMatrix bB bB (groupElemLin B (eE i).1) - 1).map (algebraMap (ZMod p) F)) ^ l))) := by
  unfold rankPow
  let bF := bB.baseChange F
  let M := LinearMap.toMatrix bF bF ((actExt F B (xOfCoords eE F a)) ^ l)
  have hM_eq : M = (∑ i : Fin m, a i • (LinearMap.toMatrix bB bB (groupElemLin B (eE i).1) - 1).map (algebraMap (ZMod p) F)) ^ l := by
    have hpow : LinearMap.toMatrixAlgEquiv bF ((actExt F B (xOfCoords eE F a)) ^ l) =
        (LinearMap.toMatrixAlgEquiv bF (actExt F B (xOfCoords eE F a))) ^ l := map_pow _ _ _
    change LinearMap.toMatrixAlgEquiv bF ((actExt F B (xOfCoords eE F a)) ^ l) = _
    rw [hpow]
    congr 1
    exact toMatrix_actExt_xOfCoords eE bB F a
  rw [← hM_eq]
  let eV : TensorProduct (ZMod p) F B ≃ₗ[F] (Fin n → F) := bF.equivFun
  have hconj : Matrix.mulVecLin M =
      eV.toLinearMap.comp (((actExt F B (xOfCoords eE F a)) ^ l).comp eV.symm.toLinearMap) := by
    apply LinearMap.ext
    intro v
    ext i
    simp [M, eV, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Module.Basis.equivFun_symm_apply, map_sum, map_smul, mul_comm]
  rw [hconj, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearEquiv.finrank_map_eq]

/-! ## Main Theorem: Lemma 6.2 (`jres:minor`) -/

/-- **Lemma 6.2 (`jres:minor`).**
Let `p` be a prime, `E = (ℤ/p)^h`, `B` an `n`-dimensional `ZMod p[E]`-module,
and `K` a finite field of cardinality `p^d` extending `ZMod p`.
For integers `2 ≤ T < p`, let `r_l = genericRankPow B l` be the generic rank of `x^l` on `B`
over the algebraic closure of `ZMod p`. Then there exists a single `x ∈ J_K` such that
`rankPow K B x l ≤ r_l` for all `1 ≤ l < T` and
`2 * p^d * ∑ l ∈ Finset.Ico 1 T, (r_l - rankPow K B x l) ≤ n * T * (T - 1)`. -/
theorem jres_minor {p h : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d T : ℕ) (hd : 1 ≤ d) (hcard : Fintype.card K = p ^ d)
    (hT1 : 2 ≤ T) (hTp : T < p) :
    ∃ x ∈ augIdeal K p h,
      (∀ l ∈ Finset.Ico 1 T, rankPow K B x l ≤ genericRankPow p h B l) ∧
      2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) ≤
        Module.finrank (ZMod p) B * T * (T - 1) := by
  classical
  let L := AlgebraicClosure (ZMod p)
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  let ι : K →ₐ[ZMod p] L := IsAlgClosed.lift
  let n := Module.finrank (ZMod p) B
  let bB : Module.Basis (Fin n) (ZMod p) B := Module.finBasis (ZMod p) B
  let E0 := {g : ElemAb p h // g ≠ 0}
  let m := Fintype.card E0
  let eE : Fin m ≃ E0 := (Fintype.equivFin E0).symm
  let M_diff : Fin m → Matrix (Fin n) (Fin n) (ZMod p) := fun i =>
    LinearMap.toMatrix bB bB (groupElemLin B (eE i).1) - 1
  let G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) L) :=
    ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) L) •
      (M_diff i).map (algebraMap (ZMod p) (MvPolynomial (Fin m) L))
  have hG_deg : ∀ i j, (G i j).totalDegree ≤ 1 := by
    intro i j
    dsimp only [G]
    rw [Matrix.sum_apply]
    apply totalDegree_sum_le
    intro k _
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    have hC : (algebraMap (ZMod p) (MvPolynomial (Fin m) L) (M_diff k i j)).totalDegree = 0 := by
      change (MvPolynomial.C (algebraMap (ZMod p) L (M_diff k i j))).totalDegree = 0
      exact MvPolynomial.totalDegree_C _
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [hC, add_zero]
    exact le_of_eq (MvPolynomial.totalDegree_X k)
  have hG_eval : ∀ (a : Fin m → L) (l : ℕ),
      (G ^ l).map (MvPolynomial.eval a) =
        (∑ i : Fin m, (a i • (M_diff i).map (algebraMap (ZMod p) L) : Matrix (Fin n) (Fin n) L)) ^ l := by
    intro a l
    change (RingHom.mapMatrix (MvPolynomial.eval a)) (G ^ l) = _
    rw [map_pow]
    congr 1
    dsimp only [G]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, MvPolynomial.eval_X]
    congr 1
    change MvPolynomial.eval a (MvPolynomial.C (algebraMap (ZMod p) L (M_diff i r c))) = _
    exact MvPolynomial.eval_C _
  have hrank_ι : ∀ (a : Fin m → K) (l : ℕ),
      rankPow K B (xOfCoords eE K a) l = rankPow L B (xOfCoords eE L (fun i => ι (a i))) l := by
    intro a l
    rw [rankPow_xOfCoords_eq eE bB K a l, rankPow_xOfCoords_eq eE bB L (fun i => ι (a i)) l]
    have hmap : ((∑ i : Fin m, a i • (M_diff i).map (algebraMap (ZMod p) K)) ^ l).map ι.toRingHom =
        (∑ i : Fin m, ι (a i) • (M_diff i).map (algebraMap (ZMod p) L)) ^ l := by
      change (RingHom.mapMatrix ι.toRingHom) _ = _
      rw [map_pow]
      congr 1
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      ext r c
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, AlgHom.commutes]
    change _ = Module.finrank L (LinearMap.range (Matrix.mulVecLin
      ((∑ i : Fin m, ι (a i) • (M_diff i).map (algebraMap (ZMod p) L)) ^ l)))
    rw [← hmap, rank_map_fieldHom ι.toRingHom]
  have hrank_le_gen : ∀ (a : Fin m → K) (l : ℕ),
      rankPow K B (xOfCoords eE K a) l ≤ genericRankPow p h B l := by
    intro a l
    rw [hrank_ι a l]
    unfold genericRankPow
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro r ⟨x, _, rfl⟩
      unfold rankPow
      have hdimL : Module.finrank L (TensorProduct (ZMod p) L B) = n := by
        rw [Module.finrank_eq_card_basis (bB.baseChange L), Fintype.card_fin]
      exact le_trans (Submodule.finrank_le _) (le_of_eq hdimL)
    · exact ⟨xOfCoords eE L (fun i => ι (a i)), xOfCoords_mem eE L _, rfl⟩
  have hex_minor : ∀ l : ℕ, ∃ P : MvPolynomial (Fin m) L,
      P ≠ 0 ∧ P.totalDegree ≤ l * n ∧
      ∀ a : Fin m → K,
        genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l ≤ polyOrd P (fun i => ι (a i)) := by
    intro l
    let S_rk : Set ℕ := {r : ℕ | ∃ x ∈ augIdeal L p h, rankPow L B x l = r}
    have hS_ne : S_rk.Nonempty := ⟨rankPow L B 0 l, 0, Submodule.zero_mem _, rfl⟩
    have hS_bdd : BddAbove S_rk := by
      refine ⟨n, ?_⟩
      rintro r ⟨x, _, rfl⟩
      unfold rankPow
      have hdimL : Module.finrank L (TensorProduct (ZMod p) L B) = n := by
        rw [Module.finrank_eq_card_basis (bB.baseChange L), Fintype.card_fin]
      exact le_trans (Submodule.finrank_le _) (le_of_eq hdimL)
    have hmem_sup : genericRankPow p h B l ∈ S_rk := Nat.sSup_mem hS_ne hS_bdd
    rcases hmem_sup with ⟨x₀, hx₀_mem, hx₀_rk⟩
    obtain ⟨a₀, rfl⟩ := xOfCoords_surj eE L x₀ hx₀_mem
    set r_l := genericRankPow p h B l
    have hr_le_n : r_l ≤ n := by
      rw [← hx₀_rk]
      unfold rankPow
      have hdimL : Module.finrank L (TensorProduct (ZMod p) L B) = n := by
        rw [Module.finrank_eq_card_basis (bB.baseChange L), Fintype.card_fin]
      exact le_trans (Submodule.finrank_le _) (le_of_eq hdimL)
    have hr_eq : Module.finrank L (LinearMap.range (Matrix.mulVecLin ((G ^ l).map (MvPolynomial.eval a₀)))) = r_l := by
      rw [hG_eval a₀ l, ← rankPow_xOfCoords_eq eE bB L a₀ l, hx₀_rk]
    obtain ⟨rowIdx, colIdx, hdet_a0⟩ := exists_submatrix_det_ne_zero_of_rank ((G ^ l).map (MvPolynomial.eval a₀))
    let row' : Fin r_l → Fin n := fun i => rowIdx (Fin.cast hr_eq.symm i)
    let col' : Fin r_l → Fin n := fun j => colIdx (Fin.cast hr_eq.symm j)
    let subG : Matrix (Fin r_l) (Fin r_l) (MvPolynomial (Fin m) L) := (G ^ l).submatrix row' col'
    have hdet_eval_a0 : MvPolynomial.eval a₀ subG.det ≠ 0 := by
      rw [RingHom.map_det]
      have hsub_eq : (RingHom.mapMatrix (MvPolynomial.eval a₀)) subG =
          (((G ^ l).map (MvPolynomial.eval a₀)).submatrix rowIdx colIdx).submatrix
            (finCongr hr_eq.symm) (finCongr hr_eq.symm) := by
        ext i j; rfl
      rw [hsub_eq, Matrix.det_submatrix_equiv_self (finCongr hr_eq.symm)]
      exact hdet_a0
    have hP_ne : subG.det ≠ 0 := fun h0 => hdet_eval_a0 (by simp [h0])
    have hP_deg : subG.det.totalDegree ≤ l * n := by
      refine le_trans (totalDegree_det_le subG l (fun i j => totalDegree_pow_mat_le G hG_deg l _ _)) ?_
      exact Nat.mul_le_mul_left l hr_le_n
    refine ⟨subG.det, hP_ne, hP_deg, ?_⟩
    intro a
    have hsub_rk_le : Module.finrank L (LinearMap.range (Matrix.mulVecLin (subG.map (MvPolynomial.eval (fun i => ι (a i)))))) ≤
        rankPow K B (xOfCoords eE K a) l := by
      rw [hrank_ι a l, rankPow_xOfCoords_eq eE bB L (fun i => ι (a i)) l, ← hG_eval (fun i => ι (a i)) l]
      obtain ⟨rSub, cSub, hdet_sub⟩ :=
        exists_submatrix_det_ne_zero_of_rank (subG.map (MvPolynomial.eval (fun i => ι (a i))))
      have hsub_eq : (subG.map (MvPolynomial.eval (fun i => ι (a i)))).submatrix rSub cSub =
          ((G ^ l).map (MvPolynomial.eval (fun i => ι (a i)))).submatrix (row' ∘ rSub) (col' ∘ cSub) := by
        ext i j; rfl
      rw [hsub_eq] at hdet_sub
      exact rank_ge_of_submatrix_det_ne_zero _ (row' ∘ rSub) (col' ∘ cSub) hdet_sub
    have hdrop := rank_drop_le_polyOrd_det subG (fun i => ι (a i)) hP_ne
    omega
  choose P hP_ne hP_deg hP_drop using hex_minor
  let S : Finset L := Finset.univ.image ι
  have hS_card : S.card = p ^ d := by
    have hinj : Function.Injective (ι : K → L) := ι.toRingHom.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let eKS : K ≃ S :=
    { toFun := fun c => ⟨ι c, Finset.mem_image_of_mem ι (Finset.mem_univ c)⟩
      invFun := fun s => Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun c => ι.injective (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem ι (Finset.mem_univ c)))).2
      right_inv := fun s => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  have hsum_ord : ∀ l ∈ Finset.Ico 1 T,
      p ^ d * ∑ a : Fin m → K, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l) ≤
        (l * n) * (p ^ d) ^ m := by
    intro l _
    have h1 : ∑ a : Fin m → K, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l) ≤
        ∑ a : Fin m → S, polyOrd (P l) (fun i => (a i).1) := by
      let eFun : (Fin m → K) ≃ (Fin m → S) := Equiv.piCongrRight fun _ => eKS
      rw [← Equiv.sum_comp eFun]
      apply Finset.sum_le_sum
      intro a _
      exact hP_drop l a
    have h2 := sum_polyOrd_le S m (P l) (l * n) (hP_ne l) (hP_deg l)
    rw [hS_card] at h2
    exact le_trans (Nat.mul_le_mul_left _ h1) h2
  have hsum_Ico : 2 * ∑ l ∈ Finset.Ico 1 T, l = T * (T - 1) := by
    have h1 : ∀ k : ℕ, 2 * ∑ l ∈ Finset.Ico 1 k, l = k * (k - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1), mul_add, ih]
          simp only [Nat.add_sub_cancel]
          ring
    exact h1 T
  have htotal : ∑ a : Fin m → K,
      (2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l)) ≤
      (Finset.univ : Finset (Fin m → K)).card * (n * T * (T - 1)) := by
    have hcard_fun : (Finset.univ : Finset (Fin m → K)).card = (p ^ d) ^ m := by
      simp [Fintype.card_pi, hcard]
    rw [hcard_fun]
    calc ∑ a : Fin m → K,
          (2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l))
        = 2 * ∑ l ∈ Finset.Ico 1 T,
            (p ^ d * ∑ a : Fin m → K, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ∑ l ∈ Finset.Ico 1 T, ((l * n) * (p ^ d) ^ m) :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum hsum_ord)
      _ = (2 * ∑ l ∈ Finset.Ico 1 T, l) * (n * (p ^ d) ^ m) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ = T * (T - 1) * (n * (p ^ d) ^ m) := by rw [hsum_Ico]
      _ = (p ^ d) ^ m * (n * T * (T - 1)) := by ring
  have hne_fun : (Finset.univ : Finset (Fin m → K)).Nonempty := by
    have : Nonempty K := Fintype.card_pos_iff.mp (by rw [hcard]; exact pow_pos (Fact.out : p.Prime).pos d)
    exact ⟨fun _ => Classical.arbitrary K, Finset.mem_univ _⟩
  by_contra hnone
  push Not at hnone
  have hgt : ∀ a ∈ (Finset.univ : Finset (Fin m → K)),
      n * T * (T - 1) + 1 ≤
        2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l) := by
    intro a _
    have h1 := hnone (xOfCoords eE K a) (xOfCoords_mem eE K a) (fun l _ => hrank_le_gen a l)
    change n * T * (T - 1) < _ at h1
    omega
  have hsum_gt : (Finset.univ : Finset (Fin m → K)).card * (n * T * (T - 1) + 1) ≤
      ∑ a : Fin m → K,
        (2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B (xOfCoords eE K a) l)) := by
    calc (Finset.univ : Finset (Fin m → K)).card * (n * T * (T - 1) + 1)
        = ∑ _a : Fin m → K, (n * T * (T - 1) + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum hgt
  have hcard_pos : 0 < (Finset.univ : Finset (Fin m → K)).card := Finset.Nonempty.card_pos hne_fun
  have hstrict : (Finset.univ : Finset (Fin m → K)).card * (n * T * (T - 1)) <
      (Finset.univ : Finset (Fin m → K)).card * (n * T * (T - 1) + 1) := by
    rw [mul_add, mul_one]; omega
  omega

end CarlssonExcess
