-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs
public import CarlssonExcess.SubgroupStabilizer
public import CarlssonExcess.GenericRankMinor
public import CarlssonExcess.MultiplicityCut

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Helper lemmas for Theorem 6.1 (`jres:short`) -/

private lemma codim_inf_le {p h : ℕ} [Fact p.Prime]
    (A B : Submodule (ZMod p) (ElemAb p h)) :
    Module.finrank (ZMod p) (ElemAb p h ⧸ (A ⊓ B)) ≤
      Module.finrank (ZMod p) (ElemAb p h ⧸ A) +
      Module.finrank (ZMod p) (ElemAb p h ⧸ B) := by
  let f : ElemAb p h →ₗ[ZMod p] (ElemAb p h ⧸ A) × (ElemAb p h ⧸ B) :=
    LinearMap.prod A.mkQ B.mkQ
  have hker : LinearMap.ker f = A ⊓ B := by
    ext x
    simp [f, LinearMap.mem_ker, Prod.ext_iff, Submodule.Quotient.mk_eq_zero]
  have h1 : Module.finrank (ZMod p) (ElemAb p h ⧸ (A ⊓ B)) =
      Module.finrank (ZMod p) (LinearMap.range f) := by
    rw [← hker]
    exact LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)
  rw [h1]
  calc Module.finrank (ZMod p) (LinearMap.range f)
      ≤ Module.finrank (ZMod p) ((ElemAb p h ⧸ A) × (ElemAb p h ⧸ B)) := Submodule.finrank_le _
    _ = Module.finrank (ZMod p) (ElemAb p h ⧸ A) + Module.finrank (ZMod p) (ElemAb p h ⧸ B) :=
      Module.finrank_prod

private lemma codim_finset_inf_le {p h : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (H : ι → Submodule (ZMod p) (ElemAb p h)) :
    Module.finrank (ZMod p) (ElemAb p h ⧸ (s.inf H)) ≤
      ∑ i ∈ s, Module.finrank (ZMod p) (ElemAb p h ⧸ H i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have : Subsingleton (ElemAb p h ⧸ (⊤ : Submodule (ZMod p) (ElemAb p h))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact le_trans (codim_inf_le (H a) (s.inf H)) (Nat.add_le_add_left ih _)

private lemma augIdeal_eq_span_augDiff {p h : ℕ} (K : Type*) [Field K] :
    augIdeal K p h = Ideal.span {x : GroupAlg K p h | ∃ g : ElemAb p h, x = augDiff K p h g} := by
  apply le_antisymm
  · intro x hx
    change augHom K p h x = 0 at hx
    have hx_sum : x = ∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : K) := by
      have h1 := Finsupp.sum_single x.coeff
      rw [Finsupp.sum] at h1
      apply AddMonoidAlgebra.coeffEquiv.injective
      change x.coeff = (∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : K)).coeff
      rw [AddMonoidAlgebra.coeff_sum]
      conv_lhs => rw [← h1]
      apply Finset.sum_congr rfl
      intro g _
      rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hcoeff_sum : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
      have h1 : augHom K p h x = ∑ g ∈ x.coeff.support, x.coeff g := by
        conv_lhs => rw [hx_sum]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [map_smul, augHom, AddMonoidAlgebra.lift_single]
        simp
      rw [← h1, hx]
    have hdiff_eq : x = ∑ g ∈ x.coeff.support, (algebraMap K (GroupAlg K p h) (x.coeff g)) * augDiff K p h g := by
      have h0 : ∑ g ∈ x.coeff.support, x.coeff g • (1 : GroupAlg K p h) = 0 := by
        rw [← Finset.sum_smul, hcoeff_sum, zero_smul]
      calc x = x - 0 := (sub_zero x).symm
        _ = (∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : K)) -
            (∑ g ∈ x.coeff.support, x.coeff g • (1 : GroupAlg K p h)) := by rw [← hx_sum, h0]
        _ = ∑ g ∈ x.coeff.support, x.coeff g • (AddMonoidAlgebra.single g (1 : K) - 1) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro g _; rw [smul_sub]
        _ = ∑ g ∈ x.coeff.support, (algebraMap K (GroupAlg K p h) (x.coeff g)) * augDiff K p h g := by
          apply Finset.sum_congr rfl
          intro g _; rw [Algebra.smul_def]; rfl
    rw [hdiff_eq]
    apply Ideal.sum_mem
    intro g _
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    exact augDiff_mem_augIdeal K p h g

private lemma augIdeal_pow_p_eq_zero {p h : ℕ} [Fact p.Prime] (K : Type*) [Field K] [CharP K p]
    {x : GroupAlg K p h} (hx : x ∈ augIdeal K p h) : x ^ p = 0 := by
  haveI : CharP (GroupAlg K p h) p := charP_of_injective_algebraMap (algebraMap K _).injective p
  let I : Ideal (GroupAlg K p h) :=
    { carrier := {a | a ^ p = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [add_pow_char, ha, hb, add_zero]
      zero_mem' := by simp [zero_pow (Fact.out : p.Prime).ne_zero]
      smul_mem' := fun r {a} ha => by
        simp only [Set.mem_setOf_eq, smul_eq_mul] at ha ⊢
        rw [mul_pow, ha, mul_zero] }
  have hle : augIdeal K p h ≤ I := by
    rw [augIdeal_eq_span_augDiff K, Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    change (augDiff K p h g) ^ p = 0
    rw [augDiff, sub_pow_char]
    have hpow : (AddMonoidAlgebra.single g (1 : K)) ^ p = 1 := by
      rw [AddMonoidAlgebra.single_pow, one_pow]
      have hpg : p • g = 0 := by
        ext i
        simp [ZMod.natCast_self]
      rw [hpg, AddMonoidAlgebra.one_def]
    rw [hpow, one_pow, sub_self]
  exact hle hx

private lemma finrank_ker_succ_quot_anti {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Module.End K V) (i : ℕ) :
    Module.finrank K (LinearMap.ker (X ^ (i + 2)) ⧸
      (LinearMap.ker (X ^ (i + 1))).comap (LinearMap.ker (X ^ (i + 2))).subtype) ≤
    Module.finrank K (LinearMap.ker (X ^ (i + 1)) ⧸
      (LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype) := by
  let f : LinearMap.ker (X ^ (i + 2)) →ₗ[K]
      (LinearMap.ker (X ^ (i + 1)) ⧸
        (LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype) :=
    ((LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype).mkQ.comp
      (X.restrict (p := LinearMap.ker (X ^ (i + 2))) (q := LinearMap.ker (X ^ (i + 1))) (by
        intro v hv
        simp only [LinearMap.mem_ker] at hv ⊢
        rw [pow_succ, mul_apply_eq_comp] at hv
        exact hv))
  have hker : LinearMap.ker f =
      (LinearMap.ker (X ^ (i + 1))).comap (LinearMap.ker (X ^ (i + 2))).subtype := by
    ext ⟨v, hv⟩
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.restrict_apply]
    rw [pow_succ, mul_apply_eq_comp]
  have h1 : Module.finrank K (LinearMap.ker (X ^ (i + 2)) ⧸ LinearMap.ker f) =
      Module.finrank K (LinearMap.range f) :=
    LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange f)
  rw [← hker, h1]
  exact Submodule.finrank_le _

private lemma finrank_ker_succ_quot_mono {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Module.End K V) {i j : ℕ} (hij : i ≤ j) :
    Module.finrank K (LinearMap.ker (X ^ (j + 1)) ⧸
      (LinearMap.ker (X ^ j)).comap (LinearMap.ker (X ^ (j + 1))).subtype) ≤
    Module.finrank K (LinearMap.ker (X ^ (i + 1)) ⧸
      (LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype) := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (finrank_ker_succ_quot_anti X _) ih

private lemma finrank_ker_sub_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Module.End K V) (T : ℕ) (hT : 1 ≤ T) :
    T * Module.finrank K (LinearMap.ker (X ^ T) ⧸
      (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) ≤
    Module.finrank K V := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0) with ⟨T', rfl⟩
  change (T' + 1) * Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
      (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype) ≤
    Module.finrank K V
  have hstep : ∀ m : ℕ, Module.finrank K (LinearMap.ker (X ^ (m + 1))) =
      Module.finrank K (LinearMap.ker (X ^ m)) +
      Module.finrank K (LinearMap.ker (X ^ (m + 1)) ⧸
        (LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype) := by
    intro m
    have hle : LinearMap.ker (X ^ m) ≤ LinearMap.ker (X ^ (m + 1)) := by
      intro v hv
      simp only [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
    have hq := Submodule.finrank_quotient_add_finrank
      ((LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype)
    have hcm : Module.finrank K ((LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype) =
        Module.finrank K (LinearMap.ker (X ^ m)) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    omega
  have hsum : ∀ n : ℕ, Module.finrank K (LinearMap.ker (X ^ n)) =
      ∑ i ∈ Finset.range n, Module.finrank K (LinearMap.ker (X ^ (i + 1)) ⧸
        (LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have : LinearMap.ker (X ^ 0) = ⊥ := LinearMap.ker_id
      rw [this, finrank_bot]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, hstep m]
  have hle_sum : (T' + 1) * Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
      (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype) ≤
      ∑ i ∈ Finset.range (T' + 1), Module.finrank K (LinearMap.ker (X ^ (i + 1)) ⧸
        (LinearMap.ker (X ^ i)).comap (LinearMap.ker (X ^ (i + 1))).subtype) := by
    have hconst : (T' + 1) * Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
        (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype) =
        ∑ _i ∈ Finset.range (T' + 1), Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
          (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype) := by
      simp
    rw [hconst]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact finrank_ker_succ_quot_mono X (by omega)
  exact le_trans hle_sum (by rw [← hsum (T' + 1)]; exact Submodule.finrank_le _)

private lemma finrank_quot_ker_sup_range_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Module.End K V) (m : ℕ) :
    Module.finrank K (V ⧸ (LinearMap.ker (X ^ m) ⊔ LinearMap.range X)) =
    Module.finrank K (LinearMap.ker (X ^ (m + 1)) ⧸
      (LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (X ^ m) ⊔ LinearMap.range X)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (X ^ m)) (LinearMap.range X)
  have h3 := LinearMap.finrank_range_add_finrank_ker X
  have hinf : LinearMap.ker (X ^ m) ⊓ LinearMap.range X =
      (LinearMap.ker (X ^ (m + 1))).map X := by
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨hv, u, rfl⟩
      refine ⟨u, ?_, rfl⟩
      rw [pow_succ, mul_apply_eq_comp]
      exact hv
    · rintro ⟨u, hu, rfl⟩
      rw [pow_succ, mul_apply_eq_comp] at hu
      exact ⟨hu, u, rfl⟩
  have hmap : Module.finrank K ((LinearMap.ker (X ^ (m + 1))).map X) +
      Module.finrank K (LinearMap.ker X) = Module.finrank K (LinearMap.ker (X ^ (m + 1))) := by
    let rX : LinearMap.ker (X ^ (m + 1)) →ₗ[K] V := X.comp (LinearMap.ker (X ^ (m + 1))).subtype
    have hrng : LinearMap.range rX = (LinearMap.ker (X ^ (m + 1))).map X := by
      ext v; simp [rX]
    have hker : LinearMap.ker rX = (LinearMap.ker X).comap (LinearMap.ker (X ^ (m + 1))).subtype := by
      ext ⟨v, hv⟩; simp [rX]
    have hle : LinearMap.ker X ≤ LinearMap.ker (X ^ (m + 1)) := by
      intro v hv
      simp only [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ, mul_apply_eq_comp, hv, map_zero]
    have hker_dim : Module.finrank K (LinearMap.ker rX) = Module.finrank K (LinearMap.ker X) := by
      rw [hker]
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    have hrn := LinearMap.finrank_range_add_finrank_ker rX
    rw [hrng, hker_dim] at hrn
    exact hrn
  have hle_m : LinearMap.ker (X ^ m) ≤ LinearMap.ker (X ^ (m + 1)) := by
    intro v hv
    simp only [LinearMap.mem_ker] at hv ⊢
    rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
  have hq := Submodule.finrank_quotient_add_finrank
    ((LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype)
  have hcm : Module.finrank K ((LinearMap.ker (X ^ m)).comap (LinearMap.ker (X ^ (m + 1))).subtype) =
      Module.finrank K (LinearMap.ker (X ^ m)) :=
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle_m)
  rw [hinf] at h2
  omega

private lemma finrank_quot_ker_sup_range_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Module.End K V) (T w : ℕ) (hT : 1 ≤ T) :
    Module.finrank K (V ⧸ (LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w))) ≤
    w * Module.finrank K (LinearMap.ker (X ^ T) ⧸
      (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0) with ⟨T', rfl⟩
  change Module.finrank K (V ⧸ (LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ w))) ≤
    w * Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
      (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype)
  induction w with
  | zero =>
    simp only [zero_mul]
    have htop : LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ 0) = ⊤ := by
      have hr : LinearMap.range (X ^ 0) = ⊤ := LinearMap.range_id
      rw [hr, sup_top_eq]
    rw [htop]
    have : Subsingleton (V ⧸ (⊤ : Submodule K V)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton]
  | succ w ih =>
    have hle : LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ (w + 1)) ≤
        LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ w) := by
      apply sup_le_sup_left
      rintro _ ⟨v, rfl⟩
      exact ⟨X v, by rw [pow_succ, mul_apply_eq_comp]⟩
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ (w + 1)))
    have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ w))
    let S_big : Submodule K V := LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ w)
    let S_small : Submodule K S_big :=
      (LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ (w + 1))).comap S_big.subtype
    let g : V →ₗ[K] (S_big ⧸ S_small) :=
      S_small.mkQ.comp (LinearMap.codRestrict S_big (X ^ w) fun v =>
        Submodule.mem_sup_right (LinearMap.mem_range_self (X ^ w) v))
    have hsurj : Function.Surjective g := by
      rintro ⟨⟨u, hu⟩⟩
      rcases Submodule.mem_sup.mp hu with ⟨a, ha, b, ⟨v, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      change Submodule.Quotient.mk (⟨(X ^ w) v, _⟩ : S_big) =
        Submodule.Quotient.mk (⟨a + (X ^ w) v, hu⟩ : S_big)
      rw [Submodule.Quotient.eq]
      change (X ^ w) v - (a + (X ^ w) v) ∈ LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ (w + 1))
      rw [show (X ^ w) v - (a + (X ^ w) v) = -a by abel]
      exact Submodule.neg_mem _ (Submodule.mem_sup_left ha)
    have hker_le : LinearMap.ker (X ^ (T' + 1 + w)) ⊔ LinearMap.range X ≤ LinearMap.ker g := by
      apply sup_le
      · intro v hv
        simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, S_small, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.codRestrict_apply]
        apply Submodule.mem_sup_left
        simp only [LinearMap.mem_ker] at hv ⊢
        rw [pow_add, mul_apply_eq_comp] at hv
        exact hv
      · rintro _ ⟨v, rfl⟩
        simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, S_small, Submodule.mem_comap, Submodule.coe_subtype,
          LinearMap.codRestrict_apply]
        apply Submodule.mem_sup_right
        exact ⟨v, by rw [pow_succ, mul_apply_eq_comp]⟩
    have hstep_dim : Module.finrank K (S_big ⧸ S_small) ≤
        Module.finrank K (V ⧸ (LinearMap.ker (X ^ (T' + 1 + w)) ⊔ LinearMap.range X)) := by
      let qg := (LinearMap.ker (X ^ (T' + 1 + w)) ⊔ LinearMap.range X).liftQ g hker_le
      have hqg_surj : Function.Surjective qg := by
        intro y; obtain ⟨v, rfl⟩ := hsurj y; exact ⟨Submodule.Quotient.mk v, rfl⟩
      have hrg : LinearMap.range qg = ⊤ := LinearMap.range_eq_top.mpr hqg_surj
      have hrn := LinearMap.finrank_range_add_finrank_ker qg
      rw [hrg, finrank_top] at hrn
      omega
    have hstep_mono : Module.finrank K (V ⧸ (LinearMap.ker (X ^ (T' + 1 + w)) ⊔ LinearMap.range X)) ≤
        Module.finrank K (LinearMap.ker (X ^ (T' + 1)) ⧸
          (LinearMap.ker (X ^ T')).comap (LinearMap.ker (X ^ (T' + 1))).subtype) := by
      rw [finrank_quot_ker_sup_range_one]
      exact finrank_ker_succ_quot_mono X (by omega)
    have hsq := Submodule.finrank_quotient_add_finrank S_small
    have hcm : Module.finrank K S_small =
        Module.finrank K ↥(LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ (w + 1))) :=
      LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    have hSbig : Module.finrank K S_big =
        Module.finrank K ↥(LinearMap.ker (X ^ (T' + 1)) ⊔ LinearMap.range (X ^ w)) := rfl
    rw [Nat.add_mul, one_mul]
    omega

set_option maxHeartbeats 600000 in
/-- **Theorem 6.1 (`jres:short`, Modular Subgroup Restriction Theorem).**
Let `p` be a prime, `E = (ℤ/p)^h`, and `B` any `n`-dimensional `ZMod p[E]`-module.
For positive integers `d, w, T` with `2 ≤ T < p`, put
`ρ = d * ((w + 1) / T + T * (T - 1) / p^d)` and `f = 2 * ⌈p / w⌉ + 5 * (2T - 1)`.
Then there exists a subgroup `H ≤ E` with `codim H ≤ ρ * n` and `J_H^f B = 0`. -/
theorem jres_short {p h : ℕ} [Fact p.Prime]
    {B : Type*} [AddCommGroup B] [Module (ZMod p) B]
    [Module (GroupAlg (ZMod p) p h) B]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) B]
    [FiniteDimensional (ZMod p) B]
    (d w T : ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w) (hT1 : 2 ≤ T) (hTp : T < p) :
    let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
    let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
    ∃ H : Submodule (ZMod p) (ElemAb p h),
      (Module.finrank (ZMod p) (ElemAb p h ⧸ H) : ℝ) ≤
        ρ * (Module.finrank (ZMod p) B : ℝ) ∧
      ((subgroupAugIdeal (ZMod p) p h H) ^ f) •
        (⊤ : Submodule (GroupAlg (ZMod p) p h) B) = ⊥ := by
  classical
  intro ρ f
  have : NeZero d := ⟨by omega⟩
  let K := GaloisField p d
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ d := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p d (by omega)
  have hfin_d : Module.finrank (ZMod p) K = d := by
    have hc1 := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hcard] at hc1
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    exact (Nat.pow_right_injective hp1 hc1).symm
  -- Step 1: Apply Lemma 6.2 (`jres_minor`) to obtain x ∈ J_K
  obtain ⟨x, hx, hrank_le, hsum_δ⟩ :=
    jres_minor (p := p) (h := h) (K := K) (B := B) d T hd hcard hT1 hTp
  let V := TensorProduct (ZMod p) K B
  let X : Module.End K V := actExt K B x
  have hXp : X ^ p = 0 := by
    rw [← map_pow, augIdeal_pow_p_eq_zero K hx, map_zero]
  -- Give V a GroupAlg K p h-module structure via actExt K B
  letI : Module (GroupAlg K p h) V := Module.compHom V (actExt K B).toRingHom
  haveI : IsScalarTower K (GroupAlg K p h) V :=
    { smul_assoc := fun c a v => by
        change actExt K B (c • a) v = c • actExt K B a v
        rw [map_smul, LinearMap.smul_apply] }
  have hdimV : Module.finrank K V = Module.finrank (ZMod p) B := by
    let bB := Module.finBasis (ZMod p) B
    let bV : Module.Basis (Fin (Module.finrank (ZMod p) B)) K V := bB.baseChange K
    rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  -- Helper: any kernel or image of X^k is a GroupAlg K p h-submodule of V
  have hker_sub : ∀ k : ℕ, ∃ S : Submodule (GroupAlg K p h) V,
      (S : Set V) = (LinearMap.ker (X ^ k) : Set V) := by
    intro k
    refine ⟨{ carrier := (LinearMap.ker (X ^ k) : Set V)
              add_mem' := fun ha hb => Submodule.add_mem _ ha hb
              zero_mem' := Submodule.zero_mem _
              smul_mem' := fun a v hv => by
                change (X ^ k) (actExt K B a v) = 0
                have hcomm : X ^ k * actExt K B a = actExt K B a * X ^ k := by
                  simp only [X, ← map_pow, ← map_mul, mul_comm]
                have h1 := LinearMap.congr_fun hcomm v
                simp only [mul_apply_eq_comp] at h1
                rw [h1, hv, map_zero] }, rfl⟩
  have hrng_sub : ∀ k : ℕ, ∃ S : Submodule (GroupAlg K p h) V,
      (S : Set V) = (LinearMap.range (X ^ k) : Set V) := by
    intro k
    refine ⟨{ carrier := (LinearMap.range (X ^ k) : Set V)
              add_mem' := fun ha hb => Submodule.add_mem _ ha hb
              zero_mem' := Submodule.zero_mem _
              smul_mem' := fun a v hv => by
                rcases hv with ⟨u, rfl⟩
                refine ⟨actExt K B a u, ?_⟩
                have hcomm : X ^ k * actExt K B a = actExt K B a * X ^ k := by
                  simp only [X, ← map_pow, ← map_mul, mul_comm]
                exact LinearMap.congr_fun hcomm u }, rfl⟩
  obtain ⟨BT_mod, hBT_set⟩ := hker_sub T
  obtain ⟨BT1_mod, hBT1_set⟩ := hker_sub (T - 1)
  obtain ⟨Xw_mod, hXw_set⟩ := hrng_sub w
  -- Step 2: Apply Lemma 6.3 (`jres_small`) for each 1 ≤ l < T
  have hsmall : ∀ l ∈ Finset.Ico 1 T,
      ∃ H : Submodule (ZMod p) (ElemAb p h),
        Module.finrank (ZMod p) (ElemAb p h ⧸ H) ≤
          2 * d * (genericRankPow p h B l - rankPow K B x l) ∧
        ∀ g : Fin 5 → ElemAb p h, (∀ i, g i ∈ H) →
          (List.ofFn (fun i => actMultSpace K B x (augDiff K p h (g i)) l)).prod = 0 := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    exact jres_small d l hfin_d hl.1 (lt_trans hl.2 hTp) x hx
  choose Hl hHl_codim hHl_kill using hsmall
  -- Step 3: Apply stabilizer_bound_ext to Q₁ = V / (B_T + X^w V) and Q₂ = B_T / B_{T-1}
  letI : AddCommGroup V := inferInstance
  let Q1 := V ⧸ (BT_mod ⊔ Xw_mod)
  letI : HasQuotient (↥BT_mod) (Submodule (GroupAlg K p h) ↥BT_mod) := Submodule.hasQuotient
  let Q2 := ↥BT_mod ⧸ (BT1_mod.comap BT_mod.subtype)
  -- Check FiniteDimensional K Q1 and Q2 via equivalence with K-quotients
  have hBT_eq : BT_mod.restrictScalars K = LinearMap.ker (X ^ T) := SetLike.coe_injective hBT_set
  have hBT1_eq : BT1_mod.restrictScalars K = LinearMap.ker (X ^ (T - 1)) := SetLike.coe_injective hBT1_set
  have hXw_eq : Xw_mod.restrictScalars K = LinearMap.range (X ^ w) := SetLike.coe_injective hXw_set
  have hmem_Q1 : ∀ v : V, v ∈ BT_mod ⊔ Xw_mod ↔ v ∈ LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w) := by
    intro v
    change v ∈ (BT_mod ⊔ Xw_mod).restrictScalars K ↔ _
    rw [Submodule.restrictScalars_sup, hBT_eq, hXw_eq]
  let toQ1_fun : Q1 → (V ⧸ (LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w))) :=
    Quotient.lift (Submodule.Quotient.mk (p := LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w)))
      (fun a b hab => by
        rw [Submodule.Quotient.eq]
        exact (hmem_Q1 (a - b)).mp ((Submodule.quotientRel_def (BT_mod ⊔ Xw_mod)).mp hab))
  let toQ1 : Q1 →ₗ[K] (V ⧸ (LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w))) :=
    { toFun := toQ1_fun
      map_add' := fun x y => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          induction y using Submodule.Quotient.induction_on with
          | H b => rfl
      map_smul' := fun c x => by
        induction x using Submodule.Quotient.induction_on with
        | H a => rfl }
  let eQ1 : Q1 ≃ₗ[K] (V ⧸ (LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w))) :=
    LinearEquiv.ofBijective toQ1
      ⟨fun x y hxy => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          induction y using Submodule.Quotient.induction_on with
          | H b =>
            rw [Submodule.Quotient.eq]
            exact (hmem_Q1 (a - b)).mpr ((Submodule.Quotient.eq _).mp hxy),
       fun y => by
        induction y using Submodule.Quotient.induction_on with
        | H a => exact ⟨Submodule.Quotient.mk a, rfl⟩⟩
  letI : HasQuotient (↥(LinearMap.ker (X ^ T))) (Submodule K ↥(LinearMap.ker (X ^ T))) :=
    Submodule.hasQuotient
  let toQ2_fun : Q2 → (↥(LinearMap.ker (X ^ T)) ⧸
      (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) :=
    Quotient.lift
      (fun v : ↥BT_mod => Submodule.Quotient.mk
        (p := (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype)
        ⟨v.1, by have hv := v.2; rwa [← SetLike.mem_coe, hBT_set] at hv⟩)
      (fun a b hab => by
        rw [Submodule.Quotient.eq]
        change a.1 - b.1 ∈ LinearMap.ker (X ^ (T - 1))
        have h1 : a - b ∈ BT1_mod.comap BT_mod.subtype :=
          (Submodule.quotientRel_def (BT1_mod.comap BT_mod.subtype)).mp hab
        change a.1 - b.1 ∈ BT1_mod at h1
        rwa [← SetLike.mem_coe, hBT1_set] at h1)
  let toQ2 : Q2 →ₗ[K] (↥(LinearMap.ker (X ^ T)) ⧸
      (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) :=
    { toFun := toQ2_fun
      map_add' := fun x y => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          induction y using Submodule.Quotient.induction_on with
          | H b => rfl
      map_smul' := fun c x => by
        induction x using Submodule.Quotient.induction_on with
        | H a => rfl }
  let eQ2 : Q2 ≃ₗ[K] (↥(LinearMap.ker (X ^ T)) ⧸
      (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) :=
    LinearEquiv.ofBijective toQ2
      ⟨fun x y hxy => by
        induction x using Submodule.Quotient.induction_on with
        | H a =>
          induction y using Submodule.Quotient.induction_on with
          | H b =>
            rw [Submodule.Quotient.eq]
            change a.1 - b.1 ∈ BT1_mod
            rw [← SetLike.mem_coe, hBT1_set]
            have hsub := (Submodule.Quotient.eq _).mp
              (hxy : Submodule.Quotient.mk (p := (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype)
                ⟨a.1, by have hv := a.2; rwa [← SetLike.mem_coe, hBT_set] at hv⟩ =
                Submodule.Quotient.mk (p := (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype)
                ⟨b.1, by have hv := b.2; rwa [← SetLike.mem_coe, hBT_set] at hv⟩)
            exact hsub,
       fun y => by
        induction y using Submodule.Quotient.induction_on with
        | H a =>
          exact ⟨Submodule.Quotient.mk ⟨a.1, by rw [← SetLike.mem_coe, hBT_set]; exact a.2⟩, rfl⟩⟩
  haveI : FiniteDimensional K Q1 := LinearEquiv.finiteDimensional eQ1.symm
  haveI : FiniteDimensional K Q2 := LinearEquiv.finiteDimensional eQ2.symm
  obtain ⟨H1, hH1_codim, hH1_kill⟩ := stabilizer_bound_ext (p := p) (h := h) (K := K) (Y := Q1)
  obtain ⟨H2, hH2_codim, hH2_kill⟩ := stabilizer_bound_ext (p := p) (h := h) (K := K) (Y := Q2)
  -- Step 4: Intersect all subgroups
  let H_all : Submodule (ZMod p) (ElemAb p h) :=
    H1 ⊓ H2 ⊓ (Finset.Ico 1 T).attach.inf (fun l => Hl l.1 l.2)
  refine ⟨H_all, ?_, ?_⟩
  · -- Codimension bound: codim H_all ≤ ρ * n
    have hcod1 : Module.finrank (ZMod p) (ElemAb p h ⧸ H_all) ≤
        Module.finrank (ZMod p) (ElemAb p h ⧸ H1) +
        Module.finrank (ZMod p) (ElemAb p h ⧸ H2) +
        ∑ l ∈ (Finset.Ico 1 T).attach,
          Module.finrank (ZMod p) (ElemAb p h ⧸ Hl l.1 l.2) := by
      have hcA := codim_inf_le (H1 ⊓ H2) ((Finset.Ico 1 T).attach.inf (fun l => Hl l.1 l.2))
      have hcB := codim_inf_le H1 H2
      have hcC := codim_finset_inf_le (Finset.Ico 1 T).attach (fun l => Hl l.1 l.2)
      change Module.finrank (ZMod p) (ElemAb p h ⧸ (H1 ⊓ H2 ⊓ (Finset.Ico 1 T).attach.inf (fun l => Hl l.1 l.2))) ≤ _
      omega
    have hsum_Hl : ∑ l ∈ (Finset.Ico 1 T).attach,
        Module.finrank (ZMod p) (ElemAb p h ⧸ Hl l.1 l.2) ≤
        2 * d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) := by
      calc ∑ l ∈ (Finset.Ico 1 T).attach, Module.finrank (ZMod p) (ElemAb p h ⧸ Hl l.1 l.2)
          ≤ ∑ l ∈ (Finset.Ico 1 T).attach,
              2 * d * (genericRankPow p h B l.1 - rankPow K B x l.1) :=
            Finset.sum_le_sum fun l _ => hHl_codim l.1 l.2
        _ = 2 * d * ∑ l ∈ (Finset.Ico 1 T).attach,
              (genericRankPow p h B l.1 - rankPow K B x l.1) := (Finset.mul_sum _ _ _).symm
        _ = 2 * d * ∑ l ∈ Finset.Ico 1 T,
              (genericRankPow p h B l - rankPow K B x l) := by
            congr 1
            exact Finset.sum_attach (Finset.Ico 1 T) (fun l => genericRankPow p h B l - rankPow K B x l)
    have hdimQ1 : Module.finrank K Q1 ≤
        w * Module.finrank K (LinearMap.ker (X ^ T) ⧸
          (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) := by
      rw [LinearEquiv.finrank_eq eQ1]
      exact finrank_quot_ker_sup_range_pow X T w (by omega)
    have hdimQ2 : Module.finrank K Q2 =
        Module.finrank K (LinearMap.ker (X ^ T) ⧸
          (LinearMap.ker (X ^ (T - 1))).comap (LinearMap.ker (X ^ T)).subtype) :=
      LinearEquiv.finrank_eq eQ2
    have hQ_bound : T * (Module.finrank K Q1 + Module.finrank K Q2) ≤
        (w + 1) * Module.finrank (ZMod p) B := by
      have hT_sub := finrank_ker_sub_le X T (by omega)
      rw [hdimV] at hT_sub
      rw [← hdimQ2] at hdimQ1 hT_sub
      calc T * (Module.finrank K Q1 + Module.finrank K Q2)
          ≤ T * (w * Module.finrank K Q2 + Module.finrank K Q2) :=
            Nat.mul_le_mul_left T (Nat.add_le_add_right hdimQ1 _)
        _ = (w + 1) * (T * Module.finrank K Q2) := by ring
        _ ≤ (w + 1) * Module.finrank (ZMod p) B := Nat.mul_le_mul_left _ hT_sub
    have hcod_nat : Module.finrank (ZMod p) (ElemAb p h ⧸ H_all) ≤
        d * (Module.finrank K Q1 + Module.finrank K Q2) +
        2 * d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) := by
      rw [hfin_d] at hH1_codim hH2_codim
      rw [Nat.mul_add]
      omega
    have hcod_real : (Module.finrank (ZMod p) (ElemAb p h ⧸ H_all) : ℝ) ≤
        (d : ℝ) * ((Module.finrank K Q1 + Module.finrank K Q2 : ℕ) : ℝ) +
        (d : ℝ) * ((2 * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) : ℕ) : ℝ) := by
      have h1 : (Module.finrank (ZMod p) (ElemAb p h ⧸ H_all) : ℝ) ≤
          ((d * (Module.finrank K Q1 + Module.finrank K Q2) +
            2 * d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) : ℕ) : ℝ) := by
        exact_mod_cast hcod_nat
      push_cast at h1 ⊢
      linarith
    have hterm1 : ((Module.finrank K Q1 + Module.finrank K Q2 : ℕ) : ℝ) ≤
        ((w + 1 : ℝ) / (T : ℝ)) * (Module.finrank (ZMod p) B : ℝ) := by
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
      have h1 : ((T * (Module.finrank K Q1 + Module.finrank K Q2) : ℕ) : ℝ) ≤
          (((w + 1) * Module.finrank (ZMod p) B : ℕ) : ℝ) := by exact_mod_cast hQ_bound
      push_cast at h1 ⊢
      linarith
    have hterm2 : ((2 * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) : ℕ) : ℝ) ≤
        ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)) * (Module.finrank (ZMod p) B : ℝ) := by
      have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
        positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hpd_pos]
      have h1 : ((2 * p ^ d * ∑ l ∈ Finset.Ico 1 T, (genericRankPow p h B l - rankPow K B x l) : ℕ) : ℝ) ≤
          ((Module.finrank (ZMod p) B * T * (T - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_δ
      have hTge : 1 ≤ T := by omega
      push_cast [Nat.cast_sub hTge] at h1 ⊢
      linarith
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc (Module.finrank (ZMod p) (ElemAb p h ⧸ H_all) : ℝ)
        ≤ (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) * (Module.finrank (ZMod p) B : ℝ)) +
          (d : ℝ) * (((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)) * (Module.finrank (ZMod p) B : ℝ)) := by
          nlinarith
      _ = ρ * (Module.finrank (ZMod p) B : ℝ) := by simp only [ρ]; ring
  · -- Vanishing J_H^f B = 0: first show J_H^f V = 0, then descend via b ↦ 1 ⊗ b
    let JH_K : Ideal (GroupAlg K p h) := subgroupAugIdeal K p h H_all
    have hJH_le_H1 : JH_K ≤ subgroupAugIdeal K p h H1 :=
      Ideal.span_mono fun _ ⟨g, hg, heq⟩ => ⟨g, hg.1.1, heq⟩
    have hJH_le_H2 : JH_K ≤ subgroupAugIdeal K p h H2 :=
      Ideal.span_mono fun _ ⟨g, hg, heq⟩ => ⟨g, hg.1.2, heq⟩
    have hJH_le_Hl : ∀ (l : ℕ) (hl : l ∈ Finset.Ico 1 T),
        JH_K ≤ subgroupAugIdeal K p h (Hl l hl) := fun l hl =>
      Ideal.span_mono fun _ ⟨g, hg, heq⟩ => ⟨g, by
        have hinf : H_all ≤ Hl l hl := le_trans inf_le_right
          (Finset.inf_le (f := fun i : {i // i ∈ Finset.Ico 1 T} => Hl i.1 i.2)
            (Finset.mem_attach _ ⟨l, hl⟩))
        exact hinf hg, heq⟩
    -- Part A: J_H^{2 * ⌈p/w⌉} V ≤ B_T
    have hstep_Q1 : ∀ a ∈ JH_K ^ 2, ∀ v : V, a • v ∈ BT_mod ⊔ Xw_mod := by
      intro a ha v
      have ha1 : a ∈ (subgroupAugIdeal K p h H1) ^ 2 := Ideal.pow_right_mono hJH_le_H1 2 ha
      have hq0 : a • (Submodule.Quotient.mk v : Q1) = 0 := by
        have hmem : a • (Submodule.Quotient.mk v : Q1) ∈
            ((subgroupAugIdeal K p h H1) ^ 2) • (⊤ : Submodule (GroupAlg K p h) Q1) :=
          Submodule.smul_mem_smul ha1 Submodule.mem_top
        rw [hH1_kill] at hmem
        exact (Submodule.mem_bot _).mp hmem
      exact (Submodule.Quotient.mk_eq_zero _).mp hq0
    have hind_Q1 : ∀ m : ℕ, ∀ a ∈ JH_K ^ (2 * m), ∀ v : V,
        a • v ∈ LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ (m * w)) := by
      intro m
      induction m with
      | zero =>
        intro a _ v
        rw [zero_mul, pow_zero]
        exact Submodule.mem_sup_right ⟨a • v, rfl⟩
      | succ m ih =>
        intro a ha v
        rw [Nat.mul_succ, pow_add, mul_comm] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro a₁ ha₁ a₂ ha₂
          rw [mul_smul]
          have h1 := ih a₂ ha₂ v
          rcases Submodule.mem_sup.mp h1 with ⟨u, hu, y, ⟨z, rfl⟩, heq⟩
          rw [← heq, smul_add]
          apply Submodule.add_mem
          · apply Submodule.mem_sup_left
            change (X ^ T) (actExt K B a₁ u) = 0
            have hcomm : X ^ T * actExt K B a₁ = actExt K B a₁ * X ^ T := by
              simp only [X, ← map_pow, ← map_mul, mul_comm]
            have hc := LinearMap.congr_fun hcomm u
            simp only [mul_apply_eq_comp] at hc
            rw [hc, hu, map_zero]
          · have hcomm : actExt K B a₁ * X ^ (m * w) = X ^ (m * w) * actExt K B a₁ := by
              simp only [X, ← map_pow, ← map_mul, mul_comm]
            have hmv : a₁ • (X ^ (m * w)) z = (X ^ (m * w)) (a₁ • z) :=
              LinearMap.congr_fun hcomm z
            rw [hmv]
            have hz := hstep_Q1 a₁ ha₁ z
            have hz' : a₁ • z ∈ LinearMap.ker (X ^ T) ⊔ LinearMap.range (X ^ w) :=
              (hmem_Q1 (a₁ • z)).mp hz
            rcases Submodule.mem_sup.mp hz' with ⟨u₁, hu₁, y₁, ⟨z₁, rfl⟩, hz_eq⟩
            rw [← hz_eq, map_add]
            apply Submodule.add_mem
            · apply Submodule.mem_sup_left
              simp only [LinearMap.mem_ker] at hu₁ ⊢
              rw [← mul_apply_eq_comp, ← pow_add, add_comm T, pow_add, mul_apply_eq_comp,
                  hu₁, map_zero]
            · apply Submodule.mem_sup_right
              refine ⟨z₁, ?_⟩
              rw [Nat.succ_mul, pow_add, mul_apply_eq_comp]
        · intro a₁ a₂ h₁ h₂
          rw [add_smul]
          exact Submodule.add_mem _ h₁ h₂
    let m_ceil : ℕ := Nat.ceil ((p : ℝ) / (w : ℝ))
    have hBT_land : ∀ a ∈ JH_K ^ (2 * m_ceil), ∀ v : V, a • v ∈ LinearMap.ker (X ^ T) := by
      intro a ha v
      have h1 := hind_Q1 m_ceil a ha v
      have hmw : p ≤ m_ceil * w := by
        have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
        have hc : (p : ℝ) / (w : ℝ) ≤ (m_ceil : ℝ) := Nat.le_ceil _
        have hm : (p : ℝ) ≤ (m_ceil : ℝ) * (w : ℝ) := (div_le_iff₀ hwpos).mp hc
        exact_mod_cast hm
      have hXmw : X ^ (m_ceil * w) = 0 := by
        rw [← Nat.add_sub_of_le hmw, pow_add, hXp, zero_mul]
      rw [hXmw, LinearMap.range_zero, sup_bot_eq] at h1
      exact h1
    -- Part B: Weight filtration F(k) on B_T gives J_H^{5*(2T - 1)} B_T = 0
    let F : ℤ → Submodule K V := fun k =>
      ⨆ (i : ℕ) (l : ℕ) (_ : l ≤ T) (_ : (l : ℤ) - 1 - 2 * (i : ℤ) ≤ k),
        (LinearMap.ker (X ^ l)).map (X ^ i)
    have hF_stable : ∀ (k : ℤ) (a : GroupAlg K p h) (v : V), v ∈ F k → a • v ∈ F k := by
      intro k a v hv
      have hle : (F k).map (actExt K B a) ≤ F k := by
        simp only [F, Submodule.map_iSup]
        apply iSup_le; intro i
        apply iSup_le; intro l
        apply iSup_le; intro hl
        apply iSup_le; intro hk
        apply le_iSup_of_le i
        apply le_iSup_of_le l
        apply le_iSup_of_le hl
        apply le_iSup_of_le hk
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨actExt K B a u, ?_, ?_⟩
        · change (X ^ l) (actExt K B a u) = 0
          have hcomm : X ^ l * actExt K B a = actExt K B a * X ^ l := by
            simp only [X, ← map_pow, ← map_mul, mul_comm]
          have hc := LinearMap.congr_fun hcomm u
          simp only [mul_apply_eq_comp] at hc
          rw [hc, LinearMap.mem_ker.mp hu, map_zero]
        · have hcomm : X ^ i * actExt K B a = actExt K B a * X ^ i := by
            simp only [X, ← map_pow, ← map_mul, mul_comm]
          exact LinearMap.congr_fun hcomm u
      exact hle ⟨v, hv, rfl⟩
    -- Helper: J_H^5 kills C_l for 1 ≤ l < T and B_T / B_{T-1} for l = T
    have hkill_Cl : ∀ (l : ℕ) (hl : l ∈ Finset.Ico 1 T) (a : GroupAlg K p h),
        a ∈ JH_K ^ 5 → ∀ v ∈ LinearMap.ker (X ^ l),
        a • v ∈ LinearMap.ker (X ^ (l - 1)) ⊔ (LinearMap.ker (X ^ (l + 1))).map X := by
      intro l hl a ha v hv
      -- JH_K^5 is spanned by products of 5 elements augDiff K p h g with g ∈ H_all
      have hspan : JH_K ^ 5 = Ideal.span {z : GroupAlg K p h |
          ∃ g : Fin 5 → ElemAb p h, (∀ i, g i ∈ H_all) ∧
            z = (List.ofFn (fun i => augDiff K p h (g i))).prod} := by
        have h1 : JH_K = Ideal.span {z | ∃ g ∈ H_all, z = augDiff K p h g} := rfl
        have hpow : ∀ n : ℕ, JH_K ^ n = Ideal.span {z : GroupAlg K p h |
            ∃ g : Fin n → ElemAb p h, (∀ i, g i ∈ H_all) ∧
              z = (List.ofFn (fun i => augDiff K p h (g i))).prod} := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero]
            apply le_antisymm
            · rw [Ideal.one_eq_top, top_le_iff]
              exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩) isUnit_one
            · rw [Ideal.one_eq_top]
              exact le_top
          | succ n ihn =>
            rw [pow_succ', ihn]
            apply le_antisymm
            · rw [Ideal.mul_le]
              intro r hr s hs
              refine Submodule.span_induction (p := fun r _ => ∀ s ∈ Ideal.span _, r * s ∈ _) ?_ ?_ ?_ ?_ hr s hs
              · rintro _ ⟨g₀, hg₀, rfl⟩ s hs
                refine Submodule.span_induction (p := fun s _ => augDiff K p h g₀ * s ∈ _) ?_ ?_ ?_ ?_ hs
                · rintro _ ⟨g, hg, rfl⟩
                  apply Ideal.subset_span
                  refine ⟨Fin.cons g₀ g, Fin.cases hg₀ hg, ?_⟩
                  simp [List.ofFn_succ]
                · rw [mul_zero]; exact Ideal.zero_mem _
                · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
                · intro c x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
              · intro s _; rw [zero_mul]; exact Ideal.zero_mem _
              · intro x y _ _ hx hy s hs; rw [add_mul]; exact Ideal.add_mem _ (hx s hs) (hy s hs)
              · intro c x _ hx s hs; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ (hx s hs)
            · rw [Ideal.span_le]
              rintro _ ⟨g, hg, rfl⟩
              rw [List.ofFn_succ, List.prod_cons]
              exact Ideal.mul_mem_mul (Ideal.subset_span ⟨g 0, hg 0, rfl⟩)
                (Ideal.subset_span ⟨fun i => g i.succ, fun i => hg i.succ, rfl⟩)
        exact hpow 5
      rw [hspan] at ha
      refine Submodule.span_induction
        (p := fun a _ => a • v ∈ LinearMap.ker (X ^ (l - 1)) ⊔ (LinearMap.ker (X ^ (l + 1))).map X)
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨g, hg, rfl⟩
        have hg_l : ∀ i, g i ∈ Hl l hl := fun i =>
          (le_trans inf_le_right
            (Finset.inf_le (f := fun j : {j // j ∈ Finset.Ico 1 T} => Hl j.1 j.2)
              (Finset.mem_attach _ ⟨l, hl⟩))) (hg i)
        have hzero := hHl_kill l hl g hg_l
        have hv_mem : v ∈ kerPowExt K B x l := hv
        have hprod_apply : ∀ (k : ℕ) (gs : Fin k → ElemAb p h) (u : ↥(kerPowExt K B x l)),
            (List.ofFn (fun i => actMultSpace K B x (augDiff K p h (gs i)) l)).prod
              (Submodule.Quotient.mk u) =
            Submodule.Quotient.mk ⟨((List.ofFn (fun i => augDiff K p h (gs i))).prod) • u.1, by
              have hcomm : X ^ l * actExt K B ((List.ofFn (fun i => augDiff K p h (gs i))).prod) =
                  actExt K B ((List.ofFn (fun i => augDiff K p h (gs i))).prod) * X ^ l := by
                simp only [X, ← map_pow, ← map_mul, mul_comm]
              change (X ^ l) (actExt K B _ u.1) = 0
              have hc := LinearMap.congr_fun hcomm u.1
              simp only [mul_apply_eq_comp] at hc
              rw [hc, u.2, map_zero]⟩ := by
          intro k
          induction k with
          | zero => intro gs u; simp
          | succ k ihk =>
            intro gs u
            rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ihk]
            apply congr_arg Submodule.Quotient.mk
            apply Subtype.ext
            change actExt K B (augDiff K p h (gs 0))
              ((List.ofFn (fun i => augDiff K p h (gs i.succ))).prod • u.1) =
              ((List.ofFn (fun i => augDiff K p h (gs i))).prod) • u.1
            rw [List.ofFn_succ, List.prod_cons, mul_smul]
            rfl
        have hq := hprod_apply 5 g ⟨v, hv_mem⟩
        rw [hzero, LinearMap.zero_apply] at hq
        have hmem := (Submodule.Quotient.mk_eq_zero _).mp hq.symm
        exact hmem
      · simp
      · intro a₁ a₂ _ _ h₁ h₂; rw [add_smul]; exact Submodule.add_mem _ h₁ h₂
      · intro r a₁ _ h₁
        rw [smul_eq_mul, mul_smul]
        rcases Submodule.mem_sup.mp h₁ with ⟨u, hu, y, ⟨z, hz, rfl⟩, heq⟩
        rw [← heq, smul_add]
        apply Submodule.add_mem
        · apply Submodule.mem_sup_left
          change (X ^ (l - 1)) (actExt K B r u) = 0
          have hcomm : X ^ (l - 1) * actExt K B r = actExt K B r * X ^ (l - 1) := by
            simp only [X, ← map_pow, ← map_mul, mul_comm]
          have hc := LinearMap.congr_fun hcomm u
          simp only [mul_apply_eq_comp] at hc
          rw [hc, hu, map_zero]
        · apply Submodule.mem_sup_right
          refine ⟨r • z, ?_, ?_⟩
          · change (X ^ (l + 1)) (actExt K B r z) = 0
            have hcomm : X ^ (l + 1) * actExt K B r = actExt K B r * X ^ (l + 1) := by
              simp only [X, ← map_pow, ← map_mul, mul_comm]
            have hc := LinearMap.congr_fun hcomm z
            simp only [mul_apply_eq_comp] at hc
            rw [hc, hz, map_zero]
          · have hcomm : X * actExt K B r = actExt K B r * X := by
              simp only [X, ← map_mul, mul_comm]
            exact LinearMap.congr_fun hcomm z
    have hkill_BT : ∀ a ∈ JH_K ^ 5, ∀ v ∈ LinearMap.ker (X ^ T),
        a • v ∈ LinearMap.ker (X ^ (T - 1)) := by
      intro a ha v hv
      have h52 : JH_K ^ 5 ≤ JH_K ^ 2 := Ideal.pow_le_pow_right (by omega)
      have ha2 : a ∈ (subgroupAugIdeal K p h H2) ^ 2 :=
        Ideal.pow_right_mono hJH_le_H2 2 (h52 ha)
      have hv_BT : v ∈ BT_mod := by rw [← SetLike.mem_coe, hBT_set]; exact hv
      have hq0 : a • (Submodule.Quotient.mk ⟨v, hv_BT⟩ : Q2) = 0 := by
        have hmem : a • (Submodule.Quotient.mk ⟨v, hv_BT⟩ : Q2) ∈
            ((subgroupAugIdeal K p h H2) ^ 2) • (⊤ : Submodule (GroupAlg K p h) Q2) :=
          Submodule.smul_mem_smul ha2 Submodule.mem_top
        rw [hH2_kill] at hmem
        exact (Submodule.mem_bot _).mp hmem
      have hmem1 : (⟨a • v, BT_mod.smul_mem a hv_BT⟩ : ↥BT_mod) ∈ BT1_mod.comap BT_mod.subtype :=
        (Submodule.Quotient.mk_eq_zero _).mp hq0
      change a • v ∈ BT1_mod at hmem1
      rwa [← SetLike.mem_coe, hBT1_set] at hmem1
    -- Key filtration drop: JH_K^5 maps F k into F (k - 1)
    have hF_drop : ∀ (k : ℤ) (a : GroupAlg K p h), a ∈ JH_K ^ 5 →
        ∀ v ∈ F k, a • v ∈ F (k - 1) := by
      intro k a ha v hv
      have hle : (F k).map (actExt K B a) ≤ F (k - 1) := by
        simp only [F, Submodule.map_iSup]
        apply iSup_le; intro i
        apply iSup_le; intro l
        apply iSup_le; intro hl
        apply iSup_le; intro hk
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hcomm : actExt K B a * X ^ i = X ^ i * actExt K B a := by
          simp only [X, ← map_pow, ← map_mul, mul_comm]
        have hmv : actExt K B a ((X ^ i) u) = (X ^ i) (a • u) := LinearMap.congr_fun hcomm u
        rw [hmv]
        by_cases hlt : (l : ℤ) - 1 - 2 * (i : ℤ) ≤ k - 1
        · apply Submodule.mem_iSup_of_mem i
          apply Submodule.mem_iSup_of_mem l
          apply Submodule.mem_iSup_of_mem hl
          apply Submodule.mem_iSup_of_mem hlt
          refine ⟨a • u, ?_, rfl⟩
          change (X ^ l) (actExt K B a u) = 0
          have hc : X ^ l * actExt K B a = actExt K B a * X ^ l := by
            simp only [X, ← map_pow, ← map_mul, mul_comm]
          have hc' := LinearMap.congr_fun hc u
          simp only [mul_apply_eq_comp] at hc'
          rw [hc', hu, map_zero]
        · have heq : (l : ℤ) - 1 - 2 * (i : ℤ) = k := by omega
          by_cases hl0 : l = 0
          · subst hl0
            rw [SetLike.mem_coe, LinearMap.mem_ker, pow_zero] at hu
            change u = 0 at hu
            subst hu
            simp
          · by_cases hlT : l < T
            · have hmem := hkill_Cl l (Finset.mem_Ico.mpr ⟨by omega, hlT⟩) a ha u hu
              rcases Submodule.mem_sup.mp hmem with ⟨u₁, hu₁, y₁, ⟨u₂, hu₂, rfl⟩, hsum⟩
              rw [← hsum, map_add]
              apply Submodule.add_mem
              · apply Submodule.mem_iSup_of_mem i
                apply Submodule.mem_iSup_of_mem (l - 1)
                apply Submodule.mem_iSup_of_mem (by omega)
                apply Submodule.mem_iSup_of_mem (by omega)
                exact ⟨u₁, hu₁, rfl⟩
              · apply Submodule.mem_iSup_of_mem (i + 1)
                apply Submodule.mem_iSup_of_mem (l + 1)
                apply Submodule.mem_iSup_of_mem (by omega)
                apply Submodule.mem_iSup_of_mem (by omega)
                refine ⟨u₂, hu₂, ?_⟩
                rw [pow_succ, mul_apply_eq_comp]
            · have hl_eq : l = T := by omega
              rw [hl_eq] at hu
              have hmem := hkill_BT a ha u hu
              apply Submodule.mem_iSup_of_mem i
              apply Submodule.mem_iSup_of_mem (T - 1)
              apply Submodule.mem_iSup_of_mem (by omega)
              apply Submodule.mem_iSup_of_mem (by omega)
              exact ⟨a • u, hmem, rfl⟩
      exact hle ⟨v, hv, rfl⟩
    have hF_iter : ∀ (step : ℕ) (a : GroupAlg K p h), a ∈ JH_K ^ (5 * step) →
        ∀ v ∈ F ((T : ℤ) - 1), a • v ∈ F ((T : ℤ) - 1 - (step : ℤ)) := by
      intro step
      induction step with
      | zero =>
        intro a _ v hv
        simpa using hF_stable ((T : ℤ) - 1) a v hv
      | succ step ih =>
        intro a ha v hv
        rw [Nat.mul_succ, pow_add, mul_comm] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro a₁ ha₁ a₂ ha₂
          rw [mul_smul]
          have h1 := ih a₂ ha₂ v hv
          have h2 := hF_drop ((T : ℤ) - 1 - (step : ℤ)) a₁ ha₁ (a₂ • v) h1
          rwa [show (T : ℤ) - 1 - (step : ℤ) - 1 = (T : ℤ) - 1 - ((step + 1 : ℕ) : ℤ) by push_cast; ring] at h2
        · intro a₁ a₂ h₁ h₂
          rw [add_smul]; exact Submodule.add_mem _ h₁ h₂
    have hF_bot : F (-(T : ℤ)) = ⊥ := by
      rw [eq_bot_iff]
      simp only [F]
      apply iSup_le; intro i
      apply iSup_le; intro l
      apply iSup_le; intro hl
      apply iSup_le; intro hk
      rintro _ ⟨u, hu, rfl⟩
      simp only [Submodule.mem_bot]
      by_cases hl0 : l = 0
      · subst hl0
        rw [SetLike.mem_coe, LinearMap.mem_ker, pow_zero] at hu
        change u = 0 at hu
        rw [hu, map_zero]
      · have hli : l ≤ i := by omega
        rw [← Nat.sub_add_cancel hli, pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hu, map_zero]
    have hF_top : LinearMap.ker (X ^ T) ≤ F ((T : ℤ) - 1) := by
      intro v hv
      apply Submodule.mem_iSup_of_mem 0
      apply Submodule.mem_iSup_of_mem T
      apply Submodule.mem_iSup_of_mem le_rfl
      apply Submodule.mem_iSup_of_mem (by omega)
      exact ⟨v, hv, by simp⟩
    -- Combine Part A and Part B: JH_K^f kills V!
    have hkill_V : ∀ a ∈ JH_K ^ f, ∀ v : V, a • v = 0 := by
      intro a ha v
      change a ∈ JH_K ^ (2 * m_ceil + 5 * (2 * T - 1)) at ha
      rw [pow_add, mul_comm] at ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro a₁ ha₁ a₂ ha₂
        rw [mul_smul]
        have h1 : a₂ • v ∈ F ((T : ℤ) - 1) := hF_top (hBT_land a₂ ha₂ v)
        have h2 := hF_iter (2 * T - 1) a₁ ha₁ (a₂ • v) h1
        have hidx : (T : ℤ) - 1 - ((2 * T - 1 : ℕ) : ℤ) = -(T : ℤ) := by omega
        rw [hidx, hF_bot] at h2
        exact (Submodule.mem_bot _).mp h2
      · intro a₁ a₂ h₁ h₂
        rw [add_smul, h₁, h₂, add_zero]
    -- Step 5: Descend from V = K ⊗ B to B via the injective map b ↦ 1 ⊗ b
    rw [eq_bot_iff, Submodule.smul_le]
    intro a ha b _
    rw [Submodule.mem_bot]
    let φ_alg : GroupAlg (ZMod p) p h →ₐ[ZMod p] GroupAlg K p h :=
      AddMonoidAlgebra.lift (ZMod p) (GroupAlg K p h) (ElemAb p h) (AddMonoidAlgebra.of K (ElemAb p h))
    let φ : GroupAlg (ZMod p) p h →+* GroupAlg K p h := φ_alg.toRingHom
    have hφ_single : ∀ (c : ZMod p) (g : ElemAb p h),
        φ (AddMonoidAlgebra.single g c) = AddMonoidAlgebra.single g (algebraMap (ZMod p) K c) := by
      intro c g
      change φ_alg (AddMonoidAlgebra.single g c) = _
      rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.smul_single,
          Algebra.smul_def, mul_one, toAdd_ofAdd]
    have hφ_mem : φ a ∈ JH_K ^ f := by
      have hmap_le : Ideal.map φ (subgroupAugIdeal (ZMod p) p h H_all) ≤ JH_K := by
        unfold subgroupAugIdeal
        rw [Ideal.map_span]
        apply Ideal.span_mono
        rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨g, hg, ?_⟩
        unfold augDiff
        rw [map_sub, map_one, hφ_single, map_one]
      have hpow_le : Ideal.map φ ((subgroupAugIdeal (ZMod p) p h H_all) ^ f) ≤ JH_K ^ f := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hmap_le f
      exact hpow_le (Ideal.mem_map_of_mem φ ha)
    have hact_tmul : ∀ r : GroupAlg (ZMod p) p h,
        (φ r) • ((1 : K) ⊗ₜ[ZMod p] b) = (1 : K) ⊗ₜ[ZMod p] (r • b) := by
      intro r
      have hr_sum : r = ∑ g ∈ r.coeff.support, r.coeff g • AddMonoidAlgebra.single g (1 : ZMod p) := by
        have h1 := Finsupp.sum_single r.coeff
        rw [Finsupp.sum] at h1
        apply AddMonoidAlgebra.coeffEquiv.injective
        change r.coeff = (∑ g ∈ r.coeff.support, r.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)).coeff
        rw [AddMonoidAlgebra.coeff_sum]
        conv_lhs => rw [← h1]
        apply Finset.sum_congr rfl
        intro g _
        rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [hr_sum]
      conv_rhs => rw [hr_sum]
      rw [map_sum, Finset.sum_smul, Finset.sum_smul, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro g _
      have h1 : φ (r.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)) =
          (algebraMap (ZMod p) K (r.coeff g)) • AddMonoidAlgebra.single g (1 : K) := by
        change φ_alg (r.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)) = _
        have h1s : φ_alg (AddMonoidAlgebra.single g (1 : ZMod p)) = AddMonoidAlgebra.single g (1 : K) := by
          simpa [φ] using hφ_single 1 g
        rw [map_smul, h1s, Algebra.smul_def, Algebra.smul_def]
        congr 1
      rw [h1]
      change actExt K B ((algebraMap (ZMod p) K (r.coeff g)) • AddMonoidAlgebra.single g (1 : K))
        ((1 : K) ⊗ₜ[ZMod p] b) = (1 : K) ⊗ₜ[ZMod p] ((r.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)) • b)
      rw [map_smul, LinearMap.smul_apply, actExt, AddMonoidAlgebra.lift_single]
      simp only [one_smul, groupElemExtHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        LinearMap.baseChange_tmul, groupElemLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          ← mul_one ((algebraMap (ZMod p) K) (r.coeff g)), ← Algebra.smul_def,
          TensorProduct.smul_tmul, smul_assoc]
    have hzero_tmul : (1 : K) ⊗ₜ[ZMod p] (a • b) = 0 := by
      rw [← hact_tmul a]
      exact hkill_V (φ a) hφ_mem ((1 : K) ⊗ₜ[ZMod p] b)
    -- Injectivity of b ↦ 1 ⊗ b over field ZMod p with 1 ≠ 0 in K
    have hinj : Function.Injective (fun x : B => (1 : K) ⊗ₜ[ZMod p] x) := by
      let bK_vec := Module.finBasis (ZMod p) K
      have hcoord_ex : ∃ i, bK_vec.repr (1 : K) i ≠ 0 := by
        by_contra hall
        push_neg at hall
        have h0 : bK_vec.repr (1 : K) = 0 := by ext i; exact hall i
        have h10 : (1 : K) = 0 := bK_vec.repr.injective (by simpa using h0)
        exact one_ne_zero h10
      obtain ⟨i, hψ⟩ := hcoord_ex
      let ψ : K →ₗ[ZMod p] ZMod p := bK_vec.coord i
      let proj : V →ₗ[ZMod p] B :=
        (TensorProduct.lid (ZMod p) B).toLinearMap.comp (LinearMap.rTensor B ψ)
      intro x y hxy
      have h2 := congr_arg proj hxy
      simp only [proj, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul] at h2
      exact smul_right_injective B hψ h2
    exact hinj (by simpa using hzero_tmul)

/-- **Corollary 6.5 (`jres:numeric`, finite-prime parameter verification).**
For every prime `p ≥ 32000` with `P = p - 1`, choosing `d = 3`, `w = 10`,
`T = ⌊p / 60⌋`, `c = ⌈P / 8⌉`, and `u = 0` yields `2 ≤ T < p`, `c ≥ 3`,
`ρ * p < 2000`, `2 * ρ * P ≤ c`, and `2 * c + 2 * f + u ≤ P`. -/
theorem jres_numeric_finite (p : ℕ) (hp : 32000 ≤ p) :
    let P : ℕ := p - 1
    let d : ℕ := 3
    let w : ℕ := 10
    let T : ℕ := p / 60
    let c : ℕ := (P + 7) / 8
    let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
    let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
    2 ≤ T ∧ T < p ∧ 3 ≤ c ∧ ρ * (p : ℝ) < 2000 ∧
    2 * ρ * (P : ℝ) ≤ (c : ℝ) ∧ 2 * c + 2 * f ≤ P := by
  intro P d w T c ρ f
  have hT_ge : 533 ≤ T := by omega
  have hT_lt : T < p := by omega
  have hc_ge : 3 ≤ c := by omega
  have hpR : (32000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hTR_lo : (p : ℝ) / 60 - 1 ≤ (T : ℝ) := by
    have h1 : 60 * T + 59 ≥ p := by omega
    have h2 : (p : ℝ) ≤ 60 * (T : ℝ) + 59 := by exact_mod_cast h1
    linarith
  have hTR_hi : (T : ℝ) ≤ (p : ℝ) / 60 := by
    have h1 : 60 * T ≤ p := by omega
    have h2 : 60 * (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hρp : ρ * (p : ℝ) < 2000 := by
    have h1 : (11 : ℝ) / (T : ℝ) * (p : ℝ) ≤ 11 * 60 / (1 - 60 / (p : ℝ)) := by
      have hden : 0 < 1 - 60 / (p : ℝ) := by
        rw [sub_pos, div_lt_one hppos]; linarith
      have hT_low : (p : ℝ) * (1 - 60 / (p : ℝ)) / 60 ≤ (T : ℝ) := by
        have : (p : ℝ) * (1 - 60 / (p : ℝ)) / 60 = (p : ℝ) / 60 - 1 := by
          field_simp [hppos.ne']
        linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hTpos hden]
      have h2 : (p : ℝ) * (1 - 60 / (p : ℝ)) ≤ 60 * (T : ℝ) := by linarith
      nlinarith
    have h1' : (11 : ℝ) / (T : ℝ) * (p : ℝ) < 662 := by
      have hden : (31940 : ℝ) / 32000 ≤ 1 - 60 / (p : ℝ) := by
        have : 60 / (p : ℝ) ≤ 60 / 32000 := by
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
        linarith
      have h2 : 11 * 60 / (1 - 60 / (p : ℝ)) ≤ 11 * 60 / (31940 / 32000) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      linarith
    have h2 : ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 3) * (p : ℝ) ≤ 1 / 3600 := by
      have hnum : (T : ℝ) * ((T : ℝ) - 1) ≤ (p : ℝ) ^ 2 / 3600 := by nlinarith
      have h3 : ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 3) * (p : ℝ) =
          (T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 2 := by
        field_simp [hppos.ne']
      rw [h3, div_le_iff₀ (by positivity)]
      linarith
    have hρ_expand : ρ * (p : ℝ) = 3 * ((11 : ℝ) / (T : ℝ) * (p : ℝ) +
        ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 3) * (p : ℝ)) := by
      simp only [ρ, d, w]
      push_cast
      ring
    linarith
  have h2ρP : 2 * ρ * (P : ℝ) ≤ (c : ℝ) := by
    have hP_le : (P : ℝ) ≤ (p : ℝ) := by
      have : P ≤ p := by omega
      exact_mod_cast this
    have hc_lo : (P : ℝ) / 8 ≤ (c : ℝ) := by
      have h1 : P ≤ 8 * c := by omega
      have h2 : (P : ℝ) ≤ 8 * (c : ℝ) := by exact_mod_cast h1
      linarith
    have hρ_lt : ρ < 2000 / (p : ℝ) := (lt_div_iff₀ hppos).mpr hρp
    have hρ_le : 2 * ρ ≤ 1 / 8 := by
      have : 2000 / (p : ℝ) ≤ 2000 / 32000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      linarith
    have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    nlinarith
  have h2c2f : 2 * c + 2 * f ≤ P := by
    have hceil : Nat.ceil ((p : ℝ) / ((w : ℕ) : ℝ)) ≤ p / 10 + 1 := by
      rw [Nat.ceil_le]
      have h1 : p ≤ 10 * (p / 10 + 1) := by omega
      have h2 : (p : ℝ) ≤ 10 * ((p / 10 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      dsimp only [w]
      push_cast at h2 ⊢
      linarith
    have hf_le : f ≤ 2 * (p / 10 + 1) + 5 * (2 * (p / 60) - 1) := by
      dsimp only [f, T]
      omega
    dsimp only [c, P] at *
    omega
  exact ⟨by omega, hT_lt, hc_ge, hρp, h2ρP, h2c2f⟩

set_option maxHeartbeats 400000 in
/-- **Corollary 6.5 (`jres:numeric`, asymptotic parameter verification).**
For all sufficiently large `p`, setting `P = p - 1`, `d = 2`, `w = ⌈p^(1/3) / 2⌉`,
`T = ⌊4 p^(2/3) / 9⌋`, `c = ⌈2 ρ P⌉`, and `u = ⌊p - 26 p^(2/3)⌋` satisfies
`1 ≤ w`, `2 ≤ T < p`, `3 ≤ c`, `2 * ρ * P ≤ c`, and `2 * c + 2 * f + u ≤ P`. -/
theorem jres_numeric_asymptotic :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      let P : ℕ := p - 1
      let d : ℕ := 2
      let w : ℕ := Nat.ceil ((p : ℝ) ^ ((1 : ℝ) / 3) / 2)
      let T : ℕ := Nat.floor (4 * (p : ℝ) ^ ((2 : ℝ) / 3) / 9)
      let ρ : ℝ := (d : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T * (T - 1) : ℝ) / ((p : ℝ) ^ d)))
      let f : ℕ := 2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1)
      let c : ℕ := Nat.ceil (2 * ρ * (P : ℝ))
      let u : ℕ := Nat.floor ((p : ℝ) - 26 * (p : ℝ) ^ ((2 : ℝ) / 3))
      1 ≤ w ∧ 2 ≤ T ∧ T < p ∧ 3 ≤ c ∧
      2 * ρ * (P : ℝ) ≤ (c : ℝ) ∧ 2 * c + 2 * f + u ≤ P := by
  refine ⟨10 ^ 12, fun p hp => ?_⟩
  intro P d w T ρ f c u
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge : (10 ^ 12 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  set x : ℝ := (p : ℝ) ^ ((1 : ℝ) / 3) with hx_def
  have hx_ge : (10000 : ℝ) ≤ x := by
    have h1 : (10000 : ℝ) ^ (3 : ℝ) = (10 ^ 12 : ℝ) := by norm_num
    have h2 : (10000 : ℝ) = ((10 ^ 12 : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [← h1, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2, hx_def]
    exact Real.rpow_le_rpow (by norm_num) hp_ge (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hx3 : x ^ 3 = (p : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hx2 : (p : ℝ) ^ ((2 : ℝ) / 3) = x ^ 2 := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
  -- Bounds on w, T
  have hw_lo : x / 2 ≤ (w : ℝ) := Nat.le_ceil _
  have hw_hi : (w : ℝ) ≤ x / 2 + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x / 2 by linarith)
    linarith
  have hw1 : 1 ≤ w := by
    have : (1 : ℝ) ≤ (w : ℝ) := by linarith
    exact_mod_cast this
  have hT_hi : (T : ℝ) ≤ 4 * x ^ 2 / 9 := by
    rw [← hx2]; exact Nat.floor_le (by positivity)
  have hT_lo : 4 * x ^ 2 / 9 - 1 ≤ (T : ℝ) := by
    have h1 := Nat.lt_floor_add_one (4 * (p : ℝ) ^ ((2 : ℝ) / 3) / 9)
    change 4 * (p : ℝ) ^ ((2 : ℝ) / 3) / 9 < (T : ℝ) + 1 at h1
    rw [hx2] at h1
    linarith
  have hT2 : 2 ≤ T := by
    have : (2 : ℝ) ≤ (T : ℝ) := by nlinarith
    exact_mod_cast this
  have hTp : T < p := by
    have : (T : ℝ) < (p : ℝ) := by nlinarith [hx3]
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hρ_lo : 9 / (4 * x) ≤ ρ := by
    have h1 : (x / 2) / (4 * x ^ 2 / 9) ≤ (w + 1 : ℝ) / (T : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hT_pos]
      nlinarith
    have h2 : (x / 2) / (4 * x ^ 2 / 9) = 9 / (8 * x) := by field_simp [hx_pos.ne']; ring
    have h3 : (0 : ℝ) ≤ ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 2) := by
      have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
      have : 0 ≤ (T : ℝ) - 1 := by linarith
      positivity
    change 9 / (4 * x) ≤ (2 : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 2))
    have h94 : 2 * (9 / (8 * x)) = 9 / (4 * x) := by ring
    linarith
  have hρ_hi : ρ ≤ (9 / 4 + 1 / 500) / x := by
    have hterm1 : (w + 1 : ℝ) / (T : ℝ) ≤ (x / 2 + 2) / (4 * x ^ 2 / 9 - 1) := by
      have hden : 0 < 4 * x ^ 2 / 9 - 1 := by nlinarith
      rw [div_le_div_iff₀ hT_pos hden]
      nlinarith
    have hterm1' : (x / 2 + 2) / (4 * x ^ 2 / 9 - 1) ≤ (9 / 8 + 1 / 2000) / x := by
      have hden : 0 < 4 * x ^ 2 / 9 - 1 := by nlinarith
      rw [div_le_div_iff₀ hden hx_pos]
      nlinarith
    have hterm2 : (T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 2 ≤ (1 / 2000) / x := by
      have hp2 : (p : ℝ) ^ 2 = x ^ 6 := by rw [← hx3]; ring
      rw [hp2, div_le_div_iff₀ (by positivity) hx_pos]
      have hTsq : (T : ℝ) * ((T : ℝ) - 1) ≤ (4 * x ^ 2 / 9) ^ 2 := by nlinarith
      have hx5 : (4 * x ^ 2 / 9) ^ 2 * x ≤ (1 / 2000) * x ^ 6 := by nlinarith
      nlinarith
    change (2 : ℝ) * (((w + 1 : ℝ) / (T : ℝ)) + ((T : ℝ) * ((T : ℝ) - 1) / (p : ℝ) ^ 2)) ≤
      (9 / 4 + 1 / 500) / x
    have h2_eq : 2 * ((9 / 8 + 1 / 2000) / x + (1 / 2000) / x) = (9 / 4 + 1 / 500) / x := by ring
    linarith
  have hP_eq : (P : ℝ) = x ^ 3 - 1 := by
    have h1 : 1 ≤ p := by omega
    change ((p - 1 : ℕ) : ℝ) = x ^ 3 - 1
    rw [Nat.cast_sub h1, Nat.cast_one, hx3]
  have hc_lo : 3 ≤ c := by
    have h1 : (3 : ℝ) ≤ 2 * ρ * (P : ℝ) := by
      have h2 : 9 / (4 * x) * (x ^ 3 - 1) = 9 * x ^ 2 / 4 - 9 / (4 * x) := by
        field_simp [hx_pos.ne']
      have h3 : 9 / (4 * x) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [hρ_lo, hP_eq]
    have h2 : (3 : ℝ) ≤ (c : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have h2ρP_le_c : 2 * ρ * (P : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
  have hc_hi : (c : ℝ) ≤ (9 / 2 + 1 / 250) * x ^ 2 + 1 := by
    have h1 : 2 * ρ * (P : ℝ) ≤ (9 / 2 + 1 / 250) * x ^ 2 := by
      have hP_le : (P : ℝ) ≤ x ^ 3 := by linarith
      have h2 : 2 * ((9 / 4 + 1 / 500) / x) * x ^ 3 = (9 / 2 + 1 / 250) * x ^ 2 := by
        field_simp [hx_pos.ne']; ring
      have hρ_nn : 0 ≤ ρ := by linarith [hρ_lo, show (0 : ℝ) < 9 / (4 * x) by positivity]
      calc 2 * ρ * (P : ℝ) ≤ 2 * ρ * x ^ 3 := by nlinarith
        _ ≤ 2 * ((9 / 4 + 1 / 500) / x) * x ^ 3 := by nlinarith
        _ = (9 / 2 + 1 / 250) * x ^ 2 := h2
    have h2 : (c : ℝ) < 2 * ρ * (P : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by
        have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
        have hρ_nn : 0 ≤ ρ := by linarith [hρ_lo, show (0 : ℝ) < 9 / (4 * x) by positivity]
        positivity)
    linarith
  have hpw_ceil : (Nat.ceil ((p : ℝ) / (w : ℝ)) : ℝ) ≤ 2 * x ^ 2 + 1 := by
    have h1 : (p : ℝ) / (w : ℝ) ≤ 2 * x ^ 2 := by
      have hwpos : (0 : ℝ) < (w : ℝ) := by linarith
      rw [div_le_iff₀ hwpos, ← hx3]
      nlinarith
    have h2 : (Nat.ceil ((p : ℝ) / (w : ℝ)) : ℝ) < (p : ℝ) / (w : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hf_hi : (f : ℝ) ≤ (4 + 40 / 9) * x ^ 2 + 2 := by
    have h1 : (f : ℝ) = 2 * (Nat.ceil ((p : ℝ) / (w : ℝ)) : ℝ) + 5 * ((2 * T - 1 : ℕ) : ℝ) := by
      show ((2 * Nat.ceil ((p : ℝ) / (w : ℝ)) + 5 * (2 * T - 1) : ℕ) : ℝ) = _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    have h2T : 1 ≤ 2 * T := by omega
    have hsub : ((2 * T - 1 : ℕ) : ℝ) = 2 * (T : ℝ) - 1 := by
      rw [Nat.cast_sub h2T, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [h1, hsub]
    nlinarith
  have hu_hi : (u : ℝ) ≤ x ^ 3 - 26 * x ^ 2 := by
    have h0 : 0 ≤ (p : ℝ) - 26 * (p : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hx2, ← hx3]; nlinarith
    have h1 : (u : ℝ) ≤ (p : ℝ) - 26 * (p : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le h0
    rwa [hx2, ← hx3] at h1
  have hsum_R : ((2 * c + 2 * f + u : ℕ) : ℝ) ≤ (P : ℝ) := by
    have hcast : ((2 * c + 2 * f + u : ℕ) : ℝ) = 2 * (c : ℝ) + 2 * (f : ℝ) + (u : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    have hx2_ge : (10 ^ 8 : ℝ) ≤ x ^ 2 := by nlinarith
    have h1 : 2 * (c : ℝ) + 2 * (f : ℝ) + (u : ℝ) ≤
        2 * ((9 / 2 + 1 / 250) * x ^ 2 + 1) + 2 * ((4 + 40 / 9) * x ^ 2 + 2) + (x ^ 3 - 26 * x ^ 2) := by
      linarith [hc_hi, hf_hi, hu_hi]
    have h2 : 2 * ((9 / 2 + 1 / 250) * x ^ 2 + 1) + 2 * ((4 + 40 / 9) * x ^ 2 + 2) + (x ^ 3 - 26 * x ^ 2) ≤
        x ^ 3 - 1 := by
      linarith [hx2_ge]
    linarith [hP_eq]
  have hsum_nat : 2 * c + 2 * f + u ≤ P := Nat.cast_le.mp hsum_R
  exact ⟨hw1, hT2, hTp, hc_lo, h2ρP_le_c, hsum_nat⟩

end CarlssonExcess
