-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs
public import CarlssonExcess.NilBase.NilThreshold

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Range stabilization and nilpotency exponent bound -/

private lemma range_pow_succ_le {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    (Y : Module.End k T) (m : ℕ) :
    LinearMap.range (Y ^ (m + 1)) ≤ LinearMap.range (Y ^ m) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨Y v, by rw [pow_succ, Module.End.mul_apply]⟩

private lemma range_pow_succ_eq_map {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    (Y : Module.End k T) (a : ℕ) :
    LinearMap.range (Y ^ (a + 1)) = (LinearMap.range (Y ^ a)).map Y := by
  ext w
  simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(Y ^ a) v, ⟨v, rfl⟩, by rw [pow_succ', Module.End.mul_apply]⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, by rw [pow_succ', Module.End.mul_apply]⟩

private lemma range_pow_eq_of_eq {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    (Y : Module.End k T) {i : ℕ}
    (h : LinearMap.range (Y ^ (i + 1)) = LinearMap.range (Y ^ i)) :
    ∀ d : ℕ, LinearMap.range (Y ^ (i + d)) = LinearMap.range (Y ^ i)
  | 0 => by simp
  | d + 1 => by
    rw [← add_assoc, range_pow_succ_eq_map, range_pow_eq_of_eq Y h d,
      ← range_pow_succ_eq_map, h]

private lemma range_pow_stabilize {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] (Y : Module.End k T) {m : ℕ} (hm : Module.finrank k T ≤ m) :
    LinearMap.range (Y ^ m) = LinearMap.range (Y ^ Module.finrank k T) := by
  let n := Module.finrank k T
  suffices hst : ∃ i ≤ n, LinearMap.range (Y ^ (i + 1)) = LinearMap.range (Y ^ i) by
    rcases hst with ⟨i, hi, heq⟩
    have h1 : LinearMap.range (Y ^ (i + (m - i))) = LinearMap.range (Y ^ i) :=
      range_pow_eq_of_eq Y heq (m - i)
    have h2 : LinearMap.range (Y ^ (i + (n - i))) = LinearMap.range (Y ^ i) :=
      range_pow_eq_of_eq Y heq (n - i)
    rw [show i + (m - i) = m by omega] at h1
    rw [show i + (n - i) = n by omega] at h2
    exact h1.trans h2.symm
  by_contra hne
  have hlt : ∀ i ≤ n,
      Module.finrank k (LinearMap.range (Y ^ (i + 1))) <
        Module.finrank k (LinearMap.range (Y ^ i)) := by
    intro i hi
    have hle := Submodule.finrank_mono (range_pow_succ_le Y i)
    refine lt_of_le_of_ne hle fun hfeq => hne ⟨i, hi, ?_⟩
    exact Submodule.eq_of_le_of_finrank_eq (range_pow_succ_le Y i) hfeq
  have hdesc : ∀ j ≤ n + 1,
      Module.finrank k (LinearMap.range (Y ^ j)) + j ≤
        Module.finrank k (LinearMap.range (Y ^ 0)) := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlt j (by omega)
      omega
  have htop : Module.finrank k (LinearMap.range (Y ^ 0)) ≤ n :=
    Submodule.finrank_le _
  have hbad := hdesc (n + 1) le_rfl
  omega

private lemma pow_finrank_eq_zero {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    [FiniteDimensional k T] {Y : Module.End k T} (hnil : IsNilpotent Y) :
    Y ^ Module.finrank k T = 0 := by
  rcases hnil with ⟨M, hM⟩
  have h1 : LinearMap.range (Y ^ max M (Module.finrank k T)) =
      LinearMap.range (Y ^ Module.finrank k T) :=
    range_pow_stabilize Y (le_max_right M _)
  have h2 : Y ^ max M (Module.finrank k T) = 0 := by
    rw [show max M (Module.finrank k T) = M + (max M (Module.finrank k T) - M) by omega,
      pow_add, hM, zero_mul]
  ext v
  have hv : (Y ^ Module.finrank k T) v ∈
      LinearMap.range (Y ^ max M (Module.finrank k T)) := by
    rw [h1]
    exact ⟨v, rfl⟩
  rcases hv with ⟨u, hu⟩
  rw [← hu, h2, LinearMap.zero_apply, LinearMap.zero_apply]

/-! ## Polynomial rank families and simultaneous open maximization -/

private def IsPolyVec {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (g : k → W) : Prop :=
  ∀ φ : Module.Dual k W, ∃ P : Polynomial k, ∀ t : k, φ (g t) = P.eval t

private lemma isPolyVec_const {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (w : W) : IsPolyVec (fun _ : k => w) := fun φ =>
  ⟨Polynomial.C (φ w), fun _ => by simp⟩

private lemma isPolyVec_add {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    {g₁ g₂ : k → W} (h₁ : IsPolyVec g₁) (h₂ : IsPolyVec g₂) :
    IsPolyVec (fun t => g₁ t + g₂ t) := fun φ => by
  rcases h₁ φ with ⟨P₁, hP₁⟩
  rcases h₂ φ with ⟨P₂, hP₂⟩
  exact ⟨P₁ + P₂, fun t => by simp [hP₁ t, hP₂ t]⟩

private lemma isPolyVec_smul_id {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    {g : k → W} (h : IsPolyVec g) :
    IsPolyVec (fun t : k => t • g t) := fun φ => by
  rcases h φ with ⟨P, hP⟩
  exact ⟨Polynomial.X * P, fun t => by simp [hP t]⟩

private lemma isPolyVec_map {k W₁ W₂ : Type*} [Field k]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    (L : W₁ →ₗ[k] W₂) {g : k → W₁} (h : IsPolyVec g) :
    IsPolyVec (fun t => L (g t)) := fun φ =>
  h (φ.comp L)

private lemma isPolyVec_affine_pow {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (X Y : Module.End k W) :
    ∀ (m : ℕ) {g : k → W}, IsPolyVec g →
      IsPolyVec (fun t : k => ((X + t • Y) ^ m) (g t))
  | 0, _, hg => by simpa using hg
  | m + 1, _, hg => by
    have ih := isPolyVec_affine_pow X Y m hg
    have hstep := isPolyVec_add (isPolyVec_map X ih) (isPolyVec_smul_id (isPolyVec_map Y ih))
    convert hstep using 1
    ext t
    rw [pow_succ', Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]

private lemma exists_finset_linearIndependent_of_poly {k W ι : Type*} [Field k]
    [DecidableEq k] [AddCommGroup W] [Module k W] [Fintype ι] [DecidableEq ι]
    (g : k → ι → W) (hg0 : LinearIndependent k (g 0))
    (hpoly : ∀ j : ι, IsPolyVec (fun t => g t j)) :
    ∃ s : Finset k, ∀ t ∉ s, LinearIndependent k (g t) := by
  let E : (ι → k) →ₗ[k] W :=
    { toFun := fun c => ∑ j : ι, c j • g 0 j
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    ext i
    exact Fintype.linearIndependent_iff.mp hg0 c hc i
  rcases E.exists_leftInverse_of_injective hker with ⟨L, hL⟩
  let φ : ι → Module.Dual k W := fun i => (LinearMap.proj i).comp L
  have hE_basis : ∀ j : ι, E (fun j' => if j' = j then (1 : k) else 0) = g 0 j := by
    intro j
    change (∑ j' : ι, (if j' = j then (1 : k) else 0) • g 0 j') = g 0 j
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [if_neg hj', zero_smul]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hφ0 : ∀ i j : ι, φ i (g 0 j) = (1 : Matrix ι ι k) i j := by
    intro i j
    have h1 : L (g 0 j) = (fun j' => if j' = j then (1 : k) else 0) := by
      rw [← hE_basis j]
      exact LinearMap.congr_fun hL _
    change L (g 0 j) i = (1 : Matrix ι ι k) i j
    rw [h1, Matrix.one_apply]
  let P : ι → ι → Polynomial k := fun i j => Classical.choose (hpoly j (φ i))
  have hP : ∀ i j t, φ i (g t j) = (P i j).eval t :=
    fun i j => Classical.choose_spec (hpoly j (φ i))
  let M : Matrix ι ι (Polynomial k) := Matrix.of P
  let D : Polynomial k := M.det
  let Mt : k → Matrix ι ι k := fun t => Matrix.of (fun i j => φ i (g t j))
  have hDet : ∀ t : k, D.eval t = (Mt t).det := by
    intro t
    change (Polynomial.evalRingHom t) M.det = (Mt t).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [M, Mt, hP i j t]
  have hMt0 : Mt 0 = 1 := by
    ext i j
    exact hφ0 i j
  have hD0 : D.eval 0 = 1 := by
    rw [hDet 0, hMt0, Matrix.det_one]
  have hD : D ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hD0
    exact zero_ne_one hD0
  refine ⟨D.roots.toFinset, fun t ht => ?_⟩
  have hDt : D.eval t ≠ 0 := by
    intro hev
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD]
    exact hev
  rw [hDet t] at hDt
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hmul : (Mt t).mulVec c = 0 := by
    ext i'
    change (∑ j : ι, φ i' (g t j) * c j) = 0
    have hφc : φ i' (∑ j : ι, c j • g t j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hφc
    rw [← hφc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  exact congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hDt hmul) i

private def IsOpenMaxRank (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (r : V → ℕ) : Prop :=
  (∃ B : ℕ, ∀ x, r x ≤ B) ∧
  ∀ x y : V, ∃ s : Finset k, ∀ t ∉ s, r x ≤ r (x + t • y)

private lemma isOpenMaxRank_of_poly {k V D W : Type*} [Field k]
    [AddCommGroup V] [Module k V]
    [AddCommGroup D] [Module k D]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (F : V → (D →ₗ[k] W))
    (hpoly : ∀ x y : V, ∀ d : D, IsPolyVec (fun t : k => F (x + t • y) d)) :
    IsOpenMaxRank k (fun x => Module.finrank k (LinearMap.range (F x))) := by
  classical
  refine ⟨⟨Module.finrank k W, fun x => Submodule.finrank_le _⟩, fun x y => ?_⟩
  let m := Module.finrank k (LinearMap.range (F x))
  let b := Module.finBasis k (LinearMap.range (F x))
  let d : Fin m → D := fun j => Classical.choose (b j).2
  have hd : ∀ j : Fin m, F x (d j) = (b j : W) :=
    fun j => Classical.choose_spec (b j).2
  have hg0 : LinearIndependent k (fun j : Fin m => F (x + (0 : k) • y) (d j)) := by
    simp_rw [zero_smul, add_zero]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : (∑ j : Fin m, c j • b j) = 0 := by
      apply Subtype.ext
      simp_rw [Submodule.coe_sum, Submodule.coe_smul, ← hd, Submodule.coe_zero]
      exact hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hc'
  rcases exists_finset_linearIndependent_of_poly
      (fun t (j : Fin m) => F (x + t • y) (d j)) hg0
      (fun j => hpoly x y (d j)) with ⟨s, hs⟩
  refine ⟨s, fun t ht => ?_⟩
  have hli_W : LinearIndependent k (fun j : Fin m => F (x + t • y) (d j)) := hs t ht
  let v_t : Fin m → LinearMap.range (F (x + t • y)) :=
    fun j => ⟨F (x + t • y) (d j), ⟨d j, rfl⟩⟩
  have hli_R : LinearIndependent k v_t :=
    LinearIndependent.of_comp (LinearMap.range (F (x + t • y))).subtype hli_W
  have hcard := hli_R.fintype_card_le_finrank
  rwa [Fintype.card_fin] at hcard

private lemma exists_max_of_le {α : Type*} [Nonempty α] (r : α → ℕ) :
    ∀ (B : ℕ), (∀ x, r x ≤ B) → ∃ x : α, ∀ y : α, r y ≤ r x
  | 0, hB => ⟨Classical.arbitrary α, fun y => by have := hB y; omega⟩
  | B + 1, hB => by
    by_cases h : ∃ x : α, r x = B + 1
    · rcases h with ⟨x, hx⟩
      exact ⟨x, fun y => hx ▸ hB y⟩
    · refine exists_max_of_le r B fun y => ?_
      have hne : r y ≠ B + 1 := fun hy => h ⟨y, hy⟩
      have hle := hB y
      omega

private lemma choose_openMaxRank {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V]
    (r : ℕ → V → ℕ) :
    ∀ (m : ℕ), (∀ i < m, IsOpenMaxRank k (r i)) →
      ∃ x : V, ∀ i < m, ∀ y : V, r i y ≤ r i x
  | 0, _ => ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | m + 1, hopen => by
    classical
    have _ : Nonempty V := ⟨0⟩
    rcases choose_openMaxRank r m (fun i hi => hopen i (Nat.lt_succ_of_lt hi)) with ⟨x₀, hx₀⟩
    rcases hopen m (Nat.lt_succ_self m) with ⟨⟨B, hB⟩, hopen_m⟩
    rcases exists_max_of_le (r m) B hB with ⟨x₁, hx₁⟩
    let s_prev : Fin m → Finset k := fun i =>
      Classical.choose ((hopen i.1 (Nat.lt_succ_of_lt i.2)).2 x₀ (x₁ - x₀))
    have hs_prev : ∀ (i : Fin m) (t : k), t ∉ s_prev i →
        r i.1 x₀ ≤ r i.1 (x₀ + t • (x₁ - x₀)) :=
      fun i => Classical.choose_spec ((hopen i.1 (Nat.lt_succ_of_lt i.2)).2 x₀ (x₁ - x₀))
    rcases hopen_m x₁ (x₀ - x₁) with ⟨s_last, hs_last⟩
    let S : Finset k := (Finset.univ.biUnion s_prev) ∪ (s_last.image (fun u => 1 - u))
    rcases Infinite.exists_notMem_finset S with ⟨t₀, ht₀⟩
    refine ⟨x₀ + t₀ • (x₁ - x₀), fun i hi y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · have ht_prev : t₀ ∉ s_prev ⟨i, hilt⟩ := by
        intro hmem
        apply ht₀
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨⟨i, hilt⟩, Finset.mem_univ _, hmem⟩)
      exact (hx₀ i hilt y).trans (hs_prev ⟨i, hilt⟩ t₀ ht_prev)
    · have ht_last : 1 - t₀ ∉ s_last := by
        intro hmem
        apply ht₀
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1 - t₀, hmem, ?_⟩)
        ring
      have hvec : x₁ + (1 - t₀) • (x₀ - x₁) = x₀ + t₀ • (x₁ - x₀) := by
        rw [sub_smul, one_smul, smul_sub, smul_sub]
        abel
      rw [← hvec]
      exact (hx₁ y).trans (hs_last (1 - t₀) ht_last)

/-- Existence of a general member `X₀ ∈ N` simultaneously maximizing `rank(X^m)` for all `m`. -/
theorem exists_general_nilpotent {k T : Type*} [Field k] [Infinite k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (N : Submodule k (Module.End k T)) :
    ∃ X₀ ∈ N, ∀ (m : ℕ), ∀ Y ∈ N,
      Module.finrank k (LinearMap.range (Y ^ m)) ≤
        Module.finrank k (LinearMap.range (X₀ ^ m)) := by
  let n := Module.finrank k T
  let r : ℕ → ↥N → ℕ := fun m x => Module.finrank k (LinearMap.range (x.1 ^ m))
  have hopen : ∀ m < n + 1, IsOpenMaxRank k (r m) := by
    intro m _
    refine isOpenMaxRank_of_poly (fun x : ↥N => x.1 ^ m) ?_
    intro x y d
    exact isPolyVec_affine_pow x.1 y.1 m (isPolyVec_const d)
  rcases choose_openMaxRank r (n + 1) hopen with ⟨x₀, hx₀⟩
  refine ⟨x₀.1, x₀.2, fun m Y hY => ?_⟩
  by_cases hm : m ≤ n
  · exact hx₀ m (Nat.lt_succ_of_le hm) ⟨Y, hY⟩
  · have hge : n ≤ m := by omega
    rw [range_pow_stabilize Y hge, range_pow_stabilize x₀.1 hge]
    exact hx₀ n (Nat.lt_succ_self n) ⟨Y, hY⟩

/-! ## Commutative operator algebra and orbit differentiation along a subspace -/

private lemma adjoin_mul_comm {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    {N : Submodule k (Module.End k T)} (hcomm : ∀ X ∈ N, ∀ Y ∈ N, Commute X Y)
    {x y : Module.End k T}
    (hx : x ∈ Algebra.adjoin k (N : Set (Module.End k T)))
    (hy : y ∈ Algebra.adjoin k (N : Set (Module.End k T))) :
    x * y = y * x := by
  have hc : Commute x y :=
    Algebra.adjoin_induction₂
      (p := fun a b _ _ => Commute a b)
      (fun a b ha hb => hcomm a ha b hb)
      (fun r₁ _ => Algebra.commute_algebraMap_left r₁ _)
      (fun r a _ => Algebra.commute_algebraMap_left r a)
      (fun r a _ => Algebra.commute_algebraMap_right r a)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.add_left h₂)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.add_right h₂)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.mul_left h₂)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.mul_right h₂)
      hx hy
  exact hc.eq

private lemma exists_joint_general {k A T : Type*} [Field k] [Infinite k]
    [CommRing A] [Algebra k A]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (ρ : A →ₐ[k] Module.End k T) (N_A : Submodule k A) (K_max : ℕ) :
    ∃ (x : A) (v : T), x ∈ N_A ∧
      (∀ m ≤ Module.finrank k T, ∀ y ∈ N_A,
        Module.finrank k (LinearMap.range ((ρ y) ^ m)) ≤
          Module.finrank k (LinearMap.range ((ρ x) ^ m))) ∧
      (∀ k_idx < K_max, ∀ y ∈ N_A, ∀ w : T,
        Module.finrank k (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ y k_idx w)) ≤
          Module.finrank k
            (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ x k_idx v))) := by
  let n := Module.finrank k T
  let r : ℕ → (↥N_A × T) → ℕ := fun idx z =>
    if idx < n + 1 then
      Module.finrank k (LinearMap.range ((ρ z.1.1) ^ idx))
    else
      Module.finrank k
        (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ z.1.1 (idx - (n + 1)) z.2))
  have hopen : ∀ idx < (n + 1) + K_max, IsOpenMaxRank k (r idx) := by
    intro idx _
    by_cases hlt : idx < n + 1
    · have heq : r idx = fun z : ↥N_A × T =>
          Module.finrank k (LinearMap.range ((ρ z.1.1) ^ idx)) := by
        funext z; dsimp only [r]; exact if_pos hlt
      rw [heq]
      refine isOpenMaxRank_of_poly (fun z : ↥N_A × T => (ρ z.1.1) ^ idx) ?_
      intro z₁ z₂ d
      have hfun : (fun t : k => ((ρ (z₁ + t • z₂).1.1) ^ idx) d) =
          (fun t : k => ((ρ z₁.1.1 + t • ρ z₂.1.1) ^ idx) d) := by
        funext t
        have hcoe : (z₁ + t • z₂).1.1 = z₁.1.1 + t • z₂.1.1 := rfl
        rw [hcoe, map_add ρ, map_smul ρ]
      rw [hfun]
      exact isPolyVec_affine_pow (ρ z₁.1.1) (ρ z₂.1.1) idx (isPolyVec_const d)
    · have heq : r idx = fun z : ↥N_A × T =>
          Module.finrank k
            (LinearMap.range
              (CarlssonExcess.NilRankSelect.family ρ z.1.1 (idx - (n + 1)) z.2)) := by
        funext z; dsimp only [r]; exact if_neg hlt
      rw [heq]
      refine isOpenMaxRank_of_poly
        (fun z : ↥N_A × T =>
          CarlssonExcess.NilRankSelect.family ρ z.1.1 (idx - (n + 1)) z.2) ?_
      intro z₁ z₂ a
      have hfun : (fun t : k =>
            CarlssonExcess.NilRankSelect.family ρ (z₁ + t • z₂).1.1
              (idx - (n + 1)) (z₁ + t • z₂).2 a) =
          (fun t : k =>
            ((ρ z₁.1.1 + t • ρ z₂.1.1) ^ (idx - (n + 1)))
              ((ρ a) z₁.2 + t • (ρ a) z₂.2)) := by
        funext t
        change ρ (((z₁ + t • z₂).1.1 ^ (idx - (n + 1))) * a) (z₁ + t • z₂).2 = _
        have hcoe1 : (z₁ + t • z₂).1.1 = z₁.1.1 + t • z₂.1.1 := rfl
        have hcoe2 : (z₁ + t • z₂).2 = z₁.2 + t • z₂.2 := rfl
        rw [hcoe1, hcoe2, map_mul, map_pow, Module.End.mul_apply,
          map_add ρ, map_smul ρ, map_add (ρ a), map_smul (ρ a)]
      rw [hfun]
      exact isPolyVec_affine_pow (ρ z₁.1.1) (ρ z₂.1.1) (idx - (n + 1))
        (isPolyVec_add (isPolyVec_const ((ρ a) z₁.2))
          (isPolyVec_smul_id (isPolyVec_const ((ρ a) z₂.2))))
  rcases choose_openMaxRank r ((n + 1) + K_max) hopen with ⟨z₀, hz₀⟩
  refine ⟨z₀.1.1, z₀.2, z₀.1.2, ?_, ?_⟩
  · intro m hm y hy
    have hidx : m < (n + 1) + K_max := by omega
    have hlt : m < n + 1 := by omega
    have h := hz₀ m hidx (⟨y, hy⟩, z₀.2)
    dsimp only [r] at h
    rw [if_pos hlt, if_pos hlt] at h
    exact h
  · intro k_idx hk y hy w
    have hidx : (n + 1) + k_idx < (n + 1) + K_max := by omega
    have hlt : ¬ (n + 1) + k_idx < n + 1 := by omega
    have hsub : (n + 1) + k_idx - (n + 1) = k_idx := by omega
    have h := hz₀ ((n + 1) + k_idx) hidx (⟨y, hy⟩, w)
    dsimp only [r] at h
    rw [if_neg hlt, if_neg hlt, hsub] at h
    exact h

private lemma ideal_pow_succ_kill {A : Type*} [CommRing A]
    (S : Set A) (I : Ideal A) (hI : I = Ideal.span S)
    (c : A) (i : ℕ)
    (h : ∀ y ∈ S, ∀ w ∈ I ^ i, c * (y * w) = 0) :
    ∀ w' ∈ I ^ (i + 1), c * w' = 0 := by
  let J : Ideal A :=
    { carrier := {y : A | ∀ w ∈ I ^ i, c * (y * w) = 0}
      zero_mem' := fun w _ => by simp
      add_mem' := fun {u₁ u₂} hu₁ hu₂ w hw => by
        change c * ((u₁ + u₂) * w) = 0
        rw [add_mul, mul_add, hu₁ w hw, hu₂ w hw, add_zero]
      smul_mem' := fun a {u} hu w hw => by
        change c * ((a * u) * w) = 0
        rw [show (a * u) * w = u * (a * w) by ring]
        exact hu (a * w) (Ideal.mul_mem_left (I ^ i) a hw) }
  have hIJ : I ≤ J := by
    rw [hI, Ideal.span_le]
    intro s hs w hw
    exact h s hs w hw
  let K_ann : Ideal A :=
    { carrier := {z : A | c * z = 0}
      zero_mem' := mul_zero c
      add_mem' := fun {z₁ z₂} hz₁ hz₂ => by
        change c * (z₁ + z₂) = 0
        rw [mul_add, hz₁, hz₂, add_zero]
      smul_mem' := fun a {z} hz => by
        change c * (a * z) = 0
        rw [show c * (a * z) = a * (c * z) by ring, hz, mul_zero] }
  have hpow : I ^ (i + 1) ≤ K_ann := by
    rw [pow_succ', Submodule.mul_le]
    intro y hy w hw
    exact hIJ hy w hw
  intro w' hw'
  exact hpow hw'

private lemma descend_subspace {k A T : Type*} [Field k] [Infinite k]
    [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (ρ : A →ₐ[k] Module.End k T) (hρ : Function.Injective ρ)
    (N_A : Submodule k A) (I : Ideal A) (hI : I = Ideal.span (N_A : Set A))
    (v : T) (m : ℕ)
    (hc : ∀ n : ℕ, 0 < n → n ≤ m → (n : k) ≠ 0) :
    ∀ (i : ℕ), i ≤ m →
      ∀ x ∈ N_A,
        (∀ y ∈ N_A, ∀ w : T,
          Module.finrank k (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ y m w)) ≤
            Module.finrank k
              (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ x m v))) →
        ∀ (a : Fin (i + 2) → A),
          (∀ j, CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ m * a j) = 0) →
          ∀ w ∈ I ^ i, x ^ (m - i) * (∏ j, a j) * w = 0
  | 0, _, x, hx, hmax, a, ha, w, _ => by
    have h01 : x ^ m * a 0 * a 1 = 0 :=
      CarlssonExcess.NilChoice.lift_zero ρ hρ x m v
        (CarlssonExcess.NilRankSelect.family ρ x m)
        (fun _ _ => rfl)
        (fun w' => hmax x hx w')
        (a 0) (a 1) (ha 0) (ha 1)
    have hprod : (∏ j : Fin 2, a j) = a 0 * a 1 := Fin.prod_univ_two a
    rw [Nat.sub_zero, hprod, ← mul_assoc (x ^ m) (a 0) (a 1), h01, zero_mul]
  | i + 1, hi, x, hx, hmax, a, ha, w', hw' => by
    let f := CarlssonExcess.NilRankSelect.evaluate ρ v
    have ih := descend_subspace ρ hρ N_A I hI v m hc i (Nat.le_of_succ_le hi)
    refine ideal_pow_succ_kill (N_A : Set A) I hI
      (x ^ (m - (i + 1)) * (∏ j : Fin (i + 3), a j)) i ?_ w' hw'
    intro y hy w hw
    let u : A := a 0
    let a_tail : Fin (i + 2) → A := fun j => a j.succ
    let F : k → A →ₗ[k] T := fun t => CarlssonExcess.NilDerivative.act f (x + t • y) m
    have hF0 : F 0 = CarlssonExcess.NilRankSelect.family ρ x m v := by
      ext z
      change f (((x + (0 : k) • y) ^ m) * z) = f ((x ^ m) * z)
      rw [zero_smul, add_zero]
    have hFt : ∀ t : k, F t = CarlssonExcess.NilRankSelect.family ρ (x + t • y) m v :=
      fun _ => rfl
    have hF_poly : ∀ a' : A, ∀ l : Module.Dual k T,
        ∃ P : Polynomial k, ∀ t : k, l (F t a') = P.eval t :=
      fun a' l => CarlssonExcess.NilPolynomial.power_family f x y a' m l
    have hF_max : ∀ t : k,
        Module.finrank k (LinearMap.range (F t)) ≤
          Module.finrank k (LinearMap.range (F 0)) := by
      intro t
      rw [hFt t, hF0]
      exact hmax (x + t • y) (N_A.add_mem hx (N_A.smul_mem t hy)) v
    rcases CarlssonExcess.NilPolynomial.lift F hF_poly hF_max with ⟨s, hs, hrank, hsec⟩
    have ha_tail0 : ∀ j : Fin (i + 2), F 0 (a_tail j) = 0 := by
      intro j
      rw [hF0]
      exact ha j.succ
    let P : Fin (i + 2) → Polynomial A :=
      fun j => Classical.choose (hsec (a_tail j) (ha_tail0 j))
    have hP0 : ∀ j : Fin (i + 2), (P j).coeff 0 = a_tail j :=
      fun j => (Classical.choose_spec (hsec (a_tail j) (ha_tail0 j))).1
    have hPt : ∀ (j : Fin (i + 2)) (t : k), t ∉ s →
        F t ((P j).eval (algebraMap k A t)) = 0 :=
      fun j _ ht => (Classical.choose_spec (hsec (a_tail j) (ha_tail0 j))).2 _ ht
    have hh : ∀ t ∉ s,
        (x + t • y) ^ (m - i) *
          (∏ j : Fin (i + 2), (P j).eval (algebraMap k A t)) * w = 0 := by
      intro t ht
      have hxy_mem : x + t • y ∈ N_A := N_A.add_mem hx (N_A.smul_mem t hy)
      have hxy_max : ∀ y' ∈ N_A, ∀ w'' : T,
          Module.finrank k (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ y' m w'')) ≤
            Module.finrank k
              (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ (x + t • y) m v)) := by
        intro y' hy' w''
        have h1 := hmax y' hy' w''
        have h2 := hrank t ht
        rw [hFt t, hF0] at h2
        omega
      exact ih (x + t • y) hxy_mem hxy_max
        (fun j => (P j).eval (algebraMap k A t))
        (fun j => hPt j t ht) w hw
    have hder : ∀ j₀ : Fin (i + 2),
        x ^ (m - i) * u *
          (∏ j ∈ Finset.univ.erase j₀, (P j).coeff 0) * w = 0 := by
      intro j₀
      let b_tup : Fin (i + 2) → A := Function.update a_tail j₀ u
      have hb_ker : ∀ j : Fin (i + 2), f (x ^ m * b_tup j) = 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simpa [b_tup, u] using ha 0
        · simpa [b_tup, Function.update_of_ne hj, a_tail] using ha j.succ
      have hb_prod : (∏ j : Fin (i + 2), b_tup j) =
          u * (∏ j ∈ Finset.univ.erase j₀, (P j).coeff 0) := by
        rw [← Finset.mul_prod_erase Finset.univ b_tup (Finset.mem_univ j₀)]
        congr 1
        · simp [b_tup]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          rw [hP0 j]
          exact Function.update_of_ne hj_ne u a_tail
      have hkill := ih x hx hmax b_tup hb_ker w hw
      rwa [hb_prod, ← mul_assoc (x ^ (m - i)) u _] at hkill
    have hn_pos : 0 < m - i := by omega
    have hn_char : ((m - i : ℕ) : k) ≠ 0 := hc (m - i) hn_pos (by omega)
    have hfo := CarlssonExcess.NilCoeff.first_order x y w u (m - i) hn_pos hn_char P s hs hh hder
    have hprod_succ : (∏ j : Fin (i + 3), a j) = u * (∏ j : Fin (i + 2), (P j).coeff 0) := by
      rw [Fin.prod_univ_succ]
      congr 1
      exact Finset.prod_congr rfl fun j _ => (hP0 j).symm
    have hsub : m - (i + 1) = m - i - 1 := by omega
    rw [hsub, hprod_succ, ← mul_assoc (x ^ (m - i - 1)) u _]
    exact hfo

private lemma orbit_mono_eval {k A T : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup T] [Module k T]
    (ρ : A →ₐ[k] Module.End k T) (v : T) (x : A)
    {i j : ℕ} (hij : i ≤ j) {a : A}
    (ha : CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ i * a) = 0) :
    CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ j * a) = 0 := by
  change ρ (x ^ j * a) v = 0
  have h1 : ρ (x ^ i * a) v = 0 := ha
  have hx : x ^ j * a = x ^ (j - i) * (x ^ i * a) := by
    rw [← mul_assoc, ← pow_add, show j - i + i = j by omega]
  rw [hx, map_mul, Module.End.mul_apply, h1, map_zero]

/-! ## Product vanishing for the simultaneous flag -/

private lemma prod_span_zero_aux {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : Set A) :
    ∀ (m : ℕ) (c : A) (z : Fin m → A),
      (∀ r, z r ∈ Submodule.span k S) →
      (∀ u : Fin m → A, (∀ r, u r ∈ S) → c * (∏ r, u r) = 0) →
      c * (∏ r, z r) = 0
  | 0, _, _, _, hu => by
    have h0 := hu Fin.elim0 (fun r => r.elim0)
    simpa using h0
  | m + 1, c, z, hz, hu => by
    let P : Submodule k A :=
      { carrier := {x : A | (c * x) * (∏ r : Fin m, z r.succ) = 0}
        zero_mem' := by simp
        add_mem' := fun {x₁ x₂} hx₁ hx₂ => by
          change (c * (x₁ + x₂)) * (∏ r : Fin m, z r.succ) = 0
          rw [mul_add, add_mul, hx₁, hx₂, add_zero]
        smul_mem' := fun r {x} hx => by
          change (c * (r • x)) * (∏ r' : Fin m, z r'.succ) = 0
          rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero] }
    have hSP : Submodule.span k S ≤ P := by
      rw [Submodule.span_le]
      intro s₀ hs₀
      change (c * s₀) * (∏ r : Fin m, z r.succ) = 0
      refine prod_span_zero_aux S m (c * s₀) (fun r => z r.succ)
        (fun r => hz r.succ) fun u' hu' => ?_
      have hcons := hu (Fin.cons s₀ u') (fun r => Fin.cases hs₀ hu' r)
      rw [Fin.prod_univ_succ, Fin.cons_zero] at hcons
      simp only [Fin.cons_succ] at hcons
      rwa [← mul_assoc] at hcons
    have hz0 : (c * z 0) * (∏ r : Fin m, z r.succ) = 0 := hSP (hz 0)
    rw [Fin.prod_univ_succ, ← mul_assoc]
    exact hz0

private lemma prod_span_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (S : Set A) {m : ℕ} (z : Fin m → A)
    (hz : ∀ r, z r ∈ Submodule.span k S)
    (hu : ∀ u : Fin m → A, (∀ r, u r ∈ S) → (∏ r, u r) = 0) :
    (∏ r, z r) = 0 := by
  simpa using prod_span_zero_aux S m 1 z hz (fun u h => by simp [hu u h])

private lemma prod_fin_mem_ideal_pow {A : Type*} [CommRing A] (I : Ideal A) :
    ∀ {m : ℕ} (g : Fin m → A), (∀ t, g t ∈ I) → (∏ t, g t) ∈ I ^ m
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, pow_zero, Ideal.one_eq_top]
    trivial
  | m + 1, g, hg => by
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (hg 0)
      (prod_fin_mem_ideal_pow I (fun t => g t.succ) (fun t => hg t.succ))

private lemma simn_sorted_dichotomy {b : ℕ} (hb : 2 ≤ b)
    (j : Fin (2 * b) → ℕ) (hj : Monotone j) :
    (2 * b - 1) * j ⟨b, by omega⟩ ≤ ∑ r : Fin (2 * b), j r ∨
      (2 * b - 1) * j ⟨1, by omega⟩ + (b - 1) ≤ ∑ r : Fin (2 * b), j r := by
  by_cases h1 : (2 * b - 1) * j ⟨b, by omega⟩ ≤ ∑ r : Fin (2 * b), j r
  · exact Or.inl h1
  · right
    let idx1 : Fin (2 * b) := ⟨1, by omega⟩
    let idxB : Fin (2 * b) := ⟨b, by omega⟩
    have h1B : ¬ (2 * b - 1) * j idxB ≤ ∑ r : Fin (2 * b), j r := h1
    change (2 * b - 1) * j idx1 + (b - 1) ≤ ∑ r : Fin (2 * b), j r
    let j_nat : ℕ → ℕ := fun t => if h : t < 2 * b then j ⟨t, h⟩ else 0
    have hsum_eq : (∑ r : Fin (2 * b), j r) = ∑ t ∈ Finset.range (2 * b), j_nat t := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [j_nat, r.2]
    have hsplit1 : (∑ t ∈ Finset.range b, j_nat t) =
        (∑ t ∈ Finset.range 1, j_nat t) +
          (∑ t ∈ Finset.range (b - 1), j_nat (1 + t)) := by
      conv_lhs => rw [show b = 1 + (b - 1) by omega]
      exact Finset.sum_range_add j_nat 1 (b - 1)
    have hsplit : (∑ t ∈ Finset.range (2 * b), j_nat t) =
        (∑ t ∈ Finset.range 1, j_nat t) +
          (∑ t ∈ Finset.range (b - 1), j_nat (1 + t)) +
          (∑ t ∈ Finset.range b, j_nat (b + t)) := by
      conv_lhs => rw [show 2 * b = b + b by omega]
      rw [Finset.sum_range_add j_nat b b, hsplit1]
    have h_low1 : (b - 1) * j idx1 ≤ ∑ t ∈ Finset.range (b - 1), j_nat (1 + t) := by
      have hconst : (b - 1) * j idx1 = ∑ _t ∈ Finset.range (b - 1), j idx1 := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_lt : t < b - 1 := Finset.mem_range.mp ht
      have hlt2b : 1 + t < 2 * b := by omega
      simp only [j_nat, dif_pos hlt2b]
      exact hj (show (1 : ℕ) ≤ 1 + t by omega)
    have h_lowB : b * j idxB ≤ ∑ t ∈ Finset.range b, j_nat (b + t) := by
      have hconst : b * j idxB = ∑ _t ∈ Finset.range b, j idxB := by simp
      rw [hconst]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_lt : t < b := Finset.mem_range.mp ht
      have hlt2b : b + t < 2 * b := by omega
      simp only [j_nat, dif_pos hlt2b]
      exact hj (show b ≤ b + t by omega)
    have hsum_low : (b - 1) * j idx1 + b * j idxB ≤ ∑ r : Fin (2 * b), j r := by
      rw [hsum_eq, hsplit]
      omega
    have h2b_mul : (2 * b - 1) * j idxB = (b - 1) * j idxB + b * j idxB := by
      rw [← Nat.add_mul, show (b - 1) + b = 2 * b - 1 by omega]
    have hmul_lt : (b - 1) * j idx1 < (b - 1) * j idxB := by omega
    have hj_lt : j idx1 < j idxB := by
      by_contra hge
      have hle : j idxB ≤ j idx1 := by omega
      have := Nat.mul_le_mul_left (b - 1) hle
      omega
    have hmul_le : b * (j idx1 + 1) ≤ b * j idxB := Nat.mul_le_mul_left b hj_lt
    have hcomb : (2 * b - 1) * j idx1 + b = (b - 1) * j idx1 + b * (j idx1 + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← add_assoc, ← Nat.add_mul,
        show (b - 1) + b = 2 * b - 1 by omega]
    omega

private lemma simn_prod_zero {k A T : Type*} {p : ℕ}
    [Field k] [Infinite k] [CharP k p]
    [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (hdim : Module.finrank k T < p)
    (ρ : A →ₐ[k] Module.End k T) (hρ : Function.Injective ρ)
    (N_A : Submodule k A) (I : Ideal A) (hI : I = Ideal.span (N_A : Set A))
    (x : A) (hx : x ∈ N_A) (hx_nil : IsNilpotent (ρ x)) (v : T)
    (hmax : ∀ k_idx < p, ∀ y ∈ N_A, ∀ w : T,
      Module.finrank k (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ y k_idx w)) ≤
        Module.finrank k (LinearMap.range (CarlssonExcess.NilRankSelect.family ρ x k_idx v)))
    (b M : ℕ) (hb : 2 ≤ b) (hbp : b < p)
    (z : Fin (2 * b) → A)
    (hz : ∀ r, z r ∈ Submodule.span k {v_a : A | ∃ j < M, ∃ a ∈ I,
      CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ ((2 * b - 1) * j + (b - 1)) * a) = 0 ∧
        v_a = x ^ j * a}) :
    (∏ r, z r) = 0 := by
  let S : Set A := {v_a : A | ∃ j < M, ∃ a ∈ I,
    CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ ((2 * b - 1) * j + (b - 1)) * a) = 0 ∧
      v_a = x ^ j * a}
  refine prod_span_zero S z hz fun u hu => ?_
  let j₀ : Fin (2 * b) → ℕ := fun r => Classical.choose (hu r)
  have hj₀_spec : ∀ r, ∃ a ∈ I,
      CarlssonExcess.NilRankSelect.evaluate ρ v
        (x ^ ((2 * b - 1) * j₀ r + (b - 1)) * a) = 0 ∧
      u r = x ^ (j₀ r) * a :=
    fun r => (Classical.choose_spec (hu r)).2
  let a₀ : Fin (2 * b) → A := fun r => Classical.choose (hj₀_spec r)
  have ha₀_mem : ∀ r, a₀ r ∈ I := fun r => (Classical.choose_spec (hj₀_spec r)).1
  have ha₀_ker : ∀ r, CarlssonExcess.NilRankSelect.evaluate ρ v
      (x ^ ((2 * b - 1) * j₀ r + (b - 1)) * a₀ r) = 0 :=
    fun r => (Classical.choose_spec (hj₀_spec r)).2.1
  have hu_eq : ∀ r, u r = x ^ (j₀ r) * a₀ r :=
    fun r => (Classical.choose_spec (hj₀_spec r)).2.2
  let σ : Equiv.Perm (Fin (2 * b)) := Tuple.sort j₀
  let j : Fin (2 * b) → ℕ := j₀ ∘ σ
  let a : Fin (2 * b) → A := a₀ ∘ σ
  have hj_mono : Monotone j := Tuple.monotone_sort j₀
  have ha_mem : ∀ r, a r ∈ I := fun r => ha₀_mem (σ r)
  have ha_ker : ∀ r, CarlssonExcess.NilRankSelect.evaluate ρ v
      (x ^ ((2 * b - 1) * j r + (b - 1)) * a r) = 0 := fun r => ha₀_ker (σ r)
  have hprod_eq : (∏ r : Fin (2 * b), u r) =
      x ^ (∑ r : Fin (2 * b), j r) * (∏ r : Fin (2 * b), a r) := by
    rw [← Equiv.prod_comp σ u]
    have h1 : (∏ r : Fin (2 * b), u (σ r)) = ∏ r : Fin (2 * b), (x ^ (j r) * a r) :=
      Finset.prod_congr rfl fun r _ => hu_eq (σ r)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_eq]
  let n := Module.finrank k T
  have hxn : x ^ n = 0 := by
    apply hρ
    rw [map_pow, map_zero]
    exact pow_finrank_eq_zero hx_nil
  by_cases hsum_ge : n ≤ ∑ r : Fin (2 * b), j r
  · have hx_sum : x ^ (∑ r : Fin (2 * b), j r) = 0 := by
      rw [show (∑ r : Fin (2 * b), j r) = n + ((∑ r : Fin (2 * b), j r) - n) by omega,
        pow_add, hxn, zero_mul]
    rw [hx_sum, zero_mul]
  · rcases simn_sorted_dichotomy hb j hj_mono with hcase1 | hcase2
    · let idxB : Fin (2 * b) := ⟨b, by omega⟩
      let k_idx : ℕ := min (max (b - 1) n) ((2 * b - 1) * j idxB + (b - 1))
      have hk_lt_p : k_idx < p := by dsimp [k_idx]; omega
      have hk_ge : b - 1 ≤ k_idx := by dsimp [k_idx]; omega
      have hk_sub : k_idx - (b - 1) ≤ ∑ r : Fin (2 * b), j r := by
        have h1 : k_idx ≤ (2 * b - 1) * j idxB + (b - 1) := min_le_right _ _
        have h2 : (2 * b - 1) * j idxB ≤ ∑ r : Fin (2 * b), j r := hcase1
        omega
      have hc : ∀ m : ℕ, 0 < m → m ≤ k_idx → (m : k) ≠ 0 := by
        intro m hm0 hmk hzero
        have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hzero
        have := Nat.le_of_dvd hm0 hdvd
        omega
      let a_head : Fin ((b - 1) + 2) → A := fun s => a ⟨s.1, by omega⟩
      let a_rest : Fin (b - 1) → A := fun t => a ⟨((b - 1) + 2) + t.1, by omega⟩
      have ha_head_ker : ∀ s : Fin ((b - 1) + 2),
          CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ k_idx * a_head s) = 0 := by
        intro s
        have hs_le : (⟨s.1, by omega⟩ : Fin (2 * b)) ≤ idxB :=
          show s.1 ≤ b by omega
        have hjs : j ⟨s.1, by omega⟩ ≤ j idxB := hj_mono hs_le
        have hexp_le : (2 * b - 1) * j ⟨s.1, by omega⟩ + (b - 1) ≤
            (2 * b - 1) * j idxB + (b - 1) := by
          have := Nat.mul_le_mul_left (2 * b - 1) hjs
          omega
        by_cases hmin : k_idx < (2 * b - 1) * j ⟨s.1, by omega⟩ + (b - 1)
        · have hk_lt_rhs : k_idx < (2 * b - 1) * j idxB + (b - 1) :=
            lt_of_lt_of_le hmin hexp_le
          have hn_le : n ≤ k_idx := by
            dsimp [k_idx] at hk_lt_rhs ⊢
            omega
          have hxk : x ^ k_idx = 0 := by
            rw [show k_idx = n + (k_idx - n) by omega, pow_add, hxn, zero_mul]
          rw [hxk, zero_mul, map_zero]
        · exact orbit_mono_eval ρ v x (by omega) (ha_ker ⟨s.1, by omega⟩)
      have hw_mem : (∏ t : Fin (b - 1), a_rest t) ∈ I ^ (b - 1) :=
        prod_fin_mem_ideal_pow I a_rest (fun _ => ha_mem _)
      have hdesc := descend_subspace ρ hρ N_A I hI v k_idx hc (b - 1) hk_ge x hx
        (hmax k_idx hk_lt_p) a_head ha_head_ker
        (∏ t : Fin (b - 1), a_rest t) hw_mem
      have hprod_split : (∏ r : Fin (2 * b), a r) =
          (∏ s : Fin ((b - 1) + 2), a_head s) * (∏ t : Fin (b - 1), a_rest t) := by
        let a_nat : ℕ → A := fun t => if h : t < 2 * b then a ⟨t, h⟩ else 1
        have hL : (∏ r : Fin (2 * b), a r) = ∏ t ∈ Finset.range (2 * b), a_nat t := by
          rw [Finset.prod_range]
          refine Finset.prod_congr rfl fun r _ => ?_
          simp [a_nat, r.2]
        have hR1 : (∏ s : Fin ((b - 1) + 2), a_head s) =
            ∏ t ∈ Finset.range ((b - 1) + 2), a_nat t := by
          rw [Finset.prod_range]
          refine Finset.prod_congr rfl fun s _ => ?_
          have hlt : s.1 < 2 * b := by omega
          simp [a_nat, a_head, hlt]
        have hR2 : (∏ t : Fin (b - 1), a_rest t) =
            ∏ t ∈ Finset.range (b - 1), a_nat (((b - 1) + 2) + t) := by
          rw [Finset.prod_range]
          refine Finset.prod_congr rfl fun t _ => ?_
          have hlt : ((b - 1) + 2) + t.1 < 2 * b := by omega
          simp [a_nat, a_rest, hlt]
        rw [hL, hR1, hR2, ← Finset.prod_range_add a_nat ((b - 1) + 2) (b - 1),
          show ((b - 1) + 2) + (b - 1) = 2 * b by omega]
      rw [hprod_split, show (∑ r : Fin (2 * b), j r) =
        ((∑ r : Fin (2 * b), j r) - (k_idx - (b - 1))) + (k_idx - (b - 1)) by omega, pow_add]
      have hassoc : (x ^ ((∑ r : Fin (2 * b), j r) - (k_idx - (b - 1))) *
            x ^ (k_idx - (b - 1))) *
          ((∏ s : Fin ((b - 1) + 2), a_head s) * (∏ t : Fin (b - 1), a_rest t)) =
        x ^ ((∑ r : Fin (2 * b), j r) - (k_idx - (b - 1))) *
          (x ^ (k_idx - (b - 1)) * (∏ s : Fin ((b - 1) + 2), a_head s) *
            (∏ t : Fin (b - 1), a_rest t)) := by ring
      rw [hassoc, hdesc, mul_zero]
    · let idx0 : Fin (2 * b) := ⟨0, by omega⟩
      let idx1 : Fin (2 * b) := ⟨1, by omega⟩
      let k_idx : ℕ := (2 * b - 1) * j idx1 + (b - 1)
      have hcase2' : k_idx ≤ ∑ r : Fin (2 * b), j r := hcase2
      have hk_lt_p : k_idx < p := by
        have hlt_n : ∑ r : Fin (2 * b), j r < Module.finrank k T := not_le.mp hsum_ge
        exact lt_of_le_of_lt hcase2' (lt_trans hlt_n hdim)
      have hker0 : CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ k_idx * a idx0) = 0 := by
        have hj01 : j idx0 ≤ j idx1 := hj_mono (show (0 : ℕ) ≤ 1 by omega)
        have hexp : (2 * b - 1) * j idx0 + (b - 1) ≤ k_idx := by
          have := Nat.mul_le_mul_left (2 * b - 1) hj01
          dsimp [k_idx]
          omega
        exact orbit_mono_eval ρ v x hexp (ha_ker idx0)
      have hker1 : CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ k_idx * a idx1) = 0 :=
        ha_ker idx1
      have h01 : x ^ k_idx * a idx0 * a idx1 = 0 :=
        CarlssonExcess.NilChoice.lift_zero ρ hρ x k_idx v
          (CarlssonExcess.NilRankSelect.family ρ x k_idx)
          (fun _ _ => rfl)
          (fun w' => hmax k_idx hk_lt_p x hx w')
          (a idx0) (a idx1) hker0 hker1
      have hne01 : idx1 ≠ idx0 := by
        intro h
        have h10 : (1 : ℕ) = 0 := congr_arg Fin.val h
        exact Nat.one_ne_zero h10
      have hmem1 : idx1 ∈ (Finset.univ : Finset (Fin (2 * b))).erase idx0 :=
        Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ idx1⟩
      have hprod01 : (∏ r : Fin (2 * b), a r) =
          a idx0 * (a idx1 * (∏ r ∈ (Finset.univ.erase idx0).erase idx1, a r)) := by
        rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ idx0),
          ← Finset.mul_prod_erase (Finset.univ.erase idx0) a hmem1]
      rw [hprod01, show (∑ r : Fin (2 * b), j r) =
        ((∑ r : Fin (2 * b), j r) - k_idx) + k_idx from (Nat.sub_add_cancel hcase2').symm, pow_add]
      have hassoc : (x ^ ((∑ r : Fin (2 * b), j r) - k_idx) * x ^ k_idx) *
          (a idx0 * (a idx1 * (∏ r ∈ (Finset.univ.erase idx0).erase idx1, a r))) =
        (x ^ k_idx * a idx0 * a idx1) *
          (x ^ ((∑ r : Fin (2 * b), j r) - k_idx) *
            (∏ r ∈ (Finset.univ.erase idx0).erase idx1, a r)) := by ring
      rw [hassoc, h01, zero_mul]

/-! ## Jordan block identities, quotient rank telescoping, and Abel summation -/

private lemma jordanBlockCountGe_add_finrank_range {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (L : Module.End k W) {m : ℕ} (hm : 1 ≤ m) :
    jordanBlockCountGe L m + Module.finrank k (LinearMap.range (L ^ m)) =
      Module.finrank k (LinearMap.range (L ^ (m - 1))) := by
  have hm0 : m ≠ 0 := by omega
  rw [jordanBlockCountGe, if_neg hm0]
  let R := LinearMap.range (L ^ (m - 1))
  let g : R →ₗ[k] W := L.comp R.subtype
  have hpow : L ^ m = L * L ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hrg : LinearMap.range g = LinearMap.range (L ^ m) := by
    ext w
    simp only [g, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by rw [hpow, Module.End.mul_apply]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(L ^ (m - 1)) v, ⟨v, rfl⟩, by rw [hpow, Module.End.mul_apply]⟩
  let e : ↥(LinearMap.ker g) ≃ₗ[k] ↥(R ⊓ LinearMap.ker L) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrg, e.finrank_eq, add_comm] at hrn
  exact hrn

private lemma jordanBlockCountGe_congr {k T : Type*} [Field k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (X X₀ : Module.End k T)
    (hrank : ∀ m : ℕ, Module.finrank k (LinearMap.range (X ^ m)) =
      Module.finrank k (LinearMap.range (X₀ ^ m))) (m : ℕ) :
    jordanBlockCountGe X m = jordanBlockCountGe X₀ m := by
  by_cases hm : m = 0
  · subst hm; simp [jordanBlockCountGe]
  · have h1 := jordanBlockCountGe_add_finrank_range X (by omega : 1 ≤ m)
    have h2 := jordanBlockCountGe_add_finrank_range X₀ (by omega : 1 ≤ m)
    rw [hrank m, hrank (m - 1)] at h1
    omega

private lemma jordanBlockCountGe_anti {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (L : Module.End k W) {l : ℕ} (hl : 1 ≤ l) :
    jordanBlockCountGe L (l + 1) ≤ jordanBlockCountGe L l := by
  have hl0 : l ≠ 0 := by omega
  simp only [jordanBlockCountGe, if_neg hl0, if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel]
  apply Submodule.finrank_mono
  apply inf_le_inf_right
  rw [show l = (l - 1) + 1 by omega]
  exact range_pow_succ_le L (l - 1)

private lemma jordanBlockCountGe_eq_zero_of_gt {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {L : Module.End k W} (hnil : IsNilpotent L) {m : ℕ} (hm : Module.finrank k W < m) :
    jordanBlockCountGe L m = 0 := by
  have h1 := jordanBlockCountGe_add_finrank_range L (by omega : 1 ≤ m)
  have hpow : L ^ (m - 1) = 0 := by
    rw [show m - 1 = Module.finrank k W + (m - 1 - Module.finrank k W) by omega,
      pow_add, pow_finrank_eq_zero hnil, zero_mul]
  have hbot : LinearMap.range (L ^ (m - 1)) = ⊥ := by
    ext x
    simp [hpow]
  rw [hbot, finrank_bot] at h1
  omega

private lemma coe_restrict_pow {k T : Type*} [Field k] [AddCommGroup T] [Module k T]
    {X : Module.End k T} {W : Submodule k T} (hW : ∀ w ∈ W, X w ∈ W) :
    ∀ (j : ℕ) (u : W), (((X.restrict hW) ^ j) u : T) = (X ^ j) (u : T)
  | 0, _ => rfl
  | j + 1, u => by
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.coe_restrict_apply, coe_restrict_pow hW j u]

private lemma jordanBlockCountGe_restrict_le {k T : Type*} [Field k]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    {X : Module.End k T} {W : Submodule k T} (hW : ∀ w ∈ W, X w ∈ W) (m : ℕ) :
    jordanBlockCountGe (X.restrict hW) m ≤ jordanBlockCountGe X m := by
  by_cases hm : m = 0
  · subst hm; simp [jordanBlockCountGe]
  · simp only [jordanBlockCountGe, if_neg hm]
    let L := X.restrict hW
    let ι : ↥(LinearMap.range (L ^ (m - 1)) ⊓ LinearMap.ker L) →ₗ[k]
        ↥(LinearMap.range (X ^ (m - 1)) ⊓ LinearMap.ker X) :=
      { toFun := fun u => ⟨u.1.1,
          ⟨by
            rcases u.2.1 with ⟨v, hv⟩
            exact ⟨v.1, by rw [← coe_restrict_pow hW (m - 1) v, hv]⟩,
           by
            have hk : L u.1 = 0 := u.2.2
            change X u.1.1 = 0
            have hval := congr_arg Subtype.val hk
            simpa [L] using hval⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι : Function.Injective ι := by
      intro u₁ u₂ h
      have hval₀ := congr_arg Subtype.val h
      have hval : u₁.1.1 = u₂.1.1 := hval₀
      exact Subtype.ext (Subtype.ext hval)
    exact LinearMap.finrank_le_finrank_of_injective hι

private lemma finrank_quot_le_sum_jordanBlockCountGe {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (L : Module.End k W) (M q r : ℕ) (hLM : L ^ M = 0)
    (W_cut : Submodule k W)
    (hcut : ∀ j < M, ∀ w : W, (L ^ (q * j + r)) w = 0 → (L ^ j) w ∈ W_cut) :
    Module.finrank k (W ⧸ W_cut) ≤
      ∑ j ∈ Finset.range M, jordanBlockCountGe L (q * j + r + 1) := by
  let g : ℕ → (W →ₗ[k] (W ⧸ W_cut)) := fun j => W_cut.mkQ.comp (L ^ j)
  have hg_comp : ∀ j : ℕ, (g j).comp L = g (j + 1) := by
    intro j
    ext w
    simp [g, pow_succ, Module.End.mul_apply]
  have hL_comp : ∀ m : ℕ, (L ^ m).comp L = L ^ (m + 1) := by
    intro m
    ext w
    simp [pow_succ, Module.End.mul_apply]
  have hstep : ∀ j < M,
      Module.finrank k (LinearMap.range (g j)) ≤
        Module.finrank k (LinearMap.range (g (j + 1))) +
          jordanBlockCountGe L (q * j + r + 1) := by
    intro j hj
    have hker : LinearMap.ker (L ^ (q * j + r)) ≤ LinearMap.ker (g j) := by
      intro w hw
      rw [LinearMap.mem_ker] at hw
      change (L ^ j) w ∈ LinearMap.ker W_cut.mkQ
      rw [Submodule.ker_mkQ]
      exact hcut j hj w hw
    have hdrop := CarlssonExcess.NilDelta.rank_drop L (g j) (L ^ (q * j + r)) hker
    rw [hg_comp j, hL_comp (q * j + r)] at hdrop
    have hjb := jordanBlockCountGe_add_finrank_range L (by omega : 1 ≤ q * j + r + 1)
    rw [Nat.add_sub_cancel] at hjb
    omega
  have htele : ∀ s ≤ M,
      Module.finrank k (LinearMap.range (g 0)) ≤
        Module.finrank k (LinearMap.range (g s)) +
          ∑ j ∈ Finset.range s, jordanBlockCountGe L (q * j + r + 1) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hstep s (by omega)
      rw [Finset.sum_range_succ]
      omega
  have hM := htele M le_rfl
  have hg0 : LinearMap.range (g 0) = ⊤ := by
    have : g 0 = W_cut.mkQ := by ext w; simp [g]
    rw [this, Submodule.range_mkQ]
  have hgM : LinearMap.range (g M) = ⊥ := by
    have : g M = 0 := by ext w; simp [g, hLM]
    rw [this]
    ext y
    simp
  rw [hg0, finrank_top, hgM, finrank_bot, zero_add] at hM
  exact hM

private lemma subspace_codim_le_sum_jordanBlockCountGe {k A T : Type*} [Field k]
    [CommRing A] [Algebra k A]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (N : Submodule k (Module.End k T))
    (ρ : A →ₐ[k] Module.End k T) (hρ : Function.Injective ρ)
    (hN_le : ∀ Y ∈ N, ∃ a : A, ρ a = Y)
    (N_A : Submodule k A) (hNA : N_A = N.comap ρ.toLinearMap)
    (I : Ideal A) (hI : I = Ideal.span (N_A : Set A))
    (x : A) (hx : x ∈ N_A) (hx_nil : IsNilpotent (ρ x)) (v : T)
    (M q r : ℕ) (hM_pos : 0 < M) (hM_ge : Module.finrank k T ≤ M)
    (U : Submodule k A)
    (hU : U = Submodule.span k {v_a : A | ∃ j < M, ∃ a ∈ I,
      CarlssonExcess.NilRankSelect.evaluate ρ v (x ^ (q * j + r) * a) = 0 ∧
        v_a = x ^ j * a}) :
    Module.finrank k (N ⧸ (N ⊓ U.map ρ.toLinearMap).comap N.subtype) ≤
      ∑ j ∈ Finset.range M, jordanBlockCountGe (ρ x) (q * j + r + 1) := by
  let f := CarlssonExcess.NilRankSelect.evaluate ρ v
  let I_k : Submodule k A := I.restrictScalars k
  let W : Submodule k T := I_k.map f
  have hxI : x ∈ I := by
    rw [hI]
    exact Ideal.subset_span hx
  have hW_inv : ∀ w ∈ W, (ρ x) w ∈ W := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨x * a, Ideal.mul_mem_left I x ha, ?_⟩
    change ρ (x * a) v = (ρ x) (ρ a v)
    rw [map_mul, Module.End.mul_apply]
  let L : Module.End k W := (ρ x).restrict hW_inv
  have hf_pow : ∀ (m : ℕ) (a : A) (ha : a ∈ I),
      ((L ^ m) ⟨f a, ⟨a, ha, rfl⟩⟩ : T) = f (x ^ m * a) := by
    intro m a ha
    rw [coe_restrict_pow hW_inv m ⟨f a, ⟨a, ha, rfl⟩⟩]
    change ((ρ x) ^ m) (ρ a v) = ρ (x ^ m * a) v
    rw [map_mul, map_pow, Module.End.mul_apply]
  let f_I : I_k →ₗ[k] W :=
    { toFun := fun a => ⟨f a.1, ⟨a.1, a.2, rfl⟩⟩
      map_add' := fun a₁ a₂ => Subtype.ext (map_add f a₁.1 a₂.1)
      map_smul' := fun c a => Subtype.ext (map_smul f c a.1) }
  let U_I : Submodule k I_k := U.comap I_k.subtype
  let W_cut : Submodule k W := U_I.map f_I
  have hcut : ∀ j < M, ∀ w : W, (L ^ (q * j + r)) w = 0 → (L ^ j) w ∈ W_cut := by
    intro j hj w hw
    rcases w.2 with ⟨a, ha, haw⟩
    have hw_eq : w = ⟨f a, ⟨a, ha, rfl⟩⟩ := Subtype.ext haw.symm
    have hker : f (x ^ (q * j + r) * a) = 0 := by
      have h1 : ((L ^ (q * j + r)) w : T) = 0 := congr_arg Subtype.val hw
      rw [hw_eq, hf_pow (q * j + r) a ha] at h1
      exact h1
    have hmem_U : x ^ j * a ∈ U := by
      rw [hU]
      exact Submodule.subset_span ⟨j, hj, a, ha, hker, rfl⟩
    have hmem_I : x ^ j * a ∈ I := Ideal.mul_mem_left I (x ^ j) ha
    refine ⟨⟨x ^ j * a, hmem_I⟩, hmem_U, ?_⟩
    apply Subtype.ext
    change f (x ^ j * a) = ((L ^ j) w : T)
    rw [hw_eq, hf_pow j a ha]
  have hLM : L ^ M = 0 := by
    ext w
    change (((ρ x).restrict hW_inv ^ M) w : T) = 0
    rw [coe_restrict_pow hW_inv M w]
    have hxM : (ρ x) ^ M = 0 := by
      rw [show M = Module.finrank k T + (M - Module.finrank k T) by omega,
        pow_add, pow_finrank_eq_zero hx_nil, zero_mul]
    rw [hxM, LinearMap.zero_apply]
  have hW_bound : Module.finrank k (W ⧸ W_cut) ≤
      ∑ j ∈ Finset.range M, jordanBlockCountGe (ρ x) (q * j + r + 1) := by
    refine (finrank_quot_le_sum_jordanBlockCountGe L M q r hLM W_cut hcut).trans ?_
    exact Finset.sum_le_sum fun j _ => jordanBlockCountGe_restrict_le hW_inv (q * j + r + 1)
  have hNI_mem : ∀ y : N, Classical.choose (hN_le y.1 y.2) ∈ I_k := by
    intro y
    change Classical.choose (hN_le y.1 y.2) ∈ I
    rw [hI]
    apply Ideal.subset_span
    rw [hNA]
    change ρ (Classical.choose (hN_le y.1 y.2)) ∈ N
    rw [Classical.choose_spec (hN_le y.1 y.2)]
    exact y.2
  let ι_NI : N →ₗ[k] I_k :=
    { toFun := fun y => ⟨Classical.choose (hN_le y.1 y.2), hNI_mem y⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        apply hρ
        change ρ (Classical.choose (hN_le (y₁ + y₂).1 (y₁ + y₂).2)) =
          ρ (Classical.choose (hN_le y₁.1 y₁.2) + Classical.choose (hN_le y₂.1 y₂.2))
        rw [map_add, Classical.choose_spec (hN_le (y₁ + y₂).1 (y₁ + y₂).2),
          Classical.choose_spec (hN_le y₁.1 y₁.2), Classical.choose_spec (hN_le y₂.1 y₂.2)]
        rfl
      map_smul' := fun c y => by
        apply Subtype.ext
        apply hρ
        change ρ (Classical.choose (hN_le (c • y).1 (c • y).2)) =
          ρ (c • Classical.choose (hN_le y.1 y.2))
        rw [map_smul, Classical.choose_spec (hN_le (c • y).1 (c • y).2),
          Classical.choose_spec (hN_le y.1 y.2)]
        rfl }
  let Φ : N →ₗ[k] (W ⧸ W_cut) := W_cut.mkQ.comp (f_I.comp ι_NI)
  let H : Submodule k (Module.End k T) := N ⊓ U.map ρ.toLinearMap
  have hker_Φ : H.comap N.subtype = LinearMap.ker Φ := by
    ext y
    simp only [H, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.mem_map, LinearMap.mem_ker, Φ, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨_, a, haU, ha_eq⟩
      have ha_choose : a = (ι_NI y).1 := by
        apply hρ
        rw [ha_eq]
        exact (Classical.choose_spec (hN_le y.1 y.2)).symm
      change f_I (ι_NI y) ∈ LinearMap.ker W_cut.mkQ
      rw [Submodule.ker_mkQ]
      exact ⟨ι_NI y, by simpa [U_I, ha_choose] using haU, rfl⟩
    · intro hΦ
      have hmem_Wcut : f_I (ι_NI y) ∈ W_cut := by
        have : f_I (ι_NI y) ∈ LinearMap.ker W_cut.mkQ := hΦ
        rwa [Submodule.ker_mkQ] at this
      rcases hmem_Wcut with ⟨z', hz'U, hz'_eq⟩
      let k₀ : I_k := ι_NI y - z'
      have hk₀_ker : f k₀.1 = 0 := by
        have hval : (f_I (ι_NI y) : T) = (f_I z' : T) := congr_arg Subtype.val hz'_eq.symm
        change f ((ι_NI y).1 - z'.1) = 0
        rw [map_sub, sub_eq_zero]
        exact hval
      have hk₀_U : k₀.1 ∈ U := by
        rw [hU]
        refine Submodule.subset_span ⟨0, hM_pos, k₀.1, k₀.2, ?_, by simp⟩
        change ρ (x ^ (q * 0 + r) * k₀.1) v = 0
        have hk0 : ρ k₀.1 v = 0 := hk₀_ker
        rw [map_mul, Module.End.mul_apply, hk0, map_zero]
      have hy_U : (ι_NI y).1 ∈ U := by
        have hsum : (ι_NI y).1 = z'.1 + k₀.1 := by dsimp [k₀]; abel
        rw [hsum]
        exact U.add_mem hz'U hk₀_U
      exact ⟨y.2, (ι_NI y).1, hy_U, Classical.choose_spec (hN_le y.1 y.2)⟩
  let Ψ : (N ⧸ H.comap N.subtype) →ₗ[k] (W ⧸ W_cut) :=
    (H.comap N.subtype).liftQ Φ (le_of_eq hker_Φ)
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot' (H.comap N.subtype) Φ hker_Φ
  exact (LinearMap.finrank_le_finrank_of_injective hΨ_inj).trans hW_bound

private lemma abel_sum_nat_aux (c g : ℕ → ℕ) (hg0 : g 0 = 0)
    (hc : ∀ l, 1 ≤ l → c (l + 1) ≤ c l)
    (hg : ∀ m, 1 ≤ m → g (m - 1) ≤ g m) :
    ∀ N : ℕ,
      (∑ l ∈ Finset.Icc 1 N, (c l - c (l + 1)) * g l) + c (N + 1) * g N =
        ∑ m ∈ Finset.Icc 1 N, c m * (g m - g (m - 1))
  | 0 => by simp [hg0]
  | N + 1 => by
    have ih := abel_sum_nat_aux c g hg0 hc hg N
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Nat.add_sub_cancel]
    have hc_le : c (N + 2) ≤ c (N + 1) := hc (N + 1) (by omega)
    have hg_le : g N ≤ g (N + 1) := by
      have := hg (N + 1) (by omega)
      simpa using this
    have hL : (c (N + 1) - c (N + 2)) * g (N + 1) + c (N + 2) * g (N + 1) =
        c (N + 1) * g (N + 1) := by
      rw [← Nat.add_mul, show c (N + 1) - c (N + 2) + c (N + 2) = c (N + 1) by omega]
    have hR : c (N + 1) * g N + c (N + 1) * (g (N + 1) - g N) =
        c (N + 1) * g (N + 1) := by
      rw [← Nat.mul_add, show g N + (g (N + 1) - g N) = g (N + 1) by omega]
    rw [← ih, add_assoc, hL, add_assoc, hR]

private lemma abel_sum_nat (c g : ℕ → ℕ) (N : ℕ) (hg0 : g 0 = 0) (hcN : c (N + 1) = 0)
    (hc : ∀ l, 1 ≤ l → c (l + 1) ≤ c l)
    (hg : ∀ m, 1 ≤ m → g (m - 1) ≤ g m) :
    ∑ l ∈ Finset.Icc 1 N, (c l - c (l + 1)) * g l =
      ∑ m ∈ Finset.Icc 1 N, c m * (g m - g (m - 1)) := by
  have h := abel_sum_nat_aux c g hg0 hc hg N
  simpa [hcN] using h

private lemma sum_jump_le_abel (c g : ℕ → ℕ) (M N q r : ℕ)
    (hq : 1 ≤ q) (hg0 : g 0 = 0)
    (hc_zero : ∀ m, N < m → c m = 0)
    (hc_anti : ∀ l, 1 ≤ l → c (l + 1) ≤ c l)
    (hg_mono : ∀ m, 1 ≤ m → g (m - 1) ≤ g m)
    (hjump : ∀ j, 1 ≤ g (q * j + r + 1) - g (q * j + r)) :
    ∑ j ∈ Finset.range M, c (q * j + r + 1) ≤
      ∑ l ∈ Finset.Icc 1 N, (c l - c (l + 1)) * g l := by
  rw [abel_sum_nat c g N hg0 (hc_zero (N + 1) (by omega)) hc_anti hg_mono]
  let S_filt : Finset ℕ := (Finset.range M).filter (fun j => q * j + r + 1 ≤ N)
  have h1 : ∑ j ∈ Finset.range M, c (q * j + r + 1) =
      ∑ j ∈ S_filt, c (q * j + r + 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    simp only [S_filt, Finset.mem_filter, hj, true_and] at hnot
    exact hc_zero (q * j + r + 1) (by omega)
  have h2 : ∑ j ∈ S_filt, c (q * j + r + 1) ≤
      ∑ j ∈ S_filt, c (q * j + r + 1) *
        (g (q * j + r + 1) - g ((q * j + r + 1) - 1)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Nat.add_sub_cancel]
    simpa using Nat.mul_le_mul_left (c (q * j + r + 1)) (hjump j)
  let φ : ℕ → ℕ := fun j => q * j + r + 1
  have hφ_inj : ∀ j₁ ∈ S_filt, ∀ j₂ ∈ S_filt, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ _ j₂ _ h
    dsimp [φ] at h
    have hmul : q * j₁ = q * j₂ := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q * (j₁ + 1) ≤ q * j₂ := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have : q * (j₂ + 1) ≤ q * j₁ := Nat.mul_le_mul_left q hgt
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  have h3 : ∑ j ∈ S_filt, c (φ j) * (g (φ j) - g (φ j - 1)) =
      ∑ m ∈ S_filt.image φ, c m * (g m - g (m - 1)) :=
    (Finset.sum_image (f := fun m => c m * (g m - g (m - 1))) hφ_inj).symm
  have hsub : S_filt.image φ ⊆ Finset.Icc 1 N := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ q * j + r + 1 := by omega
    have hjN : q * j + r + 1 ≤ N := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨hj1, hjN⟩
  have h4 : ∑ m ∈ S_filt.image φ, c m * (g m - g (m - 1)) ≤
      ∑ m ∈ Finset.Icc 1 N, c m * (g m - g (m - 1)) :=
    Finset.sum_le_sum_of_subset hsub
  exact (h1.trans_le h2).trans (h3.trans_le h4)

/-! ## Main theorems -/

/-- **Lemma 9.4 (`radq:long`).**
Let `N` be a linear family of commuting nilpotent operators on a finite-dimensional space `T`
over an infinite field `k` of prime characteristic `p`, and let `2 ≤ b < p`.
If `X₀ ∈ N` is a general member (simultaneously maximizing `rank(X^m)` for all `m`),
with total size `a = jordanLongSize X₀ b` of Jordan blocks of length at least `b`,
then there is a subspace `H ≤ N` of codimension at most `a / b` (`b * codim H ≤ a`)
on which all products of `2b` members vanish. -/
theorem radq_long {k T : Type*} {p : ℕ} [Fact p.Prime]
    [Field k] [Infinite k] [CharP k p]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (N : Submodule k (Module.End k T))
    (hcomm : ∀ X ∈ N, ∀ Y ∈ N, Commute X Y)
    (hnil : ∀ X ∈ N, IsNilpotent X)
    (X₀ : Module.End k T) (hX₀ : X₀ ∈ N)
    (hgen : ∀ (m : ℕ), ∀ Y ∈ N,
      Module.finrank k (LinearMap.range (Y ^ m)) ≤
        Module.finrank k (LinearMap.range (X₀ ^ m)))
    (b : ℕ) (hb1 : 2 ≤ b) (hbp : b < p) :
    ∃ H : Submodule k (Module.End k T), H ≤ N ∧
      b * Module.finrank k (N ⧸ H.comap N.subtype) ≤ jordanLongSize X₀ b ∧
      ∀ f : Fin (2 * b) → Module.End k T, (∀ i, f i ∈ H) →
        (List.ofFn f).prod = 0 := by
  let S_alg : Subalgebra k (Module.End k T) :=
    Algebra.adjoin k (N : Set (Module.End k T))
  let _ : CommRing S_alg :=
    { (inferInstance : Ring S_alg) with
      mul_comm := fun a₁ a₂ => Subtype.ext (adjoin_mul_comm hcomm a₁.2 a₂.2) }
  let ρ : S_alg →ₐ[k] Module.End k T := S_alg.val
  have hρ : Function.Injective ρ := Subtype.val_injective
  have hN_le : ∀ Y ∈ N, ∃ a : S_alg, ρ a = Y :=
    fun Y hY => ⟨⟨Y, Algebra.subset_adjoin hY⟩, rfl⟩
  let N_A : Submodule k S_alg := N.comap ρ.toLinearMap
  let I : Ideal S_alg := Ideal.span (N_A : Set S_alg)
  let n := Module.finrank k T
  let M := n + 1
  let K_max := b * M + b + 1
  rcases exists_joint_general ρ N_A K_max with ⟨x, v, hx, hxmax_T, hxmax_fam⟩
  have hx_N : ρ x ∈ N := hx
  have hx_nil : IsNilpotent (ρ x) := hnil (ρ x) hx_N
  have hrank_eq : ∀ m : ℕ,
      Module.finrank k (LinearMap.range ((ρ x) ^ m)) =
        Module.finrank k (LinearMap.range (X₀ ^ m)) := by
    intro m
    refine le_antisymm (hgen m (ρ x) hx_N) ?_
    by_cases hm : m ≤ n
    · exact hxmax_T m hm ⟨X₀, Algebra.subset_adjoin hX₀⟩ hX₀
    · have hge : n ≤ m := by omega
      rw [range_pow_stabilize X₀ hge, range_pow_stabilize (ρ x) hge]
      exact hxmax_T n le_rfl ⟨X₀, Algebra.subset_adjoin hX₀⟩ hX₀
  have hjb_eq : ∀ m : ℕ, jordanBlockCountGe (ρ x) m = jordanBlockCountGe X₀ m :=
    jordanBlockCountGe_congr (ρ x) X₀ hrank_eq
  let f_ev := CarlssonExcess.NilRankSelect.evaluate ρ v
  let U : Submodule k S_alg := Submodule.span k {v_a : S_alg | ∃ j < M, ∃ a ∈ I,
    f_ev (x ^ (b * j + (b - 1)) * a) = 0 ∧ v_a = x ^ j * a}
  let H : Submodule k (Module.End k T) := N ⊓ U.map ρ.toLinearMap
  refine ⟨H, inf_le_left, ?_, ?_⟩
  · have hcodim := subspace_codim_le_sum_jordanBlockCountGe N ρ hρ hN_le N_A rfl I rfl
      x hx hx_nil v M b (b - 1) (by omega) (by omega) U rfl
    have hsum_x0 : ∑ j ∈ Finset.range M, jordanBlockCountGe (ρ x) (b * j + (b - 1) + 1) =
        ∑ j ∈ Finset.range M, jordanBlockCountGe X₀ (b * j + (b - 1) + 1) :=
      Finset.sum_congr rfl fun _ _ => hjb_eq _
    rw [hsum_x0] at hcodim
    have hjump : ∀ j : ℕ, 1 ≤ (b * j + (b - 1) + 1) / b - (b * j + (b - 1)) / b := by
      intro j
      have h1 : (b * j + (b - 1) + 1) / b = j + 1 := by
        rw [show b * j + (b - 1) + 1 = 0 + b * (j + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_div_left 0 (j + 1) (by omega : 0 < b), Nat.zero_div, zero_add]
      have h2 : (b * j + (b - 1)) / b = j := by
        rw [show b * j + (b - 1) = (b - 1) + b * j by omega,
          Nat.add_mul_div_left (b - 1) j (by omega : 0 < b),
          Nat.div_eq_of_lt (by omega : b - 1 < b), zero_add]
      omega
    have habel := sum_jump_le_abel (jordanBlockCountGe X₀) (fun m => m / b) M n b (b - 1)
      (by omega) (Nat.zero_div b)
      (fun m hm => jordanBlockCountGe_eq_zero_of_gt (hnil X₀ hX₀) hm)
      (fun l hl => jordanBlockCountGe_anti X₀ hl)
      (fun _ _ => Nat.div_le_div_right (by omega))
      hjump
    have hcodim2 : Module.finrank k (N ⧸ H.comap N.subtype) ≤
        ∑ l ∈ Finset.Icc 1 n, jordanBlockCountEq X₀ l * (l / b) :=
      hcodim.trans habel
    have hmul_le : b * Module.finrank k (N ⧸ H.comap N.subtype) ≤
        ∑ l ∈ Finset.Icc 1 n, (b * (l / b)) * jordanBlockCountEq X₀ l := by
      refine (Nat.mul_le_mul_left b hcodim2).trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hsub_icc : ∑ l ∈ Finset.Icc 1 n, (b * (l / b)) * jordanBlockCountEq X₀ l =
        ∑ l ∈ Finset.Icc b n, (b * (l / b)) * jordanBlockCountEq X₀ l := by
      symm
      refine Finset.sum_subset
        (fun l hl => Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hl).1; omega, (Finset.mem_Icc.mp hl).2⟩)
        fun l hl hnot => ?_
      have hl_lt : l < b := by
        simp only [Finset.mem_Icc] at hl hnot
        omega
      rw [Nat.div_eq_of_lt hl_lt, mul_zero, zero_mul]
    rw [hsub_icc] at hmul_le
    refine hmul_le.trans ?_
    dsimp [jordanLongSize]
    refine Finset.sum_le_sum fun l _ => ?_
    have hdiv_le : b * (l / b) ≤ l := by
      have := Nat.div_add_mod l b
      omega
    exact Nat.mul_le_mul_right _ hdiv_le
  · intro f hf
    have hlift : ∀ i : Fin (2 * b), ∃ a : S_alg, a ∈ I ∧ a ∈ U ∧ ρ a = f i := by
      intro i
      rcases hf i with ⟨hfi_N, a, haU, ha_eq⟩
      have ha_ρ : ρ a = f i := ha_eq
      have haI : a ∈ I := Ideal.subset_span (by
        change ρ a ∈ N
        rw [ha_ρ]
        exact hfi_N)
      exact ⟨a, haI, haU, ha_ρ⟩
    let z₀ : Fin (2 * b) → S_alg := fun i => Classical.choose (hlift i)
    have hz₀_I : ∀ i, z₀ i ∈ I := fun i => (Classical.choose_spec (hlift i)).1
    have hz₀_U : ∀ i, z₀ i ∈ U := fun i => (Classical.choose_spec (hlift i)).2.1
    have hz₀_eq : ∀ i, ρ (z₀ i) = f i := fun i => (Classical.choose_spec (hlift i)).2.2
    let b' := b - 1
    have hb'_len : 2 * b' + 2 = 2 * b := by dsimp [b']; omega
    let e_fin : Fin (2 * b' + 2) ≃ Fin (2 * b) := finCongr hb'_len
    let z : Fin (2 * b' + 2) → S_alg := fun i => z₀ (e_fin i)
    have hxI : x ∈ I := Ideal.subset_span hx
    have hdouble : ∀ j < M, ∀ a c : S_alg,
        f_ev (x ^ ((b' + 1) * j + b') * a) = 0 →
        f_ev (x ^ ((b' + 1) * j + b') * c) = 0 →
        x ^ ((b' + 1) * j + b') * a * c = 0 := by
      intro j hj a c ha hc
      let m_j := (b' + 1) * j + b'
      have hm_lt : m_j < K_max := by
        have hb'1 : b' + 1 = b := by dsimp [b']; omega
        have hb'_lt_b : b' < b := by dsimp [b']; omega
        dsimp [m_j, K_max]
        rw [hb'1]
        have hmul : b * (j + 1) ≤ b * M := Nat.mul_le_mul_left b hj
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      exact CarlssonExcess.NilChoice.lift_zero ρ hρ x m_j v
        (CarlssonExcess.NilRankSelect.family ρ x m_j)
        (fun _ _ => rfl)
        (fun w' => hxmax_fam m_j hm_lt x hx w')
        a c ha hc
    have hshort : ∀ a : Fin (b' + 2) → S_alg,
        (∀ i, f_ev (x ^ b' * a i) = 0) →
        ∀ w ∈ I ^ b', (∏ i, a i) * w = 0 := by
      intro a ha w hw
      have hc_b' : ∀ m : ℕ, 0 < m → m ≤ b' → (m : k) ≠ 0 := by
        intro m hm0 hmb hzero
        have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hzero
        have := Nat.le_of_dvd hm0 hdvd
        dsimp [b'] at hmb
        omega
      have hb'_lt : b' < K_max := by dsimp [K_max, b']; omega
      have hdesc := descend_subspace ρ hρ N_A I rfl v b' hc_b' b' le_rfl x hx
        (hxmax_fam b' hb'_lt) a ha w hw
      simpa using hdesc
    have hu_z : ∀ i : Fin (2 * b' + 2), z i ∈ Submodule.span k {v_a : S_alg | ∃ j < M,
        ∃ a : S_alg, f_ev (x ^ ((b' + 1) * j + b') * a) = 0 ∧ v_a = x ^ j * a} := by
      intro i
      have hU_le : U ≤ Submodule.span k {v_a : S_alg | ∃ j < M,
          ∃ a : S_alg, f_ev (x ^ ((b' + 1) * j + b') * a) = 0 ∧ v_a = x ^ j * a} := by
        apply Submodule.span_mono
        rintro _ ⟨j, hj, a, _, hker, rfl⟩
        have hb'1 : b' + 1 = b := by dsimp [b']; omega
        refine ⟨j, hj, a, ?_, rfl⟩
        rw [hb'1]
        exact hker
      exact hU_le (hz₀_U (e_fin i))
    have hprod_z : (∏ i : Fin (2 * b' + 2), z i) = 0 :=
      CarlssonExcess.NilProducts.products f_ev I x b' M hxI
        (fun _ _ hij _ ha => orbit_mono_eval ρ v x hij ha)
        hdouble hshort z (fun i => hz₀_I (e_fin i)) hu_z
    have hprod_z0 : (∏ i : Fin (2 * b), z₀ i) = 0 := by
      rw [← Equiv.prod_comp e_fin z₀]
      exact hprod_z
    have hf_eq : f = fun i => ρ (z₀ i) := funext fun i => (hz₀_eq i).symm
    have hlist : (List.ofFn f).prod = ρ ((List.ofFn z₀).prod) := by
      rw [map_list_prod, ← List.ofFn_comp', hf_eq]
    rw [hlist, Fin.prod_ofFn, hprod_z0, map_zero]

/-- **Lemma 10.1 (`simn:flag`).**
Let `N` be a linear family of commuting nilpotent operators on a space `T` of dimension
strictly below `p` over an infinite field `k` of prime characteristic `p`.
If `X₀ ∈ N` is a general member (maximizing `rank(X^m)` for all `m`),
then there exist subspaces `H b ≤ N` for `2 ≤ b < p`, increasing with `b`,
such that `H b` kills all products of `2b` operators and
`codim H b ≤ simnFlagBound X₀ b = ∑_j f_b(l_j)`. -/
theorem simn_flag {k T : Type*} {p : ℕ} [Fact p.Prime]
    [Field k] [Infinite k] [CharP k p]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (hdim : Module.finrank k T < p)
    (N : Submodule k (Module.End k T))
    (hcomm : ∀ X ∈ N, ∀ Y ∈ N, Commute X Y)
    (hnil : ∀ X ∈ N, IsNilpotent X)
    (X₀ : Module.End k T) (hX₀ : X₀ ∈ N)
    (hgen : ∀ (m : ℕ), ∀ Y ∈ N,
      Module.finrank k (LinearMap.range (Y ^ m)) ≤
        Module.finrank k (LinearMap.range (X₀ ^ m))) :
    ∃ H : ℕ → Submodule k (Module.End k T),
      (∀ b, 2 ≤ b → b < p → H b ≤ N) ∧
      (∀ b₁ b₂, 2 ≤ b₁ → b₁ ≤ b₂ → b₂ < p → H b₁ ≤ H b₂) ∧
      (∀ b, 2 ≤ b → b < p →
        Module.finrank k (N ⧸ (H b).comap N.subtype) ≤ simnFlagBound X₀ b) ∧
      (∀ b, 2 ≤ b → b < p →
        ∀ f : Fin (2 * b) → Module.End k T, (∀ i, f i ∈ H b) →
          (List.ofFn f).prod = 0) := by
  let S_alg : Subalgebra k (Module.End k T) :=
    Algebra.adjoin k (N : Set (Module.End k T))
  let _ : CommRing S_alg :=
    { (inferInstance : Ring S_alg) with
      mul_comm := fun a₁ a₂ => Subtype.ext (adjoin_mul_comm hcomm a₁.2 a₂.2) }
  let ρ : S_alg →ₐ[k] Module.End k T := S_alg.val
  have hρ : Function.Injective ρ := Subtype.val_injective
  have hN_le : ∀ Y ∈ N, ∃ a : S_alg, ρ a = Y :=
    fun Y hY => ⟨⟨Y, Algebra.subset_adjoin hY⟩, rfl⟩
  let N_A : Submodule k S_alg := N.comap ρ.toLinearMap
  let I : Ideal S_alg := Ideal.span (N_A : Set S_alg)
  let n := Module.finrank k T
  let M := n + 1
  rcases exists_joint_general ρ N_A p with ⟨x, v, hx, hxmax_T, hxmax_fam⟩
  have hx_N : ρ x ∈ N := hx
  have hx_nil : IsNilpotent (ρ x) := hnil (ρ x) hx_N
  have hrank_eq : ∀ m : ℕ,
      Module.finrank k (LinearMap.range ((ρ x) ^ m)) =
        Module.finrank k (LinearMap.range (X₀ ^ m)) := by
    intro m
    refine le_antisymm (hgen m (ρ x) hx_N) ?_
    by_cases hm : m ≤ n
    · exact hxmax_T m hm ⟨X₀, Algebra.subset_adjoin hX₀⟩ hX₀
    · have hge : n ≤ m := by omega
      rw [range_pow_stabilize X₀ hge, range_pow_stabilize (ρ x) hge]
      exact hxmax_T n le_rfl ⟨X₀, Algebra.subset_adjoin hX₀⟩ hX₀
  have hjb_eq : ∀ m : ℕ, jordanBlockCountGe (ρ x) m = jordanBlockCountGe X₀ m :=
    jordanBlockCountGe_congr (ρ x) X₀ hrank_eq
  let f_ev := CarlssonExcess.NilRankSelect.evaluate ρ v
  let U : ℕ → Submodule k S_alg := fun b =>
    Submodule.span k {v_a : S_alg | ∃ j < M, ∃ a ∈ I,
      f_ev (x ^ ((2 * b - 1) * j + (b - 1)) * a) = 0 ∧ v_a = x ^ j * a}
  let H : ℕ → Submodule k (Module.End k T) := fun b =>
    N ⊓ (U b).map ρ.toLinearMap
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro b _ _
    exact inf_le_left
  · intro b₁ b₂ _ hb₁₂ _
    refine inf_le_inf_left N (Submodule.map_mono ?_)
    apply Submodule.span_mono
    rintro _ ⟨j, hj, a, ha, hker, rfl⟩
    have hexp : (2 * b₁ - 1) * j + (b₁ - 1) ≤ (2 * b₂ - 1) * j + (b₂ - 1) := by
      have : (2 * b₁ - 1) * j ≤ (2 * b₂ - 1) * j :=
        Nat.mul_le_mul_right j (by omega)
      omega
    exact ⟨j, hj, a, ha, orbit_mono_eval ρ v x hexp hker, rfl⟩
  · intro b hb1 _
    have hcodim := subspace_codim_le_sum_jordanBlockCountGe N ρ hρ hN_le N_A rfl I rfl
      x hx hx_nil v M (2 * b - 1) (b - 1) (by omega) (by omega) (U b) rfl
    have hsum_x0 :
        ∑ j ∈ Finset.range M, jordanBlockCountGe (ρ x) ((2 * b - 1) * j + (b - 1) + 1) =
        ∑ j ∈ Finset.range M, jordanBlockCountGe X₀ ((2 * b - 1) * j + (b - 1) + 1) :=
      Finset.sum_congr rfl fun _ _ => hjb_eq _
    rw [hsum_x0] at hcodim
    have hg0 : simnWeight b 0 = 0 := by
      simp [simnWeight, show 0 < b by omega]
    have hg_mono : ∀ m, 1 ≤ m → simnWeight b (m - 1) ≤ simnWeight b m := by
      intro m _
      dsimp [simnWeight]
      by_cases h1 : m - 1 < b
      · rw [if_pos h1]
        exact Nat.zero_le _
      · have h2 : ¬ m < b := by omega
        rw [if_neg h1, if_neg h2]
        exact Nat.div_le_div_right (by omega)
    have hjump : ∀ j : ℕ,
        1 ≤ simnWeight b ((2 * b - 1) * j + (b - 1) + 1) -
          simnWeight b ((2 * b - 1) * j + (b - 1)) := by
      intro j
      have h1 : simnWeight b ((2 * b - 1) * j + (b - 1) + 1) = j + 1 := by
        rw [simnWeight, if_neg (by omega : ¬ ((2 * b - 1) * j + (b - 1) + 1 < b)),
          show ((2 * b - 1) * j + (b - 1) + 1) + b - 1 = 0 + (2 * b - 1) * (j + 1) by
            rw [Nat.mul_add, Nat.mul_one]; omega,
          Nat.add_mul_div_left 0 (j + 1) (by omega : 0 < 2 * b - 1),
          Nat.zero_div, zero_add]
      have h2 : simnWeight b ((2 * b - 1) * j + (b - 1)) = j := by
        by_cases hj0 : j = 0
        · subst hj0
          simp [simnWeight, show b - 1 < b by omega]
        · have hj_ge : 1 ≤ j := by omega
          have hge_b : b ≤ (2 * b - 1) * j + (b - 1) := by
            have := Nat.mul_le_mul_left (2 * b - 1) hj_ge
            omega
          rw [simnWeight, if_neg (by omega : ¬ ((2 * b - 1) * j + (b - 1) < b)),
            show ((2 * b - 1) * j + (b - 1)) + b - 1 = (2 * b - 2) + (2 * b - 1) * j by omega,
            Nat.add_mul_div_left (2 * b - 2) j (by omega : 0 < 2 * b - 1),
            Nat.div_eq_of_lt (by omega : 2 * b - 2 < 2 * b - 1), zero_add]
      omega
    have habel := sum_jump_le_abel (jordanBlockCountGe X₀) (simnWeight b)
      M n (2 * b - 1) (b - 1) (by omega) hg0
      (fun m hm => jordanBlockCountGe_eq_zero_of_gt (hnil X₀ hX₀) hm)
      (fun l hl => jordanBlockCountGe_anti X₀ hl)
      hg_mono hjump
    exact hcodim.trans habel
  · intro b hb1 hbp f hf
    have hlift : ∀ i : Fin (2 * b), ∃ a : S_alg, a ∈ U b ∧ ρ a = f i := by
      intro i
      rcases hf i with ⟨_, a, haU, ha_eq⟩
      exact ⟨a, haU, ha_eq⟩
    let z : Fin (2 * b) → S_alg := fun i => Classical.choose (hlift i)
    have hz_U : ∀ i, z i ∈ U b := fun i => (Classical.choose_spec (hlift i)).1
    have hz_eq : ∀ i, ρ (z i) = f i := fun i => (Classical.choose_spec (hlift i)).2
    have hprod_z : (∏ i : Fin (2 * b), z i) = 0 :=
      simn_prod_zero hdim ρ hρ N_A I rfl x hx hx_nil v hxmax_fam b M hb1 hbp z hz_U
    have hf_eq : f = fun i => ρ (z i) := funext fun i => (hz_eq i).symm
    have hlist : (List.ofFn f).prod = ρ ((List.ofFn z).prod) := by
      rw [map_list_prod, ← List.ofFn_comp', hf_eq]
    rw [hlist, Fin.prod_ofFn, hprod_z, map_zero]

end CarlssonExcess
