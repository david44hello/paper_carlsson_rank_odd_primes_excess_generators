-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Helper lemmas for Lemma 5.4 (`subg:group`) and §6.1 stabilizer bound -/

private lemma radPow_antitone {p h : ℕ} (Y : Type*) [AddCommGroup Y]
    [Module (GroupAlg (ZMod p) p h) Y] {a b : ℕ} (hab : a ≤ b) :
    radPow (ZMod p) p h Y b ≤ radPow (ZMod p) p h Y a :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right hab)

private lemma fd_radPow {p h : ℕ} [Fact p.Prime] (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y] [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    [FiniteDimensional (ZMod p) Y] (u : ℕ) :
    FiniteDimensional (ZMod p) (radPow (ZMod p) p h Y u) :=
  FiniteDimensional.of_injective
    ((radPow (ZMod p) p h Y u).restrictScalars (ZMod p)).subtype Subtype.val_injective

private lemma fd_shiftQuot {p h : ℕ} [Fact p.Prime] (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y] [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    [FiniteDimensional (ZMod p) Y] (u w : ℕ) :
    FiniteDimensional (ZMod p) (ShiftQuot p h Y u w) := by
  haveI := fd_radPow (p := p) (h := h) Y u
  exact Module.Finite.of_surjective
    (((radPow (ZMod p) p h Y (u + w)).comap (radPow (ZMod p) p h Y u).subtype
      |>.restrictScalars (ZMod p)).mkQ)
    (Submodule.mkQ_surjective _)

private def embedShift {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y] (u w : ℕ) :
    ShiftQuot p h Y (u + 2) w →ₗ[ZMod p] ShiftQuot p h Y (u + 1) w :=
  Submodule.mapQ
    ((radPow (ZMod p) p h Y (u + 2 + w)).comap (radPow (ZMod p) p h Y (u + 2)).subtype
      |>.restrictScalars (ZMod p))
    ((radPow (ZMod p) p h Y (u + 1 + w)).comap (radPow (ZMod p) p h Y (u + 1)).subtype
      |>.restrictScalars (ZMod p))
    ((Submodule.inclusion (radPow_antitone Y (by omega : u + 1 ≤ u + 2))).restrictScalars (ZMod p))
    (by
      intro y hy
      simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
        LinearMap.coe_restrictScalars, Submodule.coe_inclusion] at hy ⊢
      exact radPow_antitone Y (by omega : u + 1 + w ≤ u + 2 + w) hy)

private lemma augDiff_add {k : Type*} [CommRing k] {p h : ℕ} (g₁ g₂ : ElemAb p h) :
    augDiff k p h (g₁ + g₂) = augDiff k p h g₁ + augDiff k p h g₂ + augDiff k p h g₁ * augDiff k p h g₂ := by
  simp only [augDiff]
  have h1 : AddMonoidAlgebra.single (g₁ + g₂) (1 : k) =
      AddMonoidAlgebra.single g₁ (1 : k) * AddMonoidAlgebra.single g₂ (1 : k) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [h1]
  ring

private lemma augDiff_zero {k : Type*} [CommRing k] {p h : ℕ} :
    augDiff k p h (0 : ElemAb p h) = 0 := by
  simp [augDiff, AddMonoidAlgebra.one_def]

private lemma augDiff_sub {k : Type*} [CommRing k] {p h : ℕ} (g₁ g₂ : ElemAb p h) :
    augDiff k p h (g₁ - g₂) =
      (augDiff k p h g₁ - augDiff k p h g₂) +
      augDiff k p h (-g₂) * (augDiff k p h g₁ - augDiff k p h g₂) := by
  simp only [augDiff]
  have h1 : AddMonoidAlgebra.single (-g₂) (1 : k) * AddMonoidAlgebra.single g₁ (1 : k) =
      AddMonoidAlgebra.single (g₁ - g₂) (1 : k) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add_eq_sub]
  have h2 : AddMonoidAlgebra.single (-g₂) (1 : k) * AddMonoidAlgebra.single g₂ (1 : k) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, neg_add_cancel, AddMonoidAlgebra.one_def]
  calc AddMonoidAlgebra.single (g₁ - g₂) (1 : k) - 1
      = AddMonoidAlgebra.single (-g₂) (1 : k) *
          (AddMonoidAlgebra.single g₁ (1 : k) - AddMonoidAlgebra.single g₂ (1 : k)) := by
        rw [mul_sub, h1, h2]
    _ = ((AddMonoidAlgebra.single g₁ (1 : k) - 1) - (AddMonoidAlgebra.single g₂ (1 : k) - 1)) +
        (AddMonoidAlgebra.single (-g₂) (1 : k) - 1) *
          ((AddMonoidAlgebra.single g₁ (1 : k) - 1) - (AddMonoidAlgebra.single g₂ (1 : k) - 1)) := by
        ring

private lemma shiftDiff_zero {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y] (u w : ℕ)
    (x : ShiftQuot p h Y u w) :
    shiftDiff Y u w 0 x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    change (Submodule.Quotient.mk
      (⟨augDiff (ZMod p) p h 0 • y.1, smul_radPow_le u 0 y.2⟩ : radPow (ZMod p) p h Y (u + 1)) :
      ShiftQuot p h Y (u + 1) w) = 0
    have h0 : (⟨augDiff (ZMod p) p h 0 • y.1, smul_radPow_le u 0 y.2⟩ :
        radPow (ZMod p) p h Y (u + 1)) = 0 := by
      apply Subtype.ext
      change augDiff (ZMod p) p h 0 • y.1 = 0
      rw [augDiff_zero, zero_smul]
    rw [h0]
    rfl

private lemma shiftDiff_comm {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y] (u w : ℕ)
    (g₁ g₂ : ElemAb p h) (x : ShiftQuot p h Y u w) :
    shiftDiff Y (u + 1) w g₁ (shiftDiff Y u w g₂ x) =
    shiftDiff Y (u + 1) w g₂ (shiftDiff Y u w g₁ x) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    apply congr_arg (Submodule.Quotient.mk (p := (radPow (ZMod p) p h Y (u + 1 + 1 + w)).comap
      (radPow (ZMod p) p h Y (u + 1 + 1)).subtype))
    apply Subtype.ext
    change augDiff (ZMod p) p h g₁ • (augDiff (ZMod p) p h g₂ • y.1) =
      augDiff (ZMod p) p h g₂ • (augDiff (ZMod p) p h g₁ • y.1)
    rw [smul_smul, smul_smul, mul_comm]

private lemma shiftDiff_add {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y] (u w : ℕ)
    (g₁ g₂ : ElemAb p h) (x : ShiftQuot p h Y u w) :
    shiftDiff Y u w (g₁ + g₂) x =
      shiftDiff Y u w g₁ x + shiftDiff Y u w g₂ x +
      embedShift Y u w (shiftDiff Y (u + 1) w g₁ (shiftDiff Y u w g₂ x)) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    let mk1 : radPow (ZMod p) p h Y (u + 1) → ShiftQuot p h Y (u + 1) w := Submodule.Quotient.mk
    have hadd : ∀ a b : radPow (ZMod p) p h Y (u + 1), mk1 a + mk1 b = mk1 (a + b) := fun _ _ => rfl
    change mk1 ⟨augDiff (ZMod p) p h (g₁ + g₂) • y.1, smul_radPow_le u (g₁ + g₂) y.2⟩ =
      mk1 ⟨augDiff (ZMod p) p h g₁ • y.1, smul_radPow_le u g₁ y.2⟩ +
      mk1 ⟨augDiff (ZMod p) p h g₂ • y.1, smul_radPow_le u g₂ y.2⟩ +
      mk1 ⟨augDiff (ZMod p) p h g₁ • (augDiff (ZMod p) p h g₂ • y.1),
        radPow_antitone Y (by omega : u + 1 ≤ u + 2)
          (smul_radPow_le (u + 1) g₁ (smul_radPow_le u g₂ y.2))⟩
    rw [hadd, hadd]
    apply congr_arg mk1
    apply Subtype.ext
    change augDiff (ZMod p) p h (g₁ + g₂) • y.1 =
      augDiff (ZMod p) p h g₁ • y.1 + augDiff (ZMod p) p h g₂ • y.1 +
      augDiff (ZMod p) p h g₁ • (augDiff (ZMod p) p h g₂ • y.1)
    rw [augDiff_add, add_smul, add_smul, mul_smul]

private lemma shiftDiff_sub {p h : ℕ} (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y] (u w : ℕ)
    (g₁ g₂ : ElemAb p h) (x : ShiftQuot p h Y u w) :
    shiftDiff Y u w (g₁ - g₂) x =
      (shiftDiff Y u w g₁ x - shiftDiff Y u w g₂ x) +
      embedShift Y u w (shiftDiff Y (u + 1) w (-g₂) (shiftDiff Y u w g₁ x - shiftDiff Y u w g₂ x)) := by
  induction x using Submodule.Quotient.induction_on with
  | H y =>
    let mk1 : radPow (ZMod p) p h Y (u + 1) → ShiftQuot p h Y (u + 1) w := Submodule.Quotient.mk
    have hsub : ∀ a b : radPow (ZMod p) p h Y (u + 1), mk1 a - mk1 b = mk1 (a - b) := fun _ _ => rfl
    have hadd : ∀ a b : radPow (ZMod p) p h Y (u + 1), mk1 a + mk1 b = mk1 (a + b) := fun _ _ => rfl
    let a1 : radPow (ZMod p) p h Y (u + 1) := ⟨augDiff (ZMod p) p h g₁ • y.1, smul_radPow_le u g₁ y.2⟩
    let a2 : radPow (ZMod p) p h Y (u + 1) := ⟨augDiff (ZMod p) p h g₂ • y.1, smul_radPow_le u g₂ y.2⟩
    change mk1 ⟨augDiff (ZMod p) p h (g₁ - g₂) • y.1, smul_radPow_le u (g₁ - g₂) y.2⟩ =
      (mk1 a1 - mk1 a2) + embedShift Y u w (shiftDiff Y (u + 1) w (-g₂) (mk1 a1 - mk1 a2))
    rw [hsub]
    change mk1 ⟨augDiff (ZMod p) p h (g₁ - g₂) • y.1, smul_radPow_le u (g₁ - g₂) y.2⟩ =
      mk1 (a1 - a2) +
      mk1 ⟨augDiff (ZMod p) p h (-g₂) • (a1 - a2).1,
        radPow_antitone Y (by omega : u + 1 ≤ u + 2) (smul_radPow_le (u + 1) (-g₂) (a1 - a2).2)⟩
    rw [hadd]
    apply congr_arg mk1
    apply Subtype.ext
    change augDiff (ZMod p) p h (g₁ - g₂) • y.1 =
      (augDiff (ZMod p) p h g₁ • y.1 - augDiff (ZMod p) p h g₂ • y.1) +
      augDiff (ZMod p) p h (-g₂) • (augDiff (ZMod p) p h g₁ • y.1 - augDiff (ZMod p) p h g₂ • y.1)
    rw [augDiff_sub, add_smul, sub_smul, mul_smul, sub_smul]

/-- **Lemma 5.4 (`subg:group`).**
For a prime `p`, `E = (ℤ/p)^h`, a finite-dimensional `ZMod p[E]`-module `Y`,
width `w ≥ 1`, index `u`, and any `ZMod p`-subspace `X ≤ Y[u] = J^u Y / J^(u+w) Y`,
let `Z ≤ Y[u+1]` be the span of all `(g - 1) x` for `g ∈ E` and `x ∈ X`.
Then there exists a subgroup `G ≤ E` (as a `ZMod p`-subspace of `ElemAb p h`) of codimension
at most `dim Z` such that `J_G^2 X = 0` in `Y[u+2]`. -/
theorem subg_group {p h : ℕ} [Fact p.Prime]
    {Y : Type*} [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    [FiniteDimensional (ZMod p) Y]
    (u w : ℕ) (_hw : 1 ≤ w)
    (X : Submodule (ZMod p) (ShiftQuot p h Y u w)) :
    let Z : Submodule (ZMod p) (ShiftQuot p h Y (u + 1) w) :=
      Submodule.span (ZMod p)
        {z | ∃ g : ElemAb p h, ∃ x ∈ X, z = shiftDiff Y u w g x}
    ∃ G : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ G) ≤ Module.finrank (ZMod p) Z ∧
      ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ x ∈ X,
        shiftDiff Y (u + 1) w g₁ (shiftDiff Y u w g₂ x) = 0 := by
  classical
  intro Z
  haveI : FiniteDimensional (ZMod p) (ShiftQuot p h Y (u + 1) w) := fd_shiftQuot Y (u + 1) w
  have hiter : ∀ k : ℕ,
      ∀ (G : Submodule (ZMod p) (ElemAb p h))
        (W : Submodule (ZMod p) (ShiftQuot p h Y (u + 1) w)),
      W ≤ Z →
      Module.finrank (ZMod p) Z - Module.finrank (ZMod p) W ≤ k →
      (∀ g ∈ G, ∀ z ∈ W, shiftDiff Y (u + 1) w g z = 0) →
      Module.finrank (ZMod p) (ElemAb p h ⧸ G) ≤ Module.finrank (ZMod p) W →
      ∃ G₀ : Submodule (ZMod p) (ElemAb p h),
        Module.finrank (ZMod p) (ElemAb p h ⧸ G₀) ≤ Module.finrank (ZMod p) Z ∧
        ∀ g₁ ∈ G₀, ∀ g₂ ∈ G₀, ∀ x ∈ X,
          shiftDiff Y (u + 1) w g₁ (shiftDiff Y u w g₂ x) = 0 := by
    intro k
    induction k with
    | zero =>
      intro G W hWZ hk hGW hcod
      have hdim_eq : Module.finrank (ZMod p) W = Module.finrank (ZMod p) Z := by
        have hle := Submodule.finrank_mono hWZ
        omega
      have hW_eq : W = Z := Submodule.eq_of_le_of_finrank_eq hWZ hdim_eq
      refine ⟨G, by omega, ?_⟩
      intro g₁ hg₁ g₂ _ x hx
      apply hGW g₁ hg₁
      rw [hW_eq]
      exact Submodule.subset_span ⟨g₂, x, hx, rfl⟩
    | succ k ih =>
      intro G W hWZ hk hGW hcod
      by_cases hdone : ∀ g ∈ G, ∀ x ∈ X, shiftDiff Y u w g x ∈ W
      · refine ⟨G, le_trans hcod (Submodule.finrank_mono hWZ), ?_⟩
        intro g₁ hg₁ g₂ hg₂ x hx
        exact hGW g₁ hg₁ _ (hdone g₂ hg₂ x hx)
      · push Not at hdone
        rcases hdone with ⟨g₀, hg₀, x, hx, hnotW⟩
        let W' : Submodule (ZMod p) (ShiftQuot p h Y (u + 1) w) :=
          W ⊔ Submodule.span (ZMod p) {z | ∃ g ∈ G, z = shiftDiff Y u w g x}
        have hWW' : W ≤ W' := le_sup_left
        have hW'Z : W' ≤ Z := by
          apply sup_le hWZ
          rw [Submodule.span_le]
          rintro _ ⟨g, _, rfl⟩
          exact Submodule.subset_span ⟨g, x, hx, rfl⟩
        have hW_lt : W < W' := lt_of_le_of_ne hWW' fun heq =>
          hnotW (by rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span ⟨g₀, hg₀, rfl⟩))
        have hdim_lt : Module.finrank (ZMod p) W < Module.finrank (ZMod p) W' :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hG'_add : ∀ {a b : ElemAb p h}, a ∈ G → shiftDiff Y u w a x ∈ W →
            b ∈ G → shiftDiff Y u w b x ∈ W → shiftDiff Y u w (a + b) x ∈ W := by
          intro a b ha hax hb hbx
          rw [shiftDiff_add, hGW a ha _ hbx, map_zero, add_zero]
          exact Submodule.add_mem W hax hbx
        have hG'_nsmul : ∀ (n : ℕ) {a : ElemAb p h}, a ∈ G → shiftDiff Y u w a x ∈ W →
            shiftDiff Y u w (n • a) x ∈ W := by
          intro n a ha hax
          induction n with
          | zero => simp [shiftDiff_zero]
          | succ n ihn =>
            rw [succ_nsmul]
            exact hG'_add (G.nsmul_mem ha n) ihn ha hax
        let G' : Submodule (ZMod p) (ElemAb p h) :=
          { carrier := {g | g ∈ G ∧ shiftDiff Y u w g x ∈ W}
            add_mem' := fun {a b} ha hb => ⟨G.add_mem ha.1 hb.1, hG'_add ha.1 ha.2 hb.1 hb.2⟩
            zero_mem' := ⟨G.zero_mem, by rw [shiftDiff_zero]; exact W.zero_mem⟩
            smul_mem' := fun c {a} ha => by
              refine ⟨G.smul_mem c ha.1, ?_⟩
              have hc : c • a = c.val • a := by ext i; simp
              rw [hc]
              exact hG'_nsmul c.val ha.1 ha.2 }
        have hG'G : G' ≤ G := fun g hg => hg.1
        have hG'W' : ∀ g' ∈ G', ∀ z ∈ W', shiftDiff Y (u + 1) w g' z = 0 := by
          intro g' hg' z hz
          rcases Submodule.mem_sup.mp hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
          rw [map_add, hGW g' hg'.1 z₁ hz₁, zero_add]
          refine Submodule.span_induction (p := fun z₂ _ => shiftDiff Y (u + 1) w g' z₂ = 0)
            ?_ ?_ ?_ ?_ hz₂
          · rintro _ ⟨g, hg, rfl⟩
            rw [shiftDiff_comm]
            exact hGW g hg _ hg'.2
          · exact map_zero _
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro c a _ ha; rw [map_smul, ha, smul_zero]
        let G'_sub := G'.comap G.subtype
        let W_sub := W.comap W'.subtype
        let φ : ↥G → ↥W' ⧸ W_sub := fun g =>
          Submodule.Quotient.mk ⟨shiftDiff Y u w g.1 x,
            Submodule.mem_sup_right (Submodule.subset_span ⟨g.1, g.2, rfl⟩)⟩
        have hφ_well : ∀ g₁ g₂ : ↥G, (g₁ - g₂) ∈ G'_sub → φ g₁ = φ g₂ := by
          intro g₁ g₂ hsub
          change φ g₁ = φ g₂
          rw [Submodule.Quotient.eq]
          change shiftDiff Y u w g₁.1 x - shiftDiff Y u w g₂.1 x ∈ W
          have hg12 : g₁.1 - g₂.1 ∈ G' := hsub
          have h1 : g₁.1 = g₂.1 + (g₁.1 - g₂.1) := by abel
          have h2 := shiftDiff_add Y u w g₂.1 (g₁.1 - g₂.1) x
          rw [← h1, hGW g₂.1 g₂.2 _ hg12.2, map_zero, add_zero] at h2
          rw [h2, add_sub_cancel_left]
          exact hg12.2
        have hφ_inj_aux : ∀ g₁ g₂ : ↥G, φ g₁ = φ g₂ → (g₁ - g₂) ∈ G'_sub := by
          intro g₁ g₂ heq
          rw [Submodule.Quotient.eq] at heq
          change shiftDiff Y u w g₁.1 x - shiftDiff Y u w g₂.1 x ∈ W at heq
          refine ⟨G.sub_mem g₁.2 g₂.2, ?_⟩
          change shiftDiff Y u w (g₁.1 - g₂.1) x ∈ W
          rw [shiftDiff_sub, hGW (-g₂.1) (G.neg_mem g₂.2) _ heq, map_zero, add_zero]
          exact heq
        let ψ : (↥G ⧸ G'_sub) → (↥W' ⧸ W_sub) :=
          Quotient.lift φ (fun a b hab => hφ_well a b (by
            have h1 : a - b ∈ G'_sub := (Submodule.quotientRel_def G'_sub).mp hab
            exact h1))
        have hψ_inj : Function.Injective ψ := by
          intro q₁ q₂ hq
          induction q₁ using Submodule.Quotient.induction_on with
          | H g₁ =>
            induction q₂ using Submodule.Quotient.induction_on with
            | H g₂ =>
              rw [Submodule.Quotient.eq]
              exact hφ_inj_aux g₁ g₂ hq
        have : Finite (↥G ⧸ G'_sub) := Module.finite_of_finite (ZMod p)
        have : Finite (↥W' ⧸ W_sub) := Module.finite_of_finite (ZMod p)
        have hcard_le : Nat.card (↥G ⧸ G'_sub) ≤ Nat.card (↥W' ⧸ W_sub) :=
          Nat.card_le_card_of_injective ψ hψ_inj
        have hpow_le : p ^ Module.finrank (ZMod p) (↥G ⧸ G'_sub) ≤
            p ^ Module.finrank (ZMod p) (↥W' ⧸ W_sub) := by
          have hc1 : Nat.card (↥G ⧸ G'_sub) = p ^ Module.finrank (ZMod p) (↥G ⧸ G'_sub) := by
            rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
          have hc2 : Nat.card (↥W' ⧸ W_sub) = p ^ Module.finrank (ZMod p) (↥W' ⧸ W_sub) := by
            rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
          rwa [hc1, hc2] at hcard_le
        have hdim_quot : Module.finrank (ZMod p) (↥G ⧸ G'_sub) ≤
            Module.finrank (ZMod p) (↥W' ⧸ W_sub) :=
          (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpow_le
        have hcod_G' : Module.finrank (ZMod p) (ElemAb p h ⧸ G') ≤ Module.finrank (ZMod p) W' := by
          have h1 := Submodule.finrank_quotient_add_finrank G
          have h2 := Submodule.finrank_quotient_add_finrank G'
          have h3 := Submodule.finrank_quotient_add_finrank G'_sub
          have h4 : Module.finrank (ZMod p) G'_sub = Module.finrank (ZMod p) G' :=
            LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hG'G)
          have h5 := Submodule.finrank_quotient_add_finrank W_sub
          have h6 : Module.finrank (ZMod p) W_sub = Module.finrank (ZMod p) W :=
            LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hWW')
          omega
        exact ih G' W' hW'Z (by omega) hG'W' hcod_G'
  apply hiter (Module.finrank (ZMod p) Z) ⊤ ⊥ bot_le (by omega)
  · intro g _ z hz
    rw [Submodule.mem_bot] at hz
    rw [hz, map_zero]
  · have : Subsingleton (ElemAb p h ⧸ (⊤ : Submodule (ZMod p) (ElemAb p h))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    simp [Module.finrank_zero_of_subsingleton]

private lemma finrank_shiftQuot_le {p h : ℕ} [Fact p.Prime]
    (Y : Type*) [AddCommGroup Y] [Module (ZMod p) Y]
    [Module (GroupAlg (ZMod p) p h) Y]
    [IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y]
    [FiniteDimensional (ZMod p) Y] (u w : ℕ) :
    Module.finrank (ZMod p) (ShiftQuot p h Y u w) ≤ Module.finrank (ZMod p) Y := by
  haveI := fd_radPow (p := p) (h := h) Y u
  let S := (radPow (ZMod p) p h Y (u + w)).comap (radPow (ZMod p) p h Y u).subtype
  have h1 : Module.finrank (ZMod p) (ShiftQuot p h Y u w) ≤
      Module.finrank (ZMod p) (radPow (ZMod p) p h Y u) :=
    LinearMap.finrank_le_finrank_of_surjective (f := S.mkQ.restrictScalars (ZMod p))
      (Submodule.mkQ_surjective S)
  have h2 : Module.finrank (ZMod p) (radPow (ZMod p) p h Y u) ≤ Module.finrank (ZMod p) Y :=
    Submodule.finrank_le ((radPow (ZMod p) p h Y u).restrictScalars (ZMod p))
  exact le_trans h1 h2

/-- Canonical ring homomorphism `ZMod p[E] →ₐ[ZMod p] K[E]` for any `ZMod p`-algebra `K`. -/
private def groupAlgMap {p h : ℕ} (K : Type*) [CommRing K] [Algebra (ZMod p) K] :
    GroupAlg (ZMod p) p h →ₐ[ZMod p] GroupAlg K p h :=
  AddMonoidAlgebra.lift (ZMod p) (GroupAlg K p h) (ElemAb p h)
    { toFun := fun g => AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun g₁ g₂ => by
        simp only [toAdd_mul]
        rw [AddMonoidAlgebra.single_mul_single, one_mul] }

/-- **Stabilizer bound over a finite extension (§6.1, direct consequence of Lemma 5.4).**
For a prime `p`, `E = (ℤ/p)^h`, a field `K` extending `ZMod p` of finite degree `d = [K : ZMod p]`,
and any finite-dimensional `K[E]`-module `Y`, there exists a subgroup `G ≤ E` of codimension
at most `d * dim_K Y` such that `J_G^2 Y = 0`. -/
theorem stabilizer_bound_ext {p h : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
    {Y : Type*} [AddCommGroup Y] [Module K Y]
    [Module (GroupAlg K p h) Y]
    [IsScalarTower K (GroupAlg K p h) Y]
    [FiniteDimensional K Y] :
    ∃ G : Submodule (ZMod p) (ElemAb p h),
      Module.finrank (ZMod p) (ElemAb p h ⧸ G) ≤
        Module.finrank (ZMod p) K * Module.finrank K Y ∧
      ((subgroupAugIdeal K p h G) ^ 2) • (⊤ : Submodule (GroupAlg K p h) Y) = ⊥ := by
  classical
  let φ : GroupAlg (ZMod p) p h →ₐ[ZMod p] GroupAlg K p h := groupAlgMap K
  letI : Module (ZMod p) Y := Module.compHom Y (algebraMap (ZMod p) K)
  letI : Module (GroupAlg (ZMod p) p h) Y := Module.compHom Y φ.toRingHom
  haveI : IsScalarTower (ZMod p) K Y :=
    { smul_assoc := fun c k y => by
        change (c • k) • y = (algebraMap (ZMod p) K c) • (k • y)
        rw [Algebra.smul_def, mul_smul] }
  haveI : IsScalarTower (ZMod p) (GroupAlg (ZMod p) p h) Y :=
    { smul_assoc := fun c a y => by
        change φ (c • a) • y = (algebraMap (ZMod p) K c) • (φ a • y)
        rw [map_smul, Algebra.smul_def, mul_smul]
        have h1 : algebraMap (ZMod p) (GroupAlg K p h) c =
            algebraMap K (GroupAlg K p h) (algebraMap (ZMod p) K c) :=
          IsScalarTower.algebraMap_apply (ZMod p) K (GroupAlg K p h) c
        rw [h1, algebraMap_smul] }
  haveI : FiniteDimensional (ZMod p) Y := FiniteDimensional.trans (ZMod p) K Y
  have hdimY : Module.finrank (ZMod p) Y = Module.finrank (ZMod p) K * Module.finrank K Y :=
    (Module.finrank_mul_finrank (ZMod p) K Y).symm
  let w : ℕ := h * (p - 1) + 1
  have hJ_nil : (augIdeal (ZMod p) p h) ^ w = ⊥ := by
    have hgen : augIdeal (ZMod p) p h ≤
        Ideal.span (Set.range fun i : Fin h => augDiff (ZMod p) p h (Pi.single i (1 : ZMod p))) := by
      let I_gen := Ideal.span (Set.range fun i : Fin h =>
        augDiff (ZMod p) p h (Pi.single i (1 : ZMod p)))
      have hdiff_in : ∀ g : ElemAb p h, augDiff (ZMod p) p h g ∈ I_gen := by
        intro g
        have hg_sum : g = ∑ i : Fin h, (g i).val • (Pi.single i (1 : ZMod p) : ElemAb p h) := by
          ext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [Pi.single_apply, ZMod.natCast_zmod_val]
          · intro i _ hij; simp [Pi.single_apply, hij.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hg_sum]
        have hsum_in : ∀ s : Finset (Fin h),
            augDiff (ZMod p) p h (∑ i ∈ s, (g i).val • (Pi.single i (1 : ZMod p) : ElemAb p h)) ∈ I_gen := by
          intro s
          induction s using Finset.induction with
          | empty => simp [augDiff_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, augDiff_add]
            have ha_in : ∀ n : ℕ,
                augDiff (ZMod p) p h (n • (Pi.single a (1 : ZMod p) : ElemAb p h)) ∈ I_gen := by
              intro n
              induction n with
              | zero => simp [augDiff_zero]
              | succ n ihn =>
                rw [succ_nsmul, augDiff_add]
                have h1 : augDiff (ZMod p) p h (Pi.single a (1 : ZMod p)) ∈ I_gen :=
                  Ideal.subset_span ⟨a, rfl⟩
                exact I_gen.add_mem (I_gen.add_mem ihn h1) (I_gen.mul_mem_left _ h1)
            exact I_gen.add_mem (I_gen.add_mem (ha_in (g a).val) ih) (I_gen.mul_mem_left _ ih)
        exact hsum_in Finset.univ
      intro x hx
      change augHom (ZMod p) p h x = 0 at hx
      have hx_sum : x = ∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : ZMod p) := by
        have h1 := Finsupp.sum_single x.coeff
        rw [Finsupp.sum] at h1
        apply AddMonoidAlgebra.coeffEquiv.injective
        change x.coeff = (∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)).coeff
        rw [AddMonoidAlgebra.coeff_sum]
        conv_lhs => rw [← h1]
        apply Finset.sum_congr rfl
        intro g _
        rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      have hcoeff_sum : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
        have h1 : augHom (ZMod p) p h x = ∑ g ∈ x.coeff.support, x.coeff g := by
          conv_lhs => rw [hx_sum]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro g _
          rw [map_smul, augHom, AddMonoidAlgebra.lift_single]
          simp
        rw [← h1, hx]
      have hdiff_eq : x = ∑ g ∈ x.coeff.support,
          (algebraMap (ZMod p) (GroupAlg (ZMod p) p h) (x.coeff g)) * augDiff (ZMod p) p h g := by
        have h0 : ∑ g ∈ x.coeff.support, x.coeff g • (1 : GroupAlg (ZMod p) p h) = 0 := by
          rw [← Finset.sum_smul, hcoeff_sum, zero_smul]
        calc x = x - 0 := (sub_zero x).symm
          _ = (∑ g ∈ x.coeff.support, x.coeff g • AddMonoidAlgebra.single g (1 : ZMod p)) -
              (∑ g ∈ x.coeff.support, x.coeff g • (1 : GroupAlg (ZMod p) p h)) := by rw [← hx_sum, h0]
          _ = ∑ g ∈ x.coeff.support, x.coeff g • (AddMonoidAlgebra.single g (1 : ZMod p) - 1) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro g _; rw [smul_sub]
          _ = ∑ g ∈ x.coeff.support,
              (algebraMap (ZMod p) (GroupAlg (ZMod p) p h) (x.coeff g)) * augDiff (ZMod p) p h g := by
            apply Finset.sum_congr rfl
            intro g _; rw [Algebra.smul_def]; rfl
      rw [hdiff_eq]
      exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_left _ _ (hdiff_in g)
    have hpow_i : ∀ i : Fin h, (augDiff (ZMod p) p h (Pi.single i (1 : ZMod p))) ^ p = 0 := by
      intro i
      have : CharP (GroupAlg (ZMod p) p h) p :=
        charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
      rw [augDiff, sub_pow_char]
      have h1 : (AddMonoidAlgebra.single (Pi.single i (1 : ZMod p) : ElemAb p h) (1 : ZMod p)) ^ p = 1 := by
        rw [AddMonoidAlgebra.single_pow, one_pow]
        have hp0 : p • (Pi.single i (1 : ZMod p) : ElemAb p h) = 0 := by
          ext j; simp
        rw [hp0, AddMonoidAlgebra.one_def]
      rw [h1, one_pow, sub_self]
    rw [eq_bot_iff]
    refine le_trans (Ideal.pow_right_mono hgen w) ?_
    have hspan_pow : ∀ n : ℕ,
        (Ideal.span (Set.range fun i : Fin h => augDiff (ZMod p) p h (Pi.single i (1 : ZMod p)))) ^ n =
        Ideal.span {z | ∃ f : Fin n → Fin h,
          z = ∏ j : Fin n, augDiff (ZMod p) p h (Pi.single (f j) (1 : ZMod p))} := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        apply le_antisymm
        · rw [top_le_iff]
          exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨Fin.elim0, by simp⟩) isUnit_one
        · exact le_top
      | succ n ihn =>
        rw [pow_succ', ihn]
        apply le_antisymm
        · rw [Ideal.mul_le]
          intro r hr s hs
          refine Submodule.span_induction (p := fun r _ => ∀ s ∈ Ideal.span _, r * s ∈ _) ?_ ?_ ?_ ?_ hr s hs
          · rintro _ ⟨i₀, rfl⟩ s hs
            refine Submodule.span_induction
              (p := fun s _ => augDiff (ZMod p) p h (Pi.single i₀ (1 : ZMod p)) * s ∈ _) ?_ ?_ ?_ ?_ hs
            · rintro _ ⟨f, rfl⟩
              apply Ideal.subset_span
              refine ⟨Fin.cons i₀ f, ?_⟩
              rw [Fin.prod_univ_succ]; rfl
            · rw [mul_zero]; exact Ideal.zero_mem _
            · intro x y _ _ hx hy; rw [mul_add]; exact Ideal.add_mem _ hx hy
            · intro c x _ hx; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
          · intro s _; rw [zero_mul]; exact Ideal.zero_mem _
          · intro x y _ _ hx hy s hs; rw [add_mul]; exact Ideal.add_mem _ (hx s hs) (hy s hs)
          · intro c x _ hx s hs; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ (hx s hs)
        · rw [Ideal.span_le]
          rintro _ ⟨f, rfl⟩
          rw [Fin.prod_univ_succ]
          exact Ideal.mul_mem_mul (Ideal.subset_span ⟨f 0, rfl⟩)
            (Ideal.subset_span ⟨fun j => f j.succ, rfl⟩)
    rw [hspan_pow w, Ideal.span_le]
    rintro _ ⟨f, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_bot]
    have hex : ∃ i : Fin h, p ≤ (Finset.univ.filter fun j : Fin w => f j = i).card := by
      by_contra hall
      push Not at hall
      have hsum : ∑ i : Fin h, (Finset.univ.filter fun j : Fin w => f j = i).card ≤ h * (p - 1) := by
        calc ∑ i : Fin h, (Finset.univ.filter fun j : Fin w => f j = i).card
            ≤ ∑ _i : Fin h, (p - 1) := Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hall i)
          _ = h * (p - 1) := by simp
      have hcard_eq : ∑ i : Fin h, (Finset.univ.filter fun j : Fin w => f j = i).card = w := by
        rw [← Finset.card_biUnion (by
          intro i _ j _ hij
          exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hij (h1.symm.trans h2))]
        have hun : Finset.univ.biUnion (fun i : Fin h => Finset.univ.filter fun j : Fin w => f j = i) =
            Finset.univ := by ext j; simp
        rw [hun, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hex with ⟨i, hi⟩
    let S := Finset.univ.filter fun j : Fin w => f j = i
    rw [← Finset.prod_mul_prod_compl S]
    have hS_prod : ∏ j ∈ S, augDiff (ZMod p) p h (Pi.single (f j) (1 : ZMod p)) =
        (augDiff (ZMod p) p h (Pi.single i (1 : ZMod p))) ^ S.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [hj.2]
    rw [hS_prod, ← Nat.add_sub_of_le hi, pow_add, hpow_i i, zero_mul, zero_mul]
  obtain ⟨G, hG_cod, hG_kill⟩ := subg_group (p := p) (h := h) (Y := Y) 0 w (by omega) ⊤
  refine ⟨G, ?_, ?_⟩
  · have : FiniteDimensional (ZMod p) (ShiftQuot p h Y 1 w) := fd_shiftQuot (p := p) (h := h) Y 1 w
    let Z_top : Submodule (ZMod p) (ShiftQuot p h Y 1 w) :=
      Submodule.span (ZMod p) {z : ShiftQuot p h Y 1 w |
        ∃ g : ElemAb p h, ∃ x ∈ (⊤ : Submodule (ZMod p) (ShiftQuot p h Y 0 w)),
          z = shiftDiff Y 0 w g x}
    have h1 : Module.finrank (ZMod p) Z_top ≤ Module.finrank (ZMod p) (ShiftQuot p h Y 1 w) :=
      Submodule.finrank_le Z_top
    have h2 : Module.finrank (ZMod p) (ShiftQuot p h Y 1 w) ≤ Module.finrank (ZMod p) Y :=
      finrank_shiftQuot_le (p := p) (h := h) Y 1 w
    have hG_cod' : Module.finrank (ZMod p) (ElemAb p h ⧸ G) ≤ Module.finrank (ZMod p) Z_top := hG_cod
    omega
  · have hrad0 : radPow (ZMod p) p h Y 0 = ⊤ := by simp [radPow]
    have hrad2w : radPow (ZMod p) p h Y (0 + 1 + 1 + w) = ⊥ := by
      rw [radPow, show 0 + 1 + 1 + w = w + 2 by omega, pow_add, hJ_nil, Ideal.bot_mul]
      simp
    have hφ_diff : ∀ g : ElemAb p h, φ (augDiff (ZMod p) p h g) = augDiff K p h g := by
      intro g
      simp only [φ, groupAlgMap, augDiff, map_sub, map_one, AddMonoidAlgebra.lift_single]
      simp
    have hpair_zero : ∀ g₁ ∈ G, ∀ g₂ ∈ G, ∀ y : Y,
        (augDiff K p h g₁ * augDiff K p h g₂) • y = 0 := by
      intro g₁ hg₁ g₂ hg₂ y
      let y0 : ↥(radPow (ZMod p) p h Y 0) := ⟨y, by rw [hrad0]; trivial⟩
      have hq := hG_kill g₁ hg₁ g₂ hg₂ (Submodule.Quotient.mk y0) trivial
      have hq' : (Submodule.Quotient.mk
          (⟨augDiff (ZMod p) p h g₁ • (augDiff (ZMod p) p h g₂ • y),
            smul_radPow_le (0 + 1) g₁ (smul_radPow_le 0 g₂ y0.2)⟩ :
            radPow (ZMod p) p h Y (0 + 1 + 1)) :
          ShiftQuot p h Y (0 + 1 + 1) w) = 0 := hq
      have hmem : augDiff (ZMod p) p h g₁ • (augDiff (ZMod p) p h g₂ • y) ∈
          radPow (ZMod p) p h Y (0 + 1 + 1 + w) :=
        (Submodule.Quotient.mk_eq_zero
          ((radPow (ZMod p) p h Y (0 + 1 + 1 + w)).comap
            (radPow (ZMod p) p h Y (0 + 1 + 1)).subtype)).mp hq'
      rw [hrad2w, Submodule.mem_bot] at hmem
      change φ (augDiff (ZMod p) p h g₁) • (φ (augDiff (ZMod p) p h g₂) • y) = 0 at hmem
      rwa [hφ_diff, hφ_diff, ← mul_smul] at hmem
    rw [eq_bot_iff, Submodule.smul_le]
    intro a ha y _
    rw [Submodule.mem_bot]
    rw [sq] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro r hr s hs
      rw [mul_smul]
      refine Submodule.span_induction (p := fun s _ => r • (s • y) = 0) ?_ ?_ ?_ ?_ hs
      · rintro _ ⟨g₂, hg₂, rfl⟩
        refine Submodule.span_induction (p := fun r _ => r • (augDiff K p h g₂ • y) = 0) ?_ ?_ ?_ ?_ hr
        · rintro _ ⟨g₁, hg₁, rfl⟩
          rw [← mul_smul]
          exact hpair_zero g₁ hg₁ g₂ hg₂ y
        · simp
        · intro a₁ a₂ _ _ h₁ h₂; rw [add_smul, h₁, h₂, add_zero]
        · intro c a₁ _ h₁; rw [smul_eq_mul, mul_smul, h₁, smul_zero]
      · simp
      · intro a₁ a₂ _ _ h₁ h₂; rw [add_smul, smul_add, h₁, h₂, add_zero]
      · intro c a₁ _ h₁; rw [smul_eq_mul, mul_smul, smul_comm r c, h₁, smul_zero]
    · intro a₁ a₂ h₁ h₂; rw [add_smul, h₁, h₂, add_zero]

end CarlssonExcess
