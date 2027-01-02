-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module

/-! ## Helper lemmas for Lemma 12.1 (`exlw:add`) and Theorem 12.2 (`exlw:law`) -/

private lemma fold_max_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max {ι : Type*} {s : Finset ι} {f : ι → ℝ} {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hmem)

private lemma fold_max_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, f i ≤ M) :
    s.fold max 0 f ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma exists_detected_basis_tuple {k L : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {l : ℕ} (F : PricedBasis k L)
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin l => L) k)
    (v : Fin l → L) (hv : Φ v ≠ 0) :
    ∃ t : Fin l → Fin (Module.finrank k L),
      Φ (fun j => F.basis (t j)) ≠ 0 ∧
      ∀ j : Fin l, F.basis.repr (v j) (t j) ≠ 0 := by
  classical
  -- Direct induction on rem = l - m
  have hstep : ∀ (rem : ℕ) (m : ℕ), m + rem = l →
      ∀ (w : Fin l → L), Φ w ≠ 0 →
      (∀ j : Fin l, j.val < m → ∃ i, w j = F.basis i ∧ F.basis.repr (v j) i ≠ 0) →
      (∀ j : Fin l, m ≤ j.val → w j = v j) →
      ∃ t : Fin l → Fin (Module.finrank k L),
        Φ (fun j => F.basis (t j)) ≠ 0 ∧
        ∀ j : Fin l, F.basis.repr (v j) (t j) ≠ 0 := by
    intro rem
    induction rem with
    | zero =>
      intro m hm w hw hlt _
      have hall : ∀ j : Fin l, ∃ i, w j = F.basis i ∧ F.basis.repr (v j) i ≠ 0 :=
        fun j => hlt j (by omega)
      choose t ht_eq ht_ne using hall
      refine ⟨t, ?_, ht_ne⟩
      have hfun : (fun j => F.basis (t j)) = w := funext fun j => (ht_eq j).symm
      rwa [hfun]
    | succ rem ih =>
      intro m hm w hw hlt hge
      let idx : Fin l := ⟨m, by omega⟩
      have hwm : w idx = ∑ i : Fin (Module.finrank k L), F.basis.repr (v idx) i • F.basis i := by
        rw [hge idx le_rfl, F.basis.sum_repr (v idx)]
      have hsum : Φ w = ∑ i : Fin (Module.finrank k L),
          F.basis.repr (v idx) i * Φ (Function.update w idx (F.basis i)) := by
        have hup : Function.update w idx (∑ i, F.basis.repr (v idx) i • F.basis i) = w := by
          rw [← hwm, Function.update_eq_self]
        conv_lhs => rw [← hup]
        rw [Φ.map_update_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Φ.map_update_smul]
        simp [smul_eq_mul]
      rw [hsum] at hw
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have hcoeff_ne : F.basis.repr (v idx) i₀ ≠ 0 := left_ne_zero_of_mul hi₀
      have hΦ_ne : Φ (Function.update w idx (F.basis i₀)) ≠ 0 := right_ne_zero_of_mul hi₀
      apply ih (m + 1) (by omega) (Function.update w idx (F.basis i₀)) hΦ_ne
      · intro j hj
        by_cases hjm : j = idx
        · subst hjm; exact ⟨i₀, by simp, hcoeff_ne⟩
        · have hjlt : j.val < m := by
            have : j.val ≠ m := fun h => hjm (Fin.ext h)
            omega
          obtain ⟨i, hi1, hi2⟩ := hlt j hjlt
          exact ⟨i, by simp [hjm, hi1], hi2⟩
      · intro j hj
        have hne : j ≠ idx := fun h => by subst h; simp [idx] at hj
        simp [hne, hge j (by omega)]
  exact hstep l 0 (by omega) v hv (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun _ _ => rfl)

private lemma extend_bound_to_vecs {k L : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {l : ℕ} (F : PricedBasis k L)
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin l => L) k) (c : ℝ)
    (hbasis : ∀ t : Fin l → Fin (Module.finrank k L),
      Φ (fun j => F.basis (t j)) ≠ 0 → c ≤ F.tupleCost t)
    (v : Fin l → L) (hv : Φ v ≠ 0) :
    c ≤ F.vecTupleCost v := by
  classical
  obtain ⟨t, ht_det, ht_supp⟩ := exists_detected_basis_tuple F Φ v hv
  have h1 : c ≤ F.tupleCost t := hbasis t ht_det
  have h2 : F.tupleCost t ≤ F.vecTupleCost v := by
    apply Finset.sum_le_sum
    intro j _
    unfold PricedBasis.vecPrice
    apply le_fold_max
    simp [ht_supp j]
  linarith

private def flagSub {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (r : ℝ) : Submodule k L :=
  Submodule.span k {v : L | ∃ i : Fin (Module.finrank k L), F.price i ≤ r ∧ v = F.basis i}

private lemma vecPrice_le_of_mem_flagSub {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) {r : ℝ} (hr : 0 ≤ r)
    {v : L} (hv : v ∈ flagSub F r) : F.vecPrice v ≤ r := by
  classical
  unfold PricedBasis.vecPrice
  apply fold_max_le hr
  intro i hi
  rw [Finset.mem_filter] at hi
  by_contra hlt; push Not at hlt
  have hzero : F.basis.repr v i = 0 := by
    refine Submodule.span_induction (p := fun w _ => F.basis.repr w i = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => by subst h; linarith
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact hi.2 hzero

private lemma finrank_flagSub {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (r : ℝ) :
    Module.finrank k (flagSub F r) =
      (Finset.univ.filter fun i : Fin (Module.finrank k L) => F.price i ≤ r).card := by
  classical
  let s : Finset (Fin (Module.finrank k L)) := Finset.univ.filter fun i => F.price i ≤ r
  have hspan : flagSub F r = Submodule.span k (Set.range fun i : s => F.basis i.1) := by
    unfold flagSub
    congr 1
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter,
      Finset.mem_univ, true_and, s]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  have hind : LinearIndependent k (fun i : s => F.basis i.1) :=
    F.basis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [hspan, finrank_span_eq_card hind, Fintype.card_coe]

/-- Combine two priced bases `F₁` and `F₂` via a common adapted basis of their flags. -/
private lemma combine_two_bases {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (hL : 0 < Module.finrank k L)
    (F₁ F₂ : PricedBasis k L) :
    ∃ F' : PricedBasis k L,
      F'.totalPrice = F₁.totalPrice + F₂.totalPrice ∧
      F'.maxPrice ≤ F₁.maxPrice + F₂.maxPrice ∧
      ∀ i : Fin (Module.finrank k L),
        F₁.vecPrice (F'.basis i) + F₂.vecPrice (F'.basis i) ≤ F'.price i := by
  classical
  let n := Module.finrank k L
  -- Sorted distinct price values of F₁ and F₂
  let S₁ : Finset ℝ := Finset.univ.image F₁.price
  let S₂ : Finset ℝ := Finset.univ.image F₂.price
  have hS₁_ne : S₁.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hS₂_ne : S₂.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  let p := S₁.card
  let q := S₂.card
  have hp : 0 < p := Finset.Nonempty.card_pos hS₁_ne
  have hq : 0 < q := Finset.Nonempty.card_pos hS₂_ne
  let a : Fin p → ℝ := fun s => S₁.orderEmbOfFin rfl s
  let b : Fin q → ℝ := fun t => S₂.orderEmbOfFin rfl t
  have ha_mono : StrictMono a := (S₁.orderEmbOfFin rfl).strictMono
  have hb_mono : StrictMono b := (S₂.orderEmbOfFin rfl).strictMono
  have ha_nn : ∀ s, 0 ≤ a s := by
    intro s
    have hmem : a s ∈ S₁ := S₁.orderEmbOfFin_mem rfl s
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rw [← hi]; exact F₁.price_nonneg i
  have hb_nn : ∀ t, 0 ≤ b t := by
    intro t
    have hmem : b t ∈ S₂ := S₂.orderEmbOfFin_mem rfl t
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rw [← hi]; exact F₂.price_nonneg i
  have ha_le_max : ∀ s, a s ≤ F₁.maxPrice := by
    intro s
    rcases Finset.mem_image.mp (S₁.orderEmbOfFin_mem rfl s) with ⟨i, _, hi⟩
    dsimp only [a]; rw [← hi]; exact le_fold_max (Finset.mem_univ i)
  have hb_le_max : ∀ t, b t ≤ F₂.maxPrice := by
    intro t
    rcases Finset.mem_image.mp (S₂.orderEmbOfFin_mem rfl t) with ⟨i, _, hi⟩
    dsimp only [b]; rw [← hi]; exact le_fold_max (Finset.mem_univ i)
  -- Flags U : ℕ → Submodule k L (with U 0 = ⊥, U (s+1) = flagSub F₁ (a s)) and W similarly
  let U : ℕ → Submodule k L := fun s =>
    if h : s = 0 then ⊥
    else if hs : s - 1 < p then flagSub F₁ (a ⟨s - 1, hs⟩)
    else ⊤
  let W : ℕ → Submodule k L := fun t =>
    if h : t = 0 then ⊥
    else if ht : t - 1 < q then flagSub F₂ (b ⟨t - 1, ht⟩)
    else ⊤
  have hU_mono : Monotone U := by
    intro s₁ s₂ hs
    dsimp only [U]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · omega
    · apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, le_trans hi (ha_mono.monotone (by show s₁ - 1 ≤ s₂ - 1; omega)), rfl⟩
    · exact le_top
    · omega
    · omega
    · exact le_rfl
  have hW_mono : Monotone W := by
    intro t₁ t₂ ht
    dsimp only [W]
    split_ifs with h1 h2 h3 h4 h5
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · omega
    · apply Submodule.span_mono
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨i, le_trans hi (hb_mono.monotone (by show t₁ - 1 ≤ t₂ - 1; omega)), rfl⟩
    · exact le_top
    · omega
    · omega
    · exact le_rfl
  have hU_top : U p = ⊤ := by
    have h1 : U p = flagSub F₁ (a ⟨p - 1, by omega⟩) := by
      simp [U, Nat.ne_of_gt hp, show p - 1 < p by omega]
    rw [h1, eq_top_iff]
    rw [← F₁.basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    have hmem : F₁.price i ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hrng : Set.range (S₁.orderEmbOfFin rfl) = (S₁ : Set ℝ) := Finset.range_orderEmbOfFin S₁ rfl
    obtain ⟨s, hs⟩ : ∃ s : Fin p, a s = F₁.price i := by
      have : F₁.price i ∈ Set.range (S₁.orderEmbOfFin rfl) := by rw [hrng]; exact hmem
      exact this
    rw [← hs]
    exact ha_mono.monotone (Fin.le_def.mpr (by have := s.isLt; dsimp only; omega))
  have hW_top : W q = ⊤ := by
    have h1 : W q = flagSub F₂ (b ⟨q - 1, by omega⟩) := by
      simp [W, Nat.ne_of_gt hq, show q - 1 < q by omega]
    rw [h1, eq_top_iff]
    rw [← F₂.basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    have hmem : F₂.price i ∈ S₂ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hrng : Set.range (S₂.orderEmbOfFin rfl) = (S₂ : Set ℝ) := Finset.range_orderEmbOfFin S₂ rfl
    obtain ⟨t, ht⟩ : ∃ t : Fin q, b t = F₂.price i := by
      have : F₂.price i ∈ Set.range (S₂.orderEmbOfFin rfl) := by rw [hrng]; exact hmem
      exact this
    rw [← ht]
    exact hb_mono.monotone (Fin.le_def.mpr (by have := t.isLt; dsimp only; omega))
  -- For each (s, t) : Fin p × Fin q, choose complement C (s, t) of (U s ⊓ W (t+1)) ⊔ (U (s+1) ⊓ W t) inside U (s+1) ⊓ W (t+1)
  have hex_comp : ∀ st : Fin p × Fin q,
      ∃ C : Submodule k L, C ≤ U (st.1.val + 1) ⊓ W (st.2.val + 1) ∧
        Disjoint ((U st.1.val ⊓ W (st.2.val + 1)) ⊔ (U (st.1.val + 1) ⊓ W st.2.val)) C ∧
        ((U st.1.val ⊓ W (st.2.val + 1)) ⊔ (U (st.1.val + 1) ⊓ W st.2.val)) ⊔ C =
          U (st.1.val + 1) ⊓ W (st.2.val + 1) := by
    intro ⟨s, t⟩
    let Big := U (s.val + 1) ⊓ W (t.val + 1)
    let Small := (U s.val ⊓ W (t.val + 1)) ⊔ (U (s.val + 1) ⊓ W t.val)
    have hle : Small ≤ Big := sup_le (inf_le_inf_right _ (hU_mono (Nat.le_succ _)))
      (inf_le_inf_left _ (hW_mono (Nat.le_succ _)))
    obtain ⟨Csub, hCsub⟩ := Submodule.exists_isCompl (Small.comap Big.subtype)
    refine ⟨Csub.map Big.subtype, Submodule.map_subtype_le Big Csub, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases hx2 with ⟨⟨y, hyB⟩, hyC, rfl⟩
      have hyS : ⟨y, hyB⟩ ∈ Small.comap Big.subtype := hx1
      have hbot := hCsub.disjoint.le_bot ⟨hyS, hyC⟩
      have h0 : (⟨y, hyB⟩ : Big) = 0 := (Submodule.mem_bot k).mp hbot
      exact congr_arg Subtype.val h0
    · apply le_antisymm (sup_le hle (Submodule.map_subtype_le Big Csub))
      intro x hxB
      have htop : (⟨x, hxB⟩ : Big) ∈ (Small.comap Big.subtype) ⊔ Csub := by
        rw [hCsub.codisjoint.eq_top]; trivial
      rcases Submodule.mem_sup.mp htop with ⟨⟨u, huB⟩, huS, ⟨v, hvB⟩, hvC, hsum⟩
      have hsum' : u + v = x := congr_arg Subtype.val hsum
      rw [← hsum']
      exact Submodule.add_mem_sup huS ⟨⟨v, hvB⟩, hvC, rfl⟩
  choose C hC_le hC_disj hC_sup using hex_comp
  -- Prove by double induction: ⨆_{s' < s, t' < t} C (s', t') = U s ⊓ W t
  have hrect : ∀ (s t : ℕ), s ≤ p → t ≤ q →
      (⨆ (st : Fin p × Fin q) (_ : st.1.val < s ∧ st.2.val < t), C st) = U s ⊓ W t := by
    intro s
    induction s with
    | zero =>
      intro t _ _
      simp [U]
    | succ s ihs =>
      intro t hs ht
      induction t with
      | zero => simp [W]
      | succ t iht =>
        have hsplit : (⨆ (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t + 1), C st) =
            (⨆ (st : Fin p × Fin q) (_ : st.1.val < s ∧ st.2.val < t + 1), C st) ⊔
            (⨆ (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t), C st) ⊔
            C (⟨s, by omega⟩, ⟨t, by omega⟩) := by
          apply le_antisymm
          · apply iSup_le; rintro ⟨s', t'⟩
            apply iSup_le; rintro ⟨hs', ht'⟩
            by_cases h1 : s'.val < s
            · exact le_trans (le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s ∧ st.2.val < t + 1) => C st)
                (s', t') ⟨h1, ht'⟩) (le_trans le_sup_left le_sup_left)
            · by_cases h2 : t'.val < t
              · exact le_trans (le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t) => C st)
                  (s', t') ⟨hs', h2⟩) (le_trans le_sup_right le_sup_left)
              · have hs_eq : s' = ⟨s, by omega⟩ := Fin.ext (by dsimp only at hs' h1 ⊢; omega)
                have ht_eq : t' = ⟨t, by omega⟩ := Fin.ext (by dsimp only at ht' h2 ⊢; omega)
                rw [hs_eq, ht_eq]
                exact le_sup_right
          · refine sup_le (sup_le ?_ ?_) ?_
            · apply iSup_le; rintro ⟨s', t'⟩; apply iSup_le; rintro ⟨hs', ht'⟩
              exact le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t + 1) => C st)
                (s', t') ⟨Nat.lt_succ_of_lt hs', ht'⟩
            · apply iSup_le; rintro ⟨s', t'⟩; apply iSup_le; rintro ⟨hs', ht'⟩
              exact le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t + 1) => C st)
                (s', t') ⟨hs', Nat.lt_succ_of_lt ht'⟩
            · exact le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s + 1 ∧ st.2.val < t + 1) => C st)
                (⟨s, by omega⟩, ⟨t, by omega⟩) ⟨Nat.lt_succ_self s, Nat.lt_succ_self t⟩
        rw [hsplit, ihs (t + 1) (by omega) ht, iht (by omega), hC_sup (⟨s, by omega⟩, ⟨t, by omega⟩)]
  -- Prove linear independence (iSupIndep C) using lexicographic order on Fin p × Fin q!
  have hindep : iSupIndep C := by
    -- Order Fin p × Fin q linearly via toLex : s * q + t
    let idxOf : Fin p × Fin q → ℕ := fun st => st.1.val * q + st.2.val
    have hidx_lt : ∀ st₁ st₂ : Fin p × Fin q, idxOf st₁ < idxOf st₂ ↔
        st₁.1.val < st₂.1.val ∨ (st₁.1.val = st₂.1.val ∧ st₁.2.val < st₂.2.val) := by
      rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩
      dsimp only [idxOf]
      constructor
      · intro hlt
        by_cases h1 : s₁.val < s₂.val
        · exact Or.inl h1
        · by_cases h2 : s₁.val = s₂.val
          · exact Or.inr ⟨h2, by rw [h2] at hlt; omega⟩
          · have : s₂.val + 1 ≤ s₁.val := by omega
            have : s₂.val * q + t₂.val < (s₂.val + 1) * q := by
              rw [Nat.add_mul, one_mul]; omega
            have : (s₂.val + 1) * q ≤ s₁.val * q := Nat.mul_le_mul_right q ‹_›
            omega
      · rintro (h1 | ⟨h1, h2⟩)
        · have : s₁.val + 1 ≤ s₂.val := h1
          have : s₁.val * q + t₁.val < (s₁.val + 1) * q := by
            rw [Nat.add_mul, one_mul]; omega
          have : (s₁.val + 1) * q ≤ s₂.val * q := Nat.mul_le_mul_right q ‹_›
          omega
        · rw [h1]; omega
    -- Show for each (s, t), C (s, t) is disjoint from ⨆_{idxOf st' < idxOf (s, t)} C st'
    have hdisj_prev : ∀ st : Fin p × Fin q,
        Disjoint (⨆ (st' : Fin p × Fin q) (_ : idxOf st' < idxOf st), C st') (C st) := by
      rintro ⟨s, t⟩
      have hprev_le : (⨆ (st' : Fin p × Fin q) (_ : idxOf st' < idxOf (s, t)), C st') ≤
          U s.val ⊔ (U (s.val + 1) ⊓ W t.val) := by
        apply iSup_le; rintro ⟨s', t'⟩; apply iSup_le; intro hlt
        rcases (hidx_lt (s', t') (s, t)).mp hlt with hs' | ⟨hs', ht'⟩
        · exact le_trans (le_trans (hC_le (s', t')) inf_le_left)
            (le_trans (hU_mono hs') le_sup_left)
        · have hs_le : (s', t').1.val + 1 ≤ s.val + 1 := by
            change s'.val = s.val at hs'; change s'.val + 1 ≤ s.val + 1; omega
          have ht_le : (s', t').2.val + 1 ≤ t.val := by
            change t'.val < t.val at ht'; change t'.val + 1 ≤ t.val; omega
          refine le_trans (hC_le (s', t')) (le_trans (inf_le_inf (hU_mono hs_le) (hW_mono ht_le)) le_sup_right)
      rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hx_in : x ∈ (U s.val ⊔ (U (s.val + 1) ⊓ W t.val)) ⊓ (U (s.val + 1) ⊓ W (t.val + 1)) :=
        ⟨hprev_le hx1, hC_le (s, t) hx2⟩
      -- By modular law: (U s ⊔ (U (s+1) ⊓ W t)) ⊓ (U (s+1) ⊓ W (t+1)) = (U s ⊓ W (t+1)) ⊔ (U (s+1) ⊓ W t)
      have hmod : (U s.val ⊔ (U (s.val + 1) ⊓ W t.val)) ⊓ (U (s.val + 1) ⊓ W (t.val + 1)) ≤
          (U s.val ⊓ W (t.val + 1)) ⊔ (U (s.val + 1) ⊓ W t.val) := by
        intro z hz
        rcases hz with ⟨hz_sup, hz_U1, hz_W1⟩
        rcases Submodule.mem_sup.mp hz_sup with ⟨u, hu, v, ⟨hvU, hvW⟩, rfl⟩
        have huW1 : u ∈ W (t.val + 1) := by
          have hvW1 : v ∈ W (t.val + 1) := hW_mono (Nat.le_succ _) hvW
          have : u = (u + v) - v := by abel
          rw [this]
          exact Submodule.sub_mem _ hz_W1 hvW1
        exact Submodule.add_mem_sup ⟨hu, huW1⟩ ⟨hvU, hvW⟩
      exact (Submodule.disjoint_def.mp (hC_disj (s, t))) x (hmod hx_in) hx2
    -- Disjointness from strict predecessors under a well-order implies iSupIndep!
    intro st
    rw [Submodule.disjoint_def]
    intro x hxC hxOther
    rcases (Submodule.mem_iSup_iff_exists_dfinsupp _ _).mp hxOther with ⟨f, hf_sum⟩
    -- Note: f : Π₀ u : Fin p × Fin q, ↥(⨆ (_ : u ≠ st), C u)
    let g : Fin p × Fin q → L := fun u => if u = st then -x else (f u).1
    have hg_mem : ∀ u, g u ∈ C u := by
      intro u
      dsimp only [g]
      split_ifs with h
      · subst h; exact Submodule.neg_mem _ hxC
      · have hmem := (f u).2
        simpa [h] using hmem
    have hg_sum : ∑ u : Fin p × Fin q, g u = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ st)]
      have hst : g st = -x := by simp [g]
      have hrest : ∑ u ∈ Finset.univ.erase st, g u = x := by
        rw [← hf_sum, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
        have hsum_all : (f.sum fun i x => (x : L)) = ∑ u : Fin p × Fin q, (f u).1 := by
          unfold DFinsupp.sum
          apply Finset.sum_subset (Finset.subset_univ _)
          intro u _ hu
          rw [DFinsupp.notMem_support_iff.mp hu]
          rfl
        change ∑ u ∈ Finset.univ.erase st, g u = f.sum fun i x => (x : L)
        rw [hsum_all]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ st)]
        have hf_st : (f st).1 = 0 := by
          have hbot : (⨆ (_ : st ≠ st), C st) = ⊥ := by simp
          have hmem : (f st).1 ∈ (⊥ : Submodule k L) := by
            have h1 := (f st).2
            simpa [hbot] using h1
          exact (Submodule.mem_bot k).mp hmem
        rw [hf_st, zero_add]
        apply Finset.sum_congr rfl
        intro u hu
        simp [g, (Finset.mem_erase.mp hu).1]
      rw [hst, hrest, neg_add_cancel]
    -- If g ≠ 0, pick u_max maximizing idxOf u among {u | g u ≠ 0} -> contradiction with hdisj_prev!
    by_contra hxne
    have hsupp_ne : (Finset.univ.filter fun u => g u ≠ 0).Nonempty :=
      ⟨st, Finset.mem_filter.mpr ⟨Finset.mem_univ st, by simp [g, hxne]⟩⟩
    obtain ⟨u_max, hu_mem, hu_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun u => g u ≠ 0) idxOf hsupp_ne
    have hgu_ne : g u_max ≠ 0 := (Finset.mem_filter.mp hu_mem).2
    have hgu_in_prev : -g u_max ∈ ⨆ (st' : Fin p × Fin q) (_ : idxOf st' < idxOf u_max), C st' := by
      have heq : -g u_max = ∑ u ∈ (Finset.univ.filter fun u => g u ≠ 0).erase u_max, g u := by
        have h2 : ∑ u ∈ Finset.univ.filter (fun u => g u ≠ 0), g u = ∑ u : Fin p × Fin q, g u := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro u _ hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
          exact hu
        have h1 : ∑ u ∈ Finset.univ.filter (fun u => g u ≠ 0), g u = 0 := h2.trans hg_sum
        rw [← Finset.add_sum_erase _ _ hu_mem] at h1
        exact (eq_neg_of_add_eq_zero_right h1).symm
      rw [heq]
      apply Submodule.sum_mem
      intro u hu
      have hu_ne : u ≠ u_max := (Finset.mem_erase.mp hu).1
      have hu_le : idxOf u ≤ idxOf u_max := hu_max u (Finset.mem_erase.mp hu).2
      have hidx_inj : Function.Injective idxOf := by
        rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ heq'
        have h1 : ¬idxOf (s₁, t₁) < idxOf (s₂, t₂) := by omega
        have h2 : ¬idxOf (s₂, t₂) < idxOf (s₁, t₁) := by omega
        rw [hidx_lt] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hlt : idxOf u < idxOf u_max := lt_of_le_of_ne hu_le fun heq' => hu_ne (hidx_inj heq')
      exact Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hlt (hg_mem u))
    have h0 := (Submodule.disjoint_def.mp (hdisj_prev u_max)) (-g u_max) hgu_in_prev (Submodule.neg_mem _ (hg_mem u_max))
    exact hgu_ne (neg_eq_zero.mp h0)
  -- Check dimension sums: ∑_t dim C(s,t) = dim U(s+1) - dim U(s) and ∑_s dim C(s,t) = dim W(t+1) - dim W(t)
  have htop_C : (⨆ st : Fin p × Fin q, C st) = ⊤ := by
    have h1 := hrect p q le_rfl le_rfl
    rw [hU_top, hW_top, top_inf_eq] at h1
    rw [← h1]
    apply le_antisymm
    · apply iSup_le; intro st; exact le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < p ∧ st.2.val < q) => C st) st ⟨st.1.isLt, st.2.isLt⟩
    · apply iSup_le; intro st; apply iSup_le; intro _; exact le_iSup C st
  -- Construct basis of L from bases of C st via DirectSum / Module.Basis
  let bC : ∀ st : Fin p × Fin q, Module.Basis (Fin (Module.finrank k (C st))) k (C st) :=
    fun st => Module.finBasis k (C st)
  let totalIdx := Σ st : Fin p × Fin q, Fin (Module.finrank k (C st))
  have hcard_tot : Fintype.card totalIdx = n := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ st : Fin p × Fin q, Module.finrank k (C st) = Module.finrank k L := by
      have hdecomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop_C
      let e1 : (∀ st : Fin p × Fin q, ↥(C st)) ≃ₗ[k] DirectSum (Fin p × Fin q) (fun st => ↥(C st)) :=
        (DirectSum.linearEquivFunOnFintype k (Fin p × Fin q) (fun st => ↥(C st))).symm
      let e2 : DirectSum (Fin p × Fin q) (fun st => ↥(C st)) ≃ₗ[k] L :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hdecomp
      rw [← LinearEquiv.finrank_eq (e1.trans e2), Module.finrank_pi_fintype]
    exact h1
  let eIdx : totalIdx ≃ Fin n := Fintype.equivFinOfCardEq hcard_tot
  let vecs : totalIdx → L := fun ⟨st, j⟩ => (bC st j).1
  have hvecs_ind : LinearIndependent k vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum_st : ∑ st : Fin p × Fin q, (∑ j : Fin (Module.finrank k (C st)), g ⟨st, j⟩ • (bC st j).1) = 0 := by
      rwa [Fintype.sum_sigma] at hg
    have hdecomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep htop_C
    have hzero_st : ∀ st : Fin p × Fin q, ∑ j : Fin (Module.finrank k (C st)), g ⟨st, j⟩ • (bC st j).1 = 0 := by
      let x : DirectSum (Fin p × Fin q) (fun st => C st) :=
        ∑ st : Fin p × Fin q, DirectSum.lof k (Fin p × Fin q) (fun st => ↥(C st)) st
          (∑ j : Fin (Module.finrank k (C st)), g ⟨st, j⟩ • bC st j)
      have hx0 : DirectSum.coeLinearMap C x = 0 := by
        simp only [x, DirectSum.lof_eq_of, map_sum, DirectSum.coeLinearMap_of, Submodule.coe_smul_of_tower]
        exact hsum_st
      have hx : x = 0 := hdecomp.1 (by change DirectSum.coeLinearMap C x = DirectSum.coeLinearMap C 0; simp [hx0])
      intro st
      have hcomp := congr_arg (fun d : DirectSum (Fin p × Fin q) (fun st => C st) =>
        (C st).subtype (DirectSum.component k (Fin p × Fin q) (fun st => ↥(C st)) st d)) hx
      simp only [x, map_zero] at hcomp
      rw [map_sum, map_sum, Finset.sum_eq_single st] at hcomp
      · rw [DirectSum.component.of] at hcomp
        simp only [↓reduceDIte] at hcomp
        simpa using hcomp
      · intro st' _ hne
        rw [DirectSum.component.of]
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ st) h
    rintro ⟨st, j⟩
    have hsub0 : ∑ j' : Fin (Module.finrank k (C st)), g ⟨st, j'⟩ • bC st j' = 0 :=
      Subtype.ext (by simpa using hzero_st st)
    exact Fintype.linearIndependent_iff.mp (bC st).linearIndependent (fun j' => g ⟨st, j'⟩) hsub0 j
  have : Nonempty totalIdx := Fintype.card_pos_iff.mp (by omega)
  let B' : Module.Basis (Fin n) k L :=
    (basisOfLinearIndependentOfCardEqFinrank hvecs_ind hcard_tot).reindex eIdx
  let price' : Fin n → ℝ := fun idx => a (eIdx.symm idx).1.1 + b (eIdx.symm idx).1.2
  let F' : PricedBasis k L :=
    { basis := B'
      price := price'
      price_nonneg := fun idx => add_nonneg (ha_nn _) (hb_nn _) }
  refine ⟨F', ?_, ?_, ?_⟩
  · -- Total price = F₁.totalPrice + F₂.totalPrice
    have htot' : F'.totalPrice =
        (∑ s : Fin p, (∑ t : Fin q, (Module.finrank k (C (s, t)) : ℝ)) * a s) +
        (∑ t : Fin q, (∑ s : Fin p, (Module.finrank k (C (s, t)) : ℝ)) * b t) := by
      unfold PricedBasis.totalPrice
      dsimp only [F', price']
      rw [← Equiv.sum_comp eIdx]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_mul]
      · rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro t _; rw [Finset.sum_mul]
    -- Compute ∑_t dim C(s,t) = dim U(s+1) - dim U(s)
    have hdim_rect : ∀ (s t : ℕ), s ≤ p → t ≤ q →
        Module.finrank k ↥(U s ⊓ W t) =
          ∑ st ∈ Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < s ∧ st.2.val < t),
            Module.finrank k (C st) := by
      intro s t hs ht
      rw [← hrect s t hs ht]
      let S := Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < s ∧ st.2.val < t)
      have hsup : (⨆ (st : Fin p × Fin q) (_ : st.1.val < s ∧ st.2.val < t), C st) =
          ⨆ st : S, C st.1 := by
        apply le_antisymm
        · apply iSup_le; intro st; apply iSup_le; intro hst
          exact le_iSup (fun st : S => C st.1) ⟨st, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩⟩
        · apply iSup_le; rintro ⟨st, hst⟩
          exact le_iSup₂ (f := fun (st : Fin p × Fin q) (_ : st.1.val < s ∧ st.2.val < t) => C st)
            st (Finset.mem_filter.mp hst).2
      rw [hsup]
      have hind_S : iSupIndep (fun st : S => C st.1) := hindep.comp Subtype.val_injective
      have hfin : Module.finrank k ↥(⨆ st : S, C st.1) = ∑ st : S, Module.finrank k (C st.1) := by
        let f : DirectSum S (fun st => ↥(C st.1)) →ₗ[k] ↥(⨆ st : S, C st.1) :=
          LinearMap.codRestrict _ (DirectSum.coeLinearMap (fun st : S => C st.1)) fun d => by
            induction d using DirectSum.induction_on with
            | zero => simp
            | of st x =>
              simp only [DirectSum.coeLinearMap_of]
              exact Submodule.mem_iSup_of_mem st x.2
            | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        have hf_bij : Function.Bijective f := by
          constructor
          · intro x y hxy
            have hsub0 : DirectSum.coeLinearMap (fun st : S => C st.1) (x - y) = 0 := by
              rw [map_sub, sub_eq_zero]
              exact congr_arg Subtype.val hxy
            have hker : ∀ d : DirectSum S (fun st => ↥(C st.1)),
                DirectSum.coeLinearMap (fun st : S => C st.1) d = 0 → d = 0 := by
              intro d hd
              ext st
              change (d st).1 = 0
              have hsum0 : ∑ i : S, (d i).1 = 0 := by
                have hds : ∀ d' : DirectSum S (fun st => ↥(C st.1)),
                    DirectSum.coeLinearMap (fun st : S => C st.1) d' = ∑ i : S, (d' i).1 := by
                  intro d'
                  induction d' using DirectSum.induction_on with
                  | zero => simp
                  | of st y =>
                    rw [DirectSum.coeLinearMap_of, Finset.sum_eq_single st]
                    · simp [DirectSum.of_eq_same]
                    · intro j _ hne; simp [DirectSum.of_eq_of_ne _ _ _ hne]
                    · intro h; exact absurd (Finset.mem_univ st) h
                  | add a b ha hb =>
                    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro i _; rfl
                rw [hds d] at hd
                exact hd
              have hother : -(d st).1 = ∑ i ∈ Finset.univ.erase st, (d i).1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ st)] at hsum0
                exact (eq_neg_of_add_eq_zero_right hsum0).symm
              have hmem_other : -(d st).1 ∈ ⨆ (i : S) (_ : i ≠ st), C i.1 := by
                rw [hother]
                apply Submodule.sum_mem
                intro i hi
                exact Submodule.mem_iSup_of_mem i
                  (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hi).1 (d i).2)
              have hdisj := hind_S st
              have h0 := (Submodule.disjoint_def.mp hdisj) (-(d st).1)
                (Submodule.neg_mem _ (d st).2) hmem_other
              exact neg_eq_zero.mp h0
            exact sub_eq_zero.mp (hker (x - y) hsub0)
          · rintro ⟨v, hv⟩
            rcases (Submodule.mem_iSup_iff_exists_dfinsupp _ _).mp hv with ⟨d, rfl⟩
            refine ⟨d, Subtype.ext ?_⟩
            rfl
        rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hf_bij),
            LinearEquiv.finrank_eq (DirectSum.linearEquivFunOnFintype k S (fun st : S => ↥(C st.1))),
            Module.finrank_pi_fintype]
      rw [hfin, Finset.sum_coe_sort S (fun st => Module.finrank k (C st))]
    -- Even cleaner: prove hdim_row and hdim_col directly!
    have hrow : ∀ s : Fin p, (∑ t : Fin q, (Module.finrank k (C (s, t)) : ℝ)) =
        ((Finset.univ.filter fun i : Fin n => F₁.price i = a s).card : ℝ) := by
      intro s
      have h1 := hdim_rect (s.val + 1) q (by omega) le_rfl
      have h2 := hdim_rect s.val q (by omega) le_rfl
      rw [hW_top, inf_top_eq] at h1 h2
      have hdiff : ∑ t : Fin q, Module.finrank k (C (s, t)) + Module.finrank k (U s.val) =
          Module.finrank k (U (s.val + 1)) := by
        rw [h1, h2]
        let A := Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < s.val ∧ st.2.val < q)
        let B := Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < s.val + 1 ∧ st.2.val < q)
        let Row := Finset.univ.image (fun t : Fin q => (s, t))
        have hdisj : Disjoint Row A := by
          rw [Finset.disjoint_left]
          intro st hR hA
          rcases Finset.mem_image.mp hR with ⟨t, _, rfl⟩
          have hlt := (Finset.mem_filter.mp hA).2.1
          change s.val < s.val at hlt
          omega
        have hunion : Row ∪ A = B := by
          ext ⟨s', t'⟩
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
            Row, A, B, Prod.mk.injEq]
          constructor
          · rintro (⟨t, rfl, rfl⟩ | ⟨hs', ht'⟩)
            · exact ⟨Nat.lt_succ_self _, t.isLt⟩
            · exact ⟨Nat.lt_succ_of_lt hs', ht'⟩
          · rintro ⟨hs', ht'⟩
            by_cases hlt : s'.val < s.val
            · exact Or.inr ⟨hlt, ht'⟩
            · exact Or.inl ⟨t', Fin.ext (by omega), rfl⟩
        change ∑ t : Fin q, Module.finrank k (C (s, t)) + ∑ st ∈ A, Module.finrank k (C st) =
            ∑ st ∈ B, Module.finrank k (C st)
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        rw [Finset.sum_image (fun t₁ _ t₂ _ h => (Prod.mk.inj h).2)]
      -- Match finrank U(s+1) - finrank U(s) with #{i | F₁.price i = a s}
      have hcard_eq : (Finset.univ.filter fun i : Fin n => F₁.price i = a s).card +
          Module.finrank k (U s.val) = Module.finrank k (U (s.val + 1)) := by
        have hU1 : Module.finrank k (U (s.val + 1)) =
            (Finset.univ.filter fun i : Fin n => F₁.price i ≤ a s).card := by
          have : U (s.val + 1) = flagSub F₁ (a s) := by simp [U, s.isLt]
          rw [this, finrank_flagSub]
        rw [hU1]
        by_cases hs0 : s.val = 0
        · have hU0 : Module.finrank k (U s.val) = 0 := by simp [U, hs0]
          rw [hU0, add_zero]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact le_of_eq h
          · intro h
            have hmem : F₁.price i ∈ (S₁ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have hrng : Set.range (S₁.orderEmbOfFin rfl) = (S₁ : Set ℝ) := Finset.range_orderEmbOfFin S₁ rfl
            obtain ⟨s', hs'⟩ : ∃ s' : Fin p, a s' = F₁.price i := by rw [← hrng] at hmem; exact hmem
            have hge : a s ≤ a s' := ha_mono.monotone (Fin.le_def.mpr (by omega))
            rw [hs'] at hge
            exact le_antisymm h hge
        · have hU0 : Module.finrank k (U s.val) =
              (Finset.univ.filter fun i : Fin n => F₁.price i ≤ a ⟨s.val - 1, by omega⟩).card := by
            have : U s.val = flagSub F₁ (a ⟨s.val - 1, by omega⟩) := by
              simp [U, hs0, show s.val - 1 < p by omega]
            rw [this, finrank_flagSub]
          rw [hU0, ← Finset.card_union_of_disjoint]
          · congr 1; ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (heq | hle)
              · exact le_of_eq heq
              · exact le_trans hle (ha_mono.monotone (Fin.le_def.mpr (by dsimp only; omega)))
            · intro hle
              by_cases heq : F₁.price i = a s
              · exact Or.inl heq
              · right
                have hlt : F₁.price i < a s := lt_of_le_of_ne hle heq
                have hmem : F₁.price i ∈ (S₁ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
                have hrng : Set.range (S₁.orderEmbOfFin rfl) = (S₁ : Set ℝ) := Finset.range_orderEmbOfFin S₁ rfl
                obtain ⟨s', hs'⟩ : ∃ s' : Fin p, a s' = F₁.price i := by rw [← hrng] at hmem; exact hmem
                have hs'_lt : s'.val < s.val := Fin.lt_def.mp (ha_mono.lt_iff_lt.mp (by rwa [hs']))
                rw [← hs']
                exact ha_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))
          · rw [Finset.disjoint_filter]
            intro i _ heq hle
            have hlt : a ⟨s.val - 1, by omega⟩ < a s := ha_mono (Fin.lt_def.mpr (by dsimp only; omega))
            linarith
      have hnat : ∑ t : Fin q, Module.finrank k (C (s, t)) =
          (Finset.univ.filter fun i : Fin n => F₁.price i = a s).card := by omega
      exact_mod_cast hnat
    have hcol : ∀ t : Fin q, (∑ s : Fin p, (Module.finrank k (C (s, t)) : ℝ)) =
        ((Finset.univ.filter fun i : Fin n => F₂.price i = b t).card : ℝ) := by
      intro t
      have h1 := hdim_rect p (t.val + 1) le_rfl (by omega)
      have h2 := hdim_rect p t.val le_rfl (by omega)
      rw [hU_top, top_inf_eq] at h1 h2
      have hdiff : ∑ s : Fin p, Module.finrank k (C (s, t)) + Module.finrank k (W t.val) =
          Module.finrank k (W (t.val + 1)) := by
        rw [h1, h2]
        let A := Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < p ∧ st.2.val < t.val)
        let B := Finset.univ.filter (fun st : Fin p × Fin q => st.1.val < p ∧ st.2.val < t.val + 1)
        let Col := Finset.univ.image (fun s : Fin p => (s, t))
        have hdisj : Disjoint Col A := by
          rw [Finset.disjoint_left]
          intro st hR hA
          rcases Finset.mem_image.mp hR with ⟨s, _, rfl⟩
          have hlt := (Finset.mem_filter.mp hA).2.2
          change t.val < t.val at hlt
          omega
        have hunion : Col ∪ A = B := by
          ext ⟨s', t'⟩
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
            Col, A, B, Prod.mk.injEq]
          constructor
          · rintro (⟨s, rfl, rfl⟩ | ⟨hs', ht'⟩)
            · exact ⟨s.isLt, Nat.lt_succ_self _⟩
            · exact ⟨hs', Nat.lt_succ_of_lt ht'⟩
          · rintro ⟨hs', ht'⟩
            by_cases hlt : t'.val < t.val
            · exact Or.inr ⟨hs', hlt⟩
            · exact Or.inl ⟨s', rfl, Fin.ext (by omega)⟩
        change ∑ s : Fin p, Module.finrank k (C (s, t)) + ∑ st ∈ A, Module.finrank k (C st) =
            ∑ st ∈ B, Module.finrank k (C st)
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        rw [Finset.sum_image (fun s₁ _ s₂ _ h => (Prod.mk.inj h).1)]
      have hcard_eq : (Finset.univ.filter fun i : Fin n => F₂.price i = b t).card +
          Module.finrank k (W t.val) = Module.finrank k (W (t.val + 1)) := by
        have hW1 : Module.finrank k (W (t.val + 1)) =
            (Finset.univ.filter fun i : Fin n => F₂.price i ≤ b t).card := by
          have : W (t.val + 1) = flagSub F₂ (b t) := by simp [W, t.isLt]
          rw [this, finrank_flagSub]
        rw [hW1]
        by_cases ht0 : t.val = 0
        · have hW0 : Module.finrank k (W t.val) = 0 := by simp [W, ht0]
          rw [hW0, add_zero]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact le_of_eq h
          · intro h
            have hmem : F₂.price i ∈ (S₂ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
            have hrng : Set.range (S₂.orderEmbOfFin rfl) = (S₂ : Set ℝ) := Finset.range_orderEmbOfFin S₂ rfl
            obtain ⟨t', ht'⟩ : ∃ t' : Fin q, b t' = F₂.price i := by rw [← hrng] at hmem; exact hmem
            have hge : b t ≤ b t' := hb_mono.monotone (Fin.le_def.mpr (by omega))
            rw [ht'] at hge
            exact le_antisymm h hge
        · have hW0 : Module.finrank k (W t.val) =
              (Finset.univ.filter fun i : Fin n => F₂.price i ≤ b ⟨t.val - 1, by omega⟩).card := by
            have : W t.val = flagSub F₂ (b ⟨t.val - 1, by omega⟩) := by
              simp [W, ht0, show t.val - 1 < q by omega]
            rw [this, finrank_flagSub]
          rw [hW0, ← Finset.card_union_of_disjoint]
          · congr 1; ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (heq | hle)
              · exact le_of_eq heq
              · exact le_trans hle (hb_mono.monotone (Fin.le_def.mpr (by dsimp only; omega)))
            · intro hle
              by_cases heq : F₂.price i = b t
              · exact Or.inl heq
              · right
                have hlt : F₂.price i < b t := lt_of_le_of_ne hle heq
                have hmem : F₂.price i ∈ (S₂ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
                have hrng : Set.range (S₂.orderEmbOfFin rfl) = (S₂ : Set ℝ) := Finset.range_orderEmbOfFin S₂ rfl
                obtain ⟨t', ht'⟩ : ∃ t' : Fin q, b t' = F₂.price i := by rw [← hrng] at hmem; exact hmem
                have ht'_lt : t'.val < t.val := Fin.lt_def.mp (hb_mono.lt_iff_lt.mp (by rwa [ht']))
                rw [← ht']
                exact hb_mono.monotone (Fin.le_def.mpr (by dsimp only; omega))
          · rw [Finset.disjoint_filter]
            intro i _ heq hle
            have hlt : b ⟨t.val - 1, by omega⟩ < b t := hb_mono (Fin.lt_def.mpr (by dsimp only; omega))
            linarith
      have hnat : ∑ s : Fin p, Module.finrank k (C (s, t)) =
          (Finset.univ.filter fun i : Fin n => F₂.price i = b t).card := by omega
      exact_mod_cast hnat
    have hsum1 : ∑ s : Fin p, ((Finset.univ.filter fun i : Fin n => F₁.price i = a s).card : ℝ) * a s =
        F₁.totalPrice := by
      unfold PricedBasis.totalPrice
      have hpart : Finset.univ = Finset.univ.biUnion (fun s : Fin p =>
          Finset.univ.filter fun i : Fin n => F₁.price i = a s) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        have hmem : F₁.price i ∈ (S₁ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hrng : Set.range (S₁.orderEmbOfFin rfl) = (S₁ : Set ℝ) := Finset.range_orderEmbOfFin S₁ rfl
        obtain ⟨s, hs⟩ : ∃ s : Fin p, a s = F₁.price i := by rw [← hrng] at hmem; exact hmem
        exact ⟨s, hs.symm⟩
      conv_rhs => rw [hpart, Finset.sum_biUnion (by
        intro s₁ _ s₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (ha_mono.injective (h1.symm.trans h2)))]
      apply Finset.sum_congr rfl
      intro s _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mem_filter.mp hi).2.symm
    have hsum2 : ∑ t : Fin q, ((Finset.univ.filter fun i : Fin n => F₂.price i = b t).card : ℝ) * b t =
        F₂.totalPrice := by
      unfold PricedBasis.totalPrice
      have hpart : Finset.univ = Finset.univ.biUnion (fun t : Fin q =>
          Finset.univ.filter fun i : Fin n => F₂.price i = b t) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        have hmem : F₂.price i ∈ (S₂ : Set ℝ) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hrng : Set.range (S₂.orderEmbOfFin rfl) = (S₂ : Set ℝ) := Finset.range_orderEmbOfFin S₂ rfl
        obtain ⟨t, ht⟩ : ∃ t : Fin q, b t = F₂.price i := by rw [← hrng] at hmem; exact hmem
        exact ⟨t, ht.symm⟩
      conv_rhs => rw [hpart, Finset.sum_biUnion (by
        intro t₁ _ t₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (hb_mono.injective (h1.symm.trans h2)))]
      apply Finset.sum_congr rfl
      intro t _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      exact (Finset.mem_filter.mp hi).2.symm
    rw [htot']
    simp_rw [hrow, hcol]
    rw [hsum1, hsum2]
  · -- Max price ≤ F₁.maxPrice + F₂.maxPrice
    unfold PricedBasis.maxPrice
    apply fold_max_le (add_nonneg (fold_max_nonneg _ _) (fold_max_nonneg _ _))
    intro idx _
    exact add_le_add (ha_le_max _) (hb_le_max _)
  · -- Basis vector price domination: F₁.vecPrice (F'.basis idx) + F₂.vecPrice (F'.basis idx) ≤ F'.price idx
    intro idx
    have hmem : F'.basis idx ∈ C (eIdx.symm idx).1 := by
      change B' idx ∈ C (eIdx.symm idx).1
      simp only [B', Module.Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
      exact (bC (eIdx.symm idx).1 (eIdx.symm idx).2).2
    have hmem_UW := hC_le (eIdx.symm idx).1 hmem
    have hmem1 : F'.basis idx ∈ flagSub F₁ (a (eIdx.symm idx).1.1) := by
      have : U ((eIdx.symm idx).1.1.val + 1) = flagSub F₁ (a (eIdx.symm idx).1.1) := by
        simp [U, (eIdx.symm idx).1.1.isLt]
      rw [← this]; exact hmem_UW.1
    have hmem2 : F'.basis idx ∈ flagSub F₂ (b (eIdx.symm idx).1.2) := by
      have : W ((eIdx.symm idx).1.2.val + 1) = flagSub F₂ (b (eIdx.symm idx).1.2) := by
        simp [W, (eIdx.symm idx).1.2.isLt]
      rw [← this]; exact hmem_UW.2
    exact add_le_add (vecPrice_le_of_mem_flagSub F₁ (ha_nn _) hmem1)
      (vecPrice_le_of_mem_flagSub F₂ (hb_nn _) hmem2)

/-- **Lemma 12.1 (`exlw:add`).**
Let `L` be a nonzero finite-dimensional vector space over a field `k`. For each index `u`,
let `Φ u` be a multilinear form of arity `l u` on `L`. Suppose a nonempty finite list of
priced bases `F i` (`i ∈ I`) satisfies that every tuple of basis directions from `F i`
detected by `Φ u` costs at least `f i u` in `F i`. Then there is a single priced basis `F'`
with total price equal to `∑ i ∈ I, (F i).totalPrice`, maximum price at most
`∑ i ∈ I, (F i).maxPrice`, and lower bound `∑ i ∈ I, f i u` for every tuple of vectors in `L`
detected by `Φ u` (in particular every detected basis tuple of `F'`). -/
theorem exlw_add {k L U ι : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (hL : 0 < Module.finrank k L)
    (l : U → ℕ)
    (Φ : ∀ u : U, MultilinearMap (RingHom.id k) (fun _ : Fin (l u) => L) k)
    (I : Finset ι) (hI : I.Nonempty)
    (F : ι → PricedBasis k L) (f : ι → U → ℝ)
    (hbound : ∀ i ∈ I, ∀ u : U, ∀ t : Fin (l u) → Fin (Module.finrank k L),
      Φ u (fun j => (F i).basis (t j)) ≠ 0 → f i u ≤ (F i).tupleCost t) :
    ∃ F' : PricedBasis k L,
      F'.totalPrice = ∑ i ∈ I, (F i).totalPrice ∧
      F'.maxPrice ≤ ∑ i ∈ I, (F i).maxPrice ∧
      ∀ u : U, ∀ v : Fin (l u) → L,
        Φ u v ≠ 0 → ∑ i ∈ I, f i u ≤ F'.vecTupleCost v := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i₀ =>
    refine ⟨F i₀, by simp, by simp, fun u v hv => ?_⟩
    simp only [Finset.sum_singleton]
    exact extend_bound_to_vecs (F i₀) (Φ u) (f i₀ u) (hbound i₀ (Finset.mem_singleton_self i₀) u) v hv
  | cons i₀ s hi₀ hs ih =>
    obtain ⟨F_s, htot_s, hmax_s, hvec_s⟩ :=
      ih (fun i hi => hbound i (Finset.mem_cons_of_mem hi))
    obtain ⟨F', htot', hmax', hdom'⟩ := combine_two_bases hL (F i₀) F_s
    refine ⟨F', ?_, ?_, ?_⟩
    · rw [Finset.sum_cons, htot', htot_s]
    · rw [Finset.sum_cons]; linarith
    · intro u v hv
      rw [Finset.sum_cons]
      apply extend_bound_to_vecs F' (Φ u) (f i₀ u + ∑ i ∈ s, f i u) _ v hv
      intro t ht
      have h1 : f i₀ u ≤ (F i₀).vecTupleCost (fun j => F'.basis (t j)) :=
        extend_bound_to_vecs (F i₀) (Φ u) (f i₀ u) (hbound i₀ (Finset.mem_cons_self _ _) u) _ ht
      have h2 : ∑ i ∈ s, f i u ≤ F_s.vecTupleCost (fun j => F'.basis (t j)) :=
        hvec_s u (fun j => F'.basis (t j)) ht
      have h3 : (F i₀).vecTupleCost (fun j => F'.basis (t j)) +
          F_s.vecTupleCost (fun j => F'.basis (t j)) ≤ F'.tupleCost t := by
        unfold PricedBasis.vecTupleCost PricedBasis.tupleCost
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hdom' (t j)
      linarith

private lemma minDetectedCost_le_of_detected {k L : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {l : ℕ} (F : PricedBasis k L)
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin l => L) k)
    (t : Fin l → Fin (Module.finrank k L)) (ht : Φ (fun j => F.basis (t j)) ≠ 0) :
    F.minDetectedCost Φ ≤ F.tupleCost t := by
  unfold PricedBasis.minDetectedCost
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨t', _, rfl⟩
    exact Finset.sum_nonneg fun j _ => F.price_nonneg (t' j)
  · exact ⟨t, ht, rfl⟩

private lemma le_minDetectedCost_of_forall {k L : Type*} [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L]
    {l : ℕ} (F : PricedBasis k L)
    (Φ : MultilinearMap (RingHom.id k) (fun _ : Fin l => L) k) (hΦ : Φ ≠ 0) (c : ℝ)
    (h : ∀ t : Fin l → Fin (Module.finrank k L), Φ (fun j => F.basis (t j)) ≠ 0 → c ≤ F.tupleCost t) :
    c ≤ F.minDetectedCost Φ := by
  have hne : {r : ℝ | ∃ t : Fin l → Fin (Module.finrank k L),
      Φ (fun j => F.basis (t j)) ≠ 0 ∧ F.tupleCost t = r}.Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v, Φ v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hΦ (MultilinearMap.ext hall)
    obtain ⟨t, ht, _⟩ := exists_detected_basis_tuple F Φ v hv
    exact ⟨F.tupleCost t, t, ht, rfl⟩
  unfold PricedBasis.minDetectedCost
  apply le_csInf hne
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

private def scalePricedBasis {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (c : ℝ) (hc : 0 ≤ c) : PricedBasis k L where
  basis := F.basis
  price := fun i => c * F.price i
  price_nonneg := fun i => mul_nonneg hc (F.price_nonneg i)

private lemma scalePricedBasis_total {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (c : ℝ) (hc : 0 ≤ c) :
    (scalePricedBasis F c hc).totalPrice = c * F.totalPrice := by
  unfold PricedBasis.totalPrice scalePricedBasis
  exact (Finset.mul_sum _ _ _).symm

private lemma scalePricedBasis_max {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (F : PricedBasis k L) (c : ℝ) (hc : 0 ≤ c) :
    (scalePricedBasis F c hc).maxPrice ≤ c * F.maxPrice := by
  unfold PricedBasis.maxPrice scalePricedBasis
  apply fold_max_le (mul_nonneg hc (fold_max_nonneg _ _))
  intro i _
  exact mul_le_mul_of_nonneg_left (le_fold_max (Finset.mem_univ i)) hc

/-- **Theorem 12.2 (`exlw:law`, finite convex separation / minimax theorem).**
Let `L` be a nonzero finite-dimensional vector space over a field `k`, `U` a nonempty finite
set of positive integers, `j > 0`, and for each `u ∈ U` let `Φ u` be a nonzero multilinear
form of arity `l u` on `L`. Suppose every priced basis `F` of `L` admits some `u ∈ U` with
`m_F(Φ u) / u ≤ C_F / j + 4 γ_F`. Then there exists a single probability distribution `μ` on
`U` such that simultaneously for all priced bases `F`,
`∑ u ∈ U, μ u * (m_F(Φ u) / u) ≤ C_F / j + 4 γ_F`. -/
theorem exlw_law_minimax {k L : Type*} [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (hL : 0 < Module.finrank k L)
    (U : Finset ℕ) (hU : U.Nonempty) (hUpos : ∀ u ∈ U, 0 < u)
    (l : ℕ → ℕ)
    (Φ : ∀ u : ℕ, MultilinearMap (RingHom.id k) (fun _ : Fin (l u) => L) k)
    (hΦ : ∀ u ∈ U, Φ u ≠ 0)
    (j : ℝ) (hj : 0 < j)
    (hsingle : ∀ F : PricedBasis k L, ∃ u ∈ U,
      F.minDetectedCost (Φ u) / (u : ℝ) ≤ F.totalPrice / j + 4 * F.maxPrice) :
    ∃ μ : ℕ → ℝ,
      (∀ u ∈ U, 0 ≤ μ u) ∧
      (∑ u ∈ U, μ u = 1) ∧
      ∀ F : PricedBasis k L,
        ∑ u ∈ U, μ u * (F.minDetectedCost (Φ u) / (u : ℝ)) ≤
          F.totalPrice / j + 4 * F.maxPrice := by
  classical
  -- Compact probability simplex Δ on U
  let Δ : Set (U → ℝ) := {μ | (∀ u, 0 ≤ μ u) ∧ ∑ u : U, μ u = 1}
  have hΔ_compact : IsCompact Δ := by
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {μ : U → ℝ | ∀ u, 0 ≤ μ u} := by
        have heq : {μ : U → ℝ | ∀ u, 0 ≤ μ u} = ⋂ u : U, {μ : U → ℝ | (0 : ℝ) ≤ μ u} := by
          ext μ; simp
        rw [heq]
        exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_apply u)
      have h2 : IsClosed {μ : U → ℝ | ∑ u : U, μ u = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : U => Set.Icc (0 : ℝ) 1) := by
      intro μ hμ u _
      refine ⟨hμ.1 u, ?_⟩
      have hle : μ u ≤ ∑ v : U, μ v := Finset.single_le_sum (fun v _ => hμ.1 v) (Finset.mem_univ u)
      linarith [hμ.2]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_ne : Δ.Nonempty := by
    rcases hU with ⟨u₀, hu₀⟩
    refine ⟨fun u => if u.1 = u₀ then 1 else 0, fun u => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_eq_single (⟨u₀, hu₀⟩ : U)]
    · simp
    · intro u _ hne; simp [show u.1 ≠ u₀ from fun h => hne (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 1: Finite-list feasibility via quadratic minimization + Lemma 12.1 (`exlw_add`)
  have hfin : ∀ (N : ℕ) (Fs : Fin N → PricedBasis k L),
      ∃ μ ∈ Δ, ∀ i : Fin N,
        ∑ u : U, μ u * ((Fs i).minDetectedCost (Φ u.1) / (u.1 : ℝ)) ≤
          (Fs i).totalPrice / j + 4 * (Fs i).maxPrice := by
    intro N Fs
    let g : Fin N → U → ℝ := fun i u =>
      (Fs i).minDetectedCost (Φ u.1) / (u.1 : ℝ) - (Fs i).totalPrice / j - 4 * (Fs i).maxPrice
    let obj : (U → ℝ) → ℝ := fun μ =>
      ∑ i : Fin N, (max (∑ u : U, μ u * g i u) 0) ^ 2
    have hobj_cont : Continuous obj := by
      dsimp only [obj]; fun_prop
    obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hobj_cont.continuousOn
    let w : Fin N → ℝ := fun i => max (∑ u : U, μ₀ u * g i u) 0
    have hw_nn : ∀ i, 0 ≤ w i := fun i => le_max_right _ _
    have hobj0 : obj μ₀ = 0 := by
      by_contra hne0
      have hpos : 0 < obj μ₀ := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hne0)
      -- First-order optimality along (1 - t) μ₀ + t δ_u gives ∑ i, w i * g i u ≥ obj μ₀ > 0 for all u : U!
      have hdir : ∀ u₀ : U, obj μ₀ ≤ ∑ i : Fin N, w i * g i u₀ := by
        intro u₀
        let δ : U → ℝ := fun u => if u = u₀ then 1 else 0
        have hδ_mem : δ ∈ Δ := by
          refine ⟨fun u => by dsimp only [δ]; split_ifs <;> norm_num, ?_⟩
          simp [δ]
        have hstep_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
            0 ≤ 2 * (∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
              t * ∑ i : Fin N, (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2 := by
          intro t ht0 ht1
          let μt : U → ℝ := fun u => (1 - t) * μ₀ u + t * δ u
          have hμt_mem : μt ∈ Δ := by
            refine ⟨fun u => add_nonneg (mul_nonneg (by linarith) (hμ₀_mem.1 u)) (mul_nonneg ht0.le (hδ_mem.1 u)), ?_⟩
            dsimp only [μt]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hμ₀_mem.2, hδ_mem.2]
            ring
          have hle : obj μ₀ ≤ obj μt := hμ₀_min hμt_mem
          have hdiff_le : obj μt - obj μ₀ ≤
              2 * t * (∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
              t ^ 2 * ∑ i : Fin N, (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2 := by
            have hterm : ∀ i : Fin N,
                (max (∑ u : U, μt u * g i u) 0) ^ 2 - (w i) ^ 2 ≤
                  2 * t * (w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
                  t ^ 2 * (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2 := by
              intro i
              set A := ∑ u : U, μ₀ u * g i u
              set D := g i u₀ - A
              have hμt_eval : ∑ u : U, μt u * g i u = A + t * D := by
                have h1 : ∑ u : U, μt u * g i u = (1 - t) * A + t * g i u₀ := by
                  dsimp only [μt]
                  have hsum_δ : ∑ u : U, δ u * g i u = g i u₀ := by
                    rw [Finset.sum_eq_single u₀]
                    · simp [δ]
                    · intro u _ hne; simp [δ, hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  calc ∑ u : U, ((1 - t) * μ₀ u + t * δ u) * g i u
                      = ∑ u : U, ((1 - t) * (μ₀ u * g i u) + t * (δ u * g i u)) := by
                        apply Finset.sum_congr rfl; intro u _; ring
                    _ = (1 - t) * A + t * ∑ u : U, δ u * g i u := by
                        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                    _ = (1 - t) * A + t * g i u₀ := by rw [hsum_δ]
                rw [h1]; dsimp only [D]; ring
              rw [hμt_eval]
              change (max (A + t * D) 0) ^ 2 - (max A 0) ^ 2 ≤ 2 * t * (max A 0 * D) + t ^ 2 * D ^ 2
              by_cases hAt : 0 ≤ A + t * D
              · rw [max_eq_left hAt]
                by_cases hA : 0 ≤ A
                · rw [max_eq_left hA]; linarith [show (A + t * D) ^ 2 - A ^ 2 = 2 * t * (A * D) + t ^ 2 * D ^ 2 by ring]
                · push Not at hA
                  rw [max_eq_right hA.le]
                  have h1 : A + t * D ≤ t * D := by linarith
                  have h2 : (A + t * D) ^ 2 ≤ (t * D) ^ 2 := by nlinarith
                  nlinarith [show (t * D) ^ 2 = t ^ 2 * D ^ 2 by ring]
              · push Not at hAt
                rw [max_eq_right hAt.le, zero_pow (by norm_num), zero_sub]
                by_cases hA : 0 ≤ A
                · rw [max_eq_left hA]
                  nlinarith [sq_nonneg (A + t * D)]
                · push Not at hA
                  rw [max_eq_right hA.le]
                  nlinarith [sq_nonneg (t * D)]
            calc obj μt - obj μ₀ = ∑ i : Fin N, ((max (∑ u : U, μt u * g i u) 0) ^ 2 - (w i) ^ 2) := by
                  dsimp only [obj, w]; rw [Finset.sum_sub_distrib]
              _ ≤ ∑ i : Fin N, (2 * t * (w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
                    t ^ 2 * (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2) :=
                  Finset.sum_le_sum fun i _ => hterm i
              _ = 2 * t * (∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
                  t ^ 2 * ∑ i : Fin N, (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have h0 : 0 ≤ t * (2 * (∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) +
              t * ∑ i : Fin N, (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2) := by linarith
          exact nonneg_of_mul_nonneg_right h0 ht0
        have hderiv : 0 ≤ ∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u) := by
          by_contra hneg; push Not at hneg
          set M := ∑ i : Fin N, (g i u₀ - ∑ u : U, μ₀ u * g i u) ^ 2
          have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
          set t := min 1 (-(∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) / (M + 1))
          have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
          have ht1 : t ≤ 1 := min_le_left _ _
          have ht2 : t * (M + 1) ≤ -(∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u)) :=
            (le_div_iff₀ (by linarith : 0 < M + 1)).mp (min_le_right _ _)
          have hs := hstep_t t ht0 ht1
          nlinarith
        have hwi_sq : ∀ i : Fin N, w i * (∑ u : U, μ₀ u * g i u) = (w i) ^ 2 := by
          intro i
          dsimp only [w]
          by_cases hA : 0 ≤ ∑ u : U, μ₀ u * g i u
          · rw [max_eq_left hA, sq]
          · push Not at hA; rw [max_eq_right hA.le, zero_mul, zero_pow (by norm_num)]
        have hexp : ∑ i : Fin N, w i * (g i u₀ - ∑ u : U, μ₀ u * g i u) =
            (∑ i : Fin N, w i * g i u₀) - obj μ₀ := by
          dsimp only [obj]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _; rw [mul_sub, hwi_sq i]
        linarith
      -- Scale each Fs i by w i and combine via Lemma 12.1 (`exlw_add`)!
      let I_pos : Finset (Fin N) := Finset.univ.filter fun i => 0 < w i
      have hI_ne : I_pos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : obj μ₀ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hnot : i ∉ I_pos := by rw [hemp]; simp
          simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          have hw0 : w i = 0 := le_antisymm hnot (hw_nn i)
          dsimp only [w] at hw0
          rw [hw0, zero_pow (by norm_num)]
        linarith
      obtain ⟨F', htot', hmax', hvec'⟩ := exlw_add hL l Φ I_pos hI_ne
        (fun i => scalePricedBasis (Fs i) (w i) (hw_nn i))
        (fun i u => w i * (Fs i).minDetectedCost (Φ u))
        (fun i _ u t ht => by
          have h1 : (Fs i).minDetectedCost (Φ u) ≤ (Fs i).tupleCost t :=
            minDetectedCost_le_of_detected (Fs i) (Φ u) t ht
          have h2 : (scalePricedBasis (Fs i) (w i) (hw_nn i)).tupleCost t = w i * (Fs i).tupleCost t := by
            unfold PricedBasis.tupleCost scalePricedBasis
            exact (Finset.mul_sum _ _ _).symm
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1 (hw_nn i))
      -- Contradict hsingle F'!
      obtain ⟨u₀, hu₀, hsingle_u₀⟩ := hsingle F'
      have hm_ge : ∑ i ∈ I_pos, w i * (Fs i).minDetectedCost (Φ u₀) ≤ F'.minDetectedCost (Φ u₀) := by
        apply le_minDetectedCost_of_forall F' (Φ u₀) (hΦ u₀ hu₀)
        intro t ht
        have hv := hvec' u₀ (fun j => F'.basis (t j)) ht
        have hvec_le_tup : F'.vecTupleCost (fun j => F'.basis (t j)) ≤ F'.tupleCost t := by
          apply Finset.sum_le_sum
          intro j _
          unfold PricedBasis.vecPrice
          apply fold_max_le (F'.price_nonneg (t j))
          intro r hr
          rw [Finset.mem_filter] at hr
          have hrt : r = t j := by
            by_contra hne
            have h0 : F'.basis.repr (F'.basis (t j)) r = 0 := by
              rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
            exact hr.2 h0
          rw [hrt]
        linarith
      have htot_eq : F'.totalPrice = ∑ i : Fin N, w i * (Fs i).totalPrice := by
        rw [htot']
        have h1 : ∑ i ∈ I_pos, (scalePricedBasis (Fs i) (w i) (hw_nn i)).totalPrice =
            ∑ i ∈ I_pos, w i * (Fs i).totalPrice :=
          Finset.sum_congr rfl fun i _ => scalePricedBasis_total (Fs i) (w i) (hw_nn i)
        rw [h1]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        rw [le_antisymm hi (hw_nn i), zero_mul]
      have hmax_le : F'.maxPrice ≤ ∑ i : Fin N, w i * (Fs i).maxPrice := by
        calc F'.maxPrice ≤ ∑ i ∈ I_pos, (scalePricedBasis (Fs i) (w i) (hw_nn i)).maxPrice := hmax'
          _ ≤ ∑ i ∈ I_pos, w i * (Fs i).maxPrice :=
            Finset.sum_le_sum fun i _ => scalePricedBasis_max (Fs i) (w i) (hw_nn i)
          _ = ∑ i : Fin N, w i * (Fs i).maxPrice := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro i _ hi
            simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            rw [le_antisymm hi (hw_nn i), zero_mul]
      have hm_all : ∑ i : Fin N, w i * (Fs i).minDetectedCost (Φ u₀) ≤ F'.minDetectedCost (Φ u₀) := by
        have h1 : ∑ i ∈ I_pos, w i * (Fs i).minDetectedCost (Φ u₀) =
            ∑ i : Fin N, w i * (Fs i).minDetectedCost (Φ u₀) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          rw [le_antisymm hi (hw_nn i), zero_mul]
        have htot_div : F'.totalPrice / j = (∑ i : Fin N, w i * (Fs i).totalPrice) / j := by rw [htot_eq]
        linarith
      have hu₀_pos : (0 : ℝ) < (u₀ : ℝ) := by exact_mod_cast hUpos u₀ hu₀
      have hcomb_gt : 0 < F'.minDetectedCost (Φ u₀) / (u₀ : ℝ) - F'.totalPrice / j - 4 * F'.maxPrice := by
        have hd := hdir ⟨u₀, hu₀⟩
        have hdiv : (∑ i : Fin N, w i * (Fs i).minDetectedCost (Φ u₀)) / (u₀ : ℝ) ≤
            F'.minDetectedCost (Φ u₀) / (u₀ : ℝ) := div_le_div_of_nonneg_right hm_all hu₀_pos.le
        have hsum_g : ∑ i : Fin N, w i * g i ⟨u₀, hu₀⟩ =
            (∑ i : Fin N, w i * (Fs i).minDetectedCost (Φ u₀)) / (u₀ : ℝ) -
            (∑ i : Fin N, w i * (Fs i).totalPrice) / j -
            4 * (∑ i : Fin N, w i * (Fs i).maxPrice) := by
          dsimp only [g]
          rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _; ring
        have htot_div : F'.totalPrice / j = (∑ i : Fin N, w i * (Fs i).totalPrice) / j := by rw [htot_eq]
        linarith
      linarith
    refine ⟨μ₀, hμ₀_mem, fun i => ?_⟩
    have hsq0 : (max (∑ u : U, μ₀ u * g i u) 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => sq_nonneg _).mp hobj0 i (Finset.mem_univ i)
    have hle0 : ∑ u : U, μ₀ u * g i u ≤ 0 := by
      have hm0 : max (∑ u : U, μ₀ u * g i u) 0 = 0 := sq_eq_zero_iff.mp hsq0
      linarith [le_max_left (∑ u : U, μ₀ u * g i u) 0]
    have hrew : ∑ u : U, μ₀ u * g i u =
        (∑ u : U, μ₀ u * ((Fs i).minDetectedCost (Φ u.1) / (u.1 : ℝ))) -
        ((Fs i).totalPrice / j + 4 * (Fs i).maxPrice) := by
      dsimp only [g]
      have hconst : ∑ u : U, μ₀ u * ((Fs i).totalPrice / j + 4 * (Fs i).maxPrice) =
          (Fs i).totalPrice / j + 4 * (Fs i).maxPrice := by
        rw [← Finset.sum_mul, hμ₀_mem.2, one_mul]
      rw [← hconst, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro u _; ring
    linarith
  -- Step 2: Compactness (finite intersection property on Δ) for all priced bases simultaneously
  let Kset : PricedBasis k L → Set (U → ℝ) := fun F =>
    {μ | ∑ u : U, μ u * (F.minDetectedCost (Φ u.1) / (u.1 : ℝ)) ≤ F.totalPrice / j + 4 * F.maxPrice}
  have hK_closed : ∀ F, IsClosed (Kset F) := fun F =>
    isClosed_le (by fun_prop) continuous_const
  have hnonempty_inter : (Δ ∩ ⋂ F : PricedBasis k L, Kset F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨S, hS_empty⟩ := hΔ_compact.elim_finite_subfamily_closed Kset hK_closed
      (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    let Fs : Fin S.card → PricedBasis k L := fun i => (S.equivFin.symm i).1
    obtain ⟨μ, hμ_Δ, hμ_Fs⟩ := hfin S.card Fs
    have hμ_in : μ ∈ ⋂ F ∈ S, Kset F := by
      refine Set.mem_iInter₂.mpr fun F hF => ?_
      have h1 := hμ_Fs (S.equivFin ⟨F, hF⟩)
      simpa [Fs, Kset] using h1
    exact Set.disjoint_left.mp hS_empty hμ_Δ hμ_in
  obtain ⟨μ_sub, hμ_Δ, hμ_all⟩ := hnonempty_inter
  refine ⟨fun u => if h : u ∈ U then μ_sub ⟨u, h⟩ else 0, ?_, ?_, ?_⟩
  · intro u hu; simp [hu, hμ_Δ.1 ⟨u, hu⟩]
  · have hsum : ∑ u ∈ U, (if h : u ∈ U then μ_sub ⟨u, h⟩ else 0) = ∑ u : U, μ_sub u := by
      rw [← Finset.sum_coe_sort U]
      apply Finset.sum_congr rfl
      intro u _; simp [u.2]
    rw [hsum, hμ_Δ.2]
  · intro F
    have h1 := Set.mem_iInter.mp hμ_all F
    have hsum : ∑ u ∈ U, (if h : u ∈ U then μ_sub ⟨u, h⟩ else 0) * (F.minDetectedCost (Φ u) / (u : ℝ)) =
        ∑ u : U, μ_sub u * (F.minDetectedCost (Φ u.1) / (u.1 : ℝ)) := by
      rw [← Finset.sum_coe_sort U]
      apply Finset.sum_congr rfl
      intro u _; simp [u.2]
    rw [hsum]
    exact h1

end CarlssonExcess
