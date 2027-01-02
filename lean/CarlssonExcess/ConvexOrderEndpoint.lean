-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs
public import CarlssonExcess.FloorIntegral

@[expose] public section
noncomputable section

namespace CarlssonExcess

open MeasureTheory

/-! ## Helper lemmas for Theorem 12.5 (`exlw:convex`) and Corollary 12.6 (`exlw:gain`) -/

private lemma finset_sum_measure_apply {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ι → Measure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Measure.coe_add, Pi.add_apply, ih]

private lemma integral_finset_sum_dirac' {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(∑ i ∈ s, Measure.dirac (a i)) = ∑ i ∈ s, f (a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    have h1 : Integrable f (Measure.dirac (a j)) := integrable_dirac (by simp)
    have h2 : Integrable f (∑ i ∈ s, Measure.dirac (a i)) := by
      clear ih h1 hjs
      induction s using Finset.induction with
      | empty => simp
      | insert x s' hxs' ihs =>
        rw [Finset.sum_insert hxs']
        exact (integrable_dirac (by simp)).add_measure ihs
    rw [integral_add_measure h1 h2, integral_dirac, ih]

private lemma distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) :
    distToInt x ≤ |x - (n : ℝ)| := by
  rw [distToInt]
  by_cases hlt : |x - (n : ℝ)| < 1 / 2
  · have hr : round x = n := by
      rw [round_eq, Int.floor_eq_iff]
      have := abs_lt.mp hlt
      constructor <;> linarith
    rw [hr]
  · push Not at hlt
    exact le_trans (abs_sub_round x) hlt

private lemma distToInt_sub_int (k : ℤ) (x : ℝ) :
    distToInt ((k : ℝ) - x) = distToInt x := by
  apply le_antisymm
  · calc distToInt ((k : ℝ) - x) ≤ |((k : ℝ) - x) - (((k - round x : ℤ) : ℝ))| :=
          distToInt_le_abs_sub_int _ _
      _ = |x - (round x : ℝ)| := by
          push_cast; rw [← abs_neg]; congr 1; ring
      _ = distToInt x := rfl
  · calc distToInt x ≤ |x - (((k - round ((k : ℝ) - x) : ℤ) : ℝ))| :=
          distToInt_le_abs_sub_int _ _
      _ = |((k : ℝ) - x) - (round ((k : ℝ) - x) : ℝ)| := by
          push_cast; rw [← abs_neg]; congr 1; ring
      _ = distToInt ((k : ℝ) - x) := rfl

private lemma midpointNu_isProb (k : ℕ) : IsProbabilityMeasure (midpointNu k) := by
  constructor
  by_cases hk : k = 0
  · subst hk
    simp [midpointNu, Real.volume_Icc]
  · simp only [midpointNu, hk, ↓reduceIte, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [ENNReal.inv_mul_cancel (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)]

private lemma midpointNu_zero_singleton (k : ℕ) : midpointNu k {0} = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [midpointNu]
  · simp only [midpointNu, hk, ↓reduceIte, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    have hsum : ∑ i : Fin k, (if (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) = 0 then (1 : ENNReal) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hne : (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) ≠ 0 := by positivity
      simp [hne]
    rw [hsum, mul_zero]

private lemma midpointNu_Icc_compl (k : ℕ) : midpointNu k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [midpointNu]
  · simp only [midpointNu, hk, ↓reduceIte, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_apply, Set.mem_compl_iff,
      Set.mem_Icc, Pi.one_apply, smul_eq_mul]
    have hsum : ∑ i : Fin k,
        (if ¬(0 ≤ (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) ∧
              (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1) then (1 : ENNReal) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hi_lt : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      have hmem : 0 ≤ (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) ∧
          (2 * (i.val : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 := by
        constructor
        · positivity
        · rw [div_le_one (by positivity)]; linarith
      simp [hmem]
    rw [hsum, mul_zero]

private lemma midpointNu_mean (k : ℕ) : ∫ t, t ∂(midpointNu k) = 1 / 2 := by
  by_cases hk : k = 0
  · subst hk
    simp only [midpointNu, ↓reduceIte]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_id]
    norm_num
  · simp only [midpointNu, hk, ↓reduceIte]
    rw [integral_smul_measure, integral_finset_sum_dirac']
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hodd : ∑ i : Fin k, (2 * (i.val : ℝ) + 1) = (k : ℝ) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2 * (i : ℝ) + 1) k]
      clear hk hkpos
      induction k with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [← Finset.sum_div, hodd]
    field_simp [hkpos.ne']

private lemma midpointNu_sq (k : ℕ) :
    ∫ t, t ^ 2 ∂(midpointNu k) =
      if k = 0 then 1 / 3 else 1 / 3 - 1 / (12 * (k : ℝ) ^ 2) := by
  by_cases hk : k = 0
  · subst hk
    simp only [midpointNu, ↓reduceIte]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        integral_pow]
    norm_num
  · simp only [midpointNu, hk, ↓reduceIte]
    rw [integral_smul_measure, integral_finset_sum_dirac']
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hsum_sq : ∑ i : Fin k, (2 * (i.val : ℝ) + 1) ^ 2 =
        (k : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (2 * (i : ℝ) + 1) ^ 2) k]
      clear hk hkpos
      induction k with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hrewrite : ∑ i : Fin k, ((2 * (i.val : ℝ) + 1) / (2 * (k : ℝ))) ^ 2 =
        (∑ i : Fin k, (2 * (i.val : ℝ) + 1) ^ 2) / (4 * (k : ℝ) ^ 2) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hrewrite, hsum_sq]
    field_simp [hkpos.ne']
    ring

private lemma nuMeasure_isProb (w_inf : ℝ) (w : ℕ+ → ℝ)
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1) :
    IsProbabilityMeasure (nuMeasure w_inf w) := by
  constructor
  have : ∀ k : ℕ, IsProbabilityMeasure (midpointNu k) := midpointNu_isProb
  simp only [nuMeasure, Measure.coe_add, Pi.add_apply, smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hw_sum, ← ENNReal.ofReal_add hw_inf (tsum_nonneg hw),
      hw_tot, ENNReal.ofReal_one]

private lemma nuMeasure_Icc_compl (w_inf : ℝ) (w : ℕ+ → ℝ) :
    nuMeasure w_inf w (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  simp only [nuMeasure, Measure.coe_add, Pi.add_apply, smul_apply,
    Measure.sum_apply _ measurableSet_Icc.compl, midpointNu_Icc_compl, smul_zero, tsum_zero, add_zero]

private lemma nuMeasure_zero_singleton (w_inf : ℝ) (w : ℕ+ → ℝ) :
    nuMeasure w_inf w ({0} : Set ℝ) = 0 := by
  simp only [nuMeasure, Measure.coe_add, Pi.add_apply, smul_apply,
    Measure.sum_apply _ (measurableSet_singleton (0 : ℝ)), midpointNu_zero_singleton,
    smul_zero, tsum_zero, add_zero]

private lemma integral_nuMeasure_of_bounded {w_inf : ℝ} {w : ℕ+ → ℝ}
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) :
    Integrable f (nuMeasure w_inf w) ∧
    ∫ t, f t ∂(nuMeasure w_inf w) =
      w_inf * ∫ t, f t ∂(midpointNu 0) + ∑' k : ℕ+, w k * ∫ t, f t ∂(midpointNu k.val) := by
  have : ∀ k : ℕ, IsProbabilityMeasure (midpointNu k) := midpointNu_isProb
  have hbound_int : ∀ k : ℕ, Integrable f (midpointNu k) := by
    intro k
    have hae : ∀ᵐ t ∂(midpointNu k), t ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr (midpointNu_Icc_compl k)
    refine Integrable.mono' (integrable_const M) hf_meas.aestronglyMeasurable ?_
    filter_upwards [hae] with t ht
    simpa [Real.norm_eq_abs] using hbdd t ht
  have hpart1 : Integrable f (ENNReal.ofReal w_inf • midpointNu 0) :=
    (hbound_int 0).smul_measure ENNReal.ofReal_ne_top
  have hpart2 : Integrable f (Measure.sum fun k : ℕ+ => ENNReal.ofReal (w k) • midpointNu k.val) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hle : ∑' k : ℕ+, ∫⁻ t, ‖f t‖ₑ ∂(ENNReal.ofReal (w k) • midpointNu k.val) ≤
        ENNReal.ofReal ((∑' k : ℕ+, w k) * M) := by
      have hterm : ∀ k : ℕ+, ∫⁻ t, ‖f t‖ₑ ∂(ENNReal.ofReal (w k) • midpointNu k.val) ≤
          ENNReal.ofReal (w k * M) := by
        intro k
        rw [lintegral_smul_measure, smul_eq_mul]
        have hae : ∀ᵐ t ∂(midpointNu k.val), t ∈ Set.Icc (0 : ℝ) 1 :=
          ae_iff.mpr (midpointNu_Icc_compl k.val)
        have h1 : ∫⁻ t, ‖f t‖ₑ ∂(midpointNu k.val) ≤ ENNReal.ofReal M := by
          calc ∫⁻ t, ‖f t‖ₑ ∂(midpointNu k.val)
              ≤ ∫⁻ _t, ENNReal.ofReal M ∂(midpointNu k.val) := by
                apply lintegral_mono_ae
                filter_upwards [hae] with t ht
                rw [Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_ofReal (hbdd t ht)
            _ = ENNReal.ofReal M := by simp
        rw [ENNReal.ofReal_mul (hw k)]
        gcongr
      calc ∑' k : ℕ+, ∫⁻ t, ‖f t‖ₑ ∂(ENNReal.ofReal (w k) • midpointNu k.val)
          ≤ ∑' k : ℕ+, ENNReal.ofReal (w k * M) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' k : ℕ+, w k * M) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hw k) hM) (hw_sum.mul_right M)).symm
        _ = ENNReal.ofReal ((∑' k : ℕ+, w k) * M) := by rw [tsum_mul_right]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hpart1.add_measure hpart2, ?_⟩
  rw [nuMeasure, integral_add_measure hpart1 hpart2, integral_smul_measure,
      ENNReal.toReal_ofReal hw_inf, smul_eq_mul, integral_sum_measure hpart2]
  congr 1
  apply tsum_congr
  intro k
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw k), smul_eq_mul]

/-- Piecewise-linear polygonal interpolant of a continuous convex function on `[0, 1]`
written as an affine function plus a nonnegative combination of `(t - j/n)_+`. -/
private lemma convex_polygonal_approx {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1))
    (hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a b : ℝ) (N : ℕ) (c : Fin N → ℝ) (β : Fin N → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, β i ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |φ t - (a + b * t + ∑ i : Fin N, c i * posPart (t - β i))| ≤ ε := by
  have hunif : UniformContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < 1 / δ := by positivity
    have : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_lt : (1 : ℝ) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hn
    linarith
  let x : ℕ → ℝ := fun k => (k : ℝ) / (n : ℝ)
  let s : ℕ → ℝ := fun k => (n : ℝ) * (φ (x (k + 1)) - φ (x k))
  have hx_mem : ∀ k ≤ n, x k ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hn_pos.le⟩
  have hs_mono : ∀ k : ℕ, k + 2 ≤ n → s k ≤ s (k + 1) := by
    intro k hk
    have hmid : x (k + 1) = (1 / 2 : ℝ) • x k + (1 / 2 : ℝ) • x (k + 2) := by
      simp only [x, smul_eq_mul]; push_cast; field_simp [hn_pos.ne']; ring
    have hcv := hconv.2 (hx_mem k (by omega)) (hx_mem (k + 2) hk)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← hmid] at hcv
    simp only [smul_eq_mul] at hcv
    dsimp only [s]
    nlinarith
  let N := n - 1
  let c : Fin N → ℝ := fun j => s (j.val + 1) - s j.val
  let β : Fin N → ℝ := fun j => x (j.val + 1)
  refine ⟨φ 0, s 0, N, c, β, ?_, ?_, ?_⟩
  · intro j; dsimp only [c]; linarith [hs_mono j.val (by omega)]
  · intro j
    refine ⟨by dsimp only [β, x]; positivity, ?_⟩
    dsimp only [β, x]
    rw [div_lt_one hn_pos]
    exact_mod_cast (show j.val + 1 < n by omega)
  · intro t ht
    let g : ℝ → ℝ := fun u => φ 0 + s 0 * u + ∑ j : Fin N, c j * posPart (u - β j)
    have hg_cell : ∀ m : ℕ, m < n → ∀ u : ℝ, x m ≤ u → u ≤ x (m + 1) →
        g u = φ (x m) + s m * (u - x m) := by
      intro m hm u hu1 hu2
      have hsum_split : ∑ j : Fin N, c j * posPart (u - β j) =
          ∑ j ∈ Finset.range m, (s (j + 1) - s j) * (u - x (j + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (s (j + 1) - s j) * posPart (u - x (j + 1))) N]
        have hmN : m ≤ N := by omega
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive
          (f := fun j : ℕ => (s (j + 1) - s j) * posPart (u - x (j + 1))) (Nat.zero_le m) hmN]
        have htail : ∑ j ∈ Finset.Ico m N, (s (j + 1) - s j) * posPart (u - x (j + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hxm : x (m + 1) ≤ x (j + 1) := by
            dsimp only [x]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m + 1 ≤ j + 1)) hn_pos.le
          rw [posPart, max_eq_right (by linarith), mul_zero]
        rw [htail, add_zero, ← Finset.range_eq_Ico]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hxj : x (j + 1) ≤ x m := by
          dsimp only [x]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ m)) hn_pos.le
        rw [posPart, max_eq_left (by linarith)]
      have htelescope : ∀ k : ℕ,
          φ 0 + s 0 * u + ∑ j ∈ Finset.range k, (s (j + 1) - s j) * (u - x (j + 1)) =
            φ (x k) + s k * (u - x k) := by
        intro k
        induction k with
        | zero => simp [x]
        | succ k ihk =>
          rw [Finset.sum_range_succ, ← add_assoc, ihk]
          have hstep : φ (x (k + 1)) - φ (x k) = s k * (x (k + 1) - x k) := by
            dsimp only [s, x]; push_cast; field_simp [hn_pos.ne']; ring
          linarith
      dsimp only [g]
      rw [hsum_split]
      exact htelescope m
    have hex_m : ∃ m : ℕ, m < n ∧ x m ≤ t ∧ t ≤ x (m + 1) := by
      by_cases ht1 : t = 1
      · refine ⟨n - 1, by omega, ?_, ?_⟩
        · dsimp only [x]; rw [ht1, div_le_one hn_pos]; exact_mod_cast (by omega : n - 1 ≤ n)
        · dsimp only [x]; rw [ht1, show n - 1 + 1 = n by omega, div_self hn_pos.ne']
      · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
        let m := Nat.floor ((n : ℝ) * t)
        have hm_lt : m < n := by
          rw [Nat.floor_lt (by nlinarith [ht.1])]
          nlinarith
        refine ⟨m, hm_lt, ?_, ?_⟩
        · dsimp only [x]; rw [div_le_iff₀ hn_pos]; have := Nat.floor_le (show 0 ≤ (n : ℝ) * t by nlinarith [ht.1]); linarith
        · dsimp only [x]; rw [le_div_iff₀ hn_pos]; have := Nat.lt_floor_add_one ((n : ℝ) * t); push_cast; linarith
    rcases hex_m with ⟨m, hm, hxm1, hxm2⟩
    have hg_eq := hg_cell m hm t hxm1 hxm2
    have hlam_lo : 0 ≤ (t - x m) * (n : ℝ) := by nlinarith
    have hlam_hi : (t - x m) * (n : ℝ) ≤ 1 := by
      have hx_diff : x (m + 1) - x m = 1 / (n : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hn_pos.ne']; ring
      have : t - x m ≤ 1 / (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right this hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    have hg_comb : g t = (1 - (t - x m) * (n : ℝ)) * φ (x m) +
        ((t - x m) * (n : ℝ)) * φ (x (m + 1)) := by
      rw [hg_eq]; dsimp only [s]; ring
    have hd1 : |φ t - φ (x m)| < ε / 2 := by
      apply hδ t ht (x m) (hx_mem m (by omega))
      rw [Real.dist_eq, abs_lt]
      have hx_diff : x (m + 1) - x m = 1 / (n : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hn_pos.ne']; ring
      constructor <;> linarith
    have hd2 : |φ t - φ (x (m + 1))| < ε / 2 := by
      apply hδ t ht (x (m + 1)) (hx_mem (m + 1) (by omega))
      rw [Real.dist_eq, abs_lt]
      have hx_diff : x (m + 1) - x m = 1 / (n : ℝ) := by
        dsimp only [x]; push_cast; field_simp [hn_pos.ne']; ring
      constructor <;> linarith
    have hdiff_eq : φ t - g t = (1 - (t - x m) * (n : ℝ)) * (φ t - φ (x m)) +
        ((t - x m) * (n : ℝ)) * (φ t - φ (x (m + 1))) := by
      rw [hg_comb]; ring
    change |φ t - g t| ≤ ε
    rw [hdiff_eq]
    calc |(1 - (t - x m) * (n : ℝ)) * (φ t - φ (x m)) +
          ((t - x m) * (n : ℝ)) * (φ t - φ (x (m + 1)))|
        ≤ |(1 - (t - x m) * (n : ℝ)) * (φ t - φ (x m))| +
          |((t - x m) * (n : ℝ)) * (φ t - φ (x (m + 1)))| := abs_add_le _ _
      _ = (1 - (t - x m) * (n : ℝ)) * |φ t - φ (x m)| +
          ((t - x m) * (n : ℝ)) * |φ t - φ (x (m + 1))| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam_lo]
      _ ≤ (1 - (t - x m) * (n : ℝ)) * (ε / 2) + ((t - x m) * (n : ℝ)) * (ε / 2) := by
        nlinarith [hd1, hd2, hlam_lo, hlam_hi]
      _ = ε / 2 := by ring
      _ ≤ ε := by linarith

/-- **Endpoint parameter rigidity (§12.5).**
At `D = 54^(1/3)`, if `0 < z ≤ a / 2`, `2 * c ≤ D - a`, and `c * z^2 ≥ 1`,
then `a = 2 * D / 3`, `z = D / 3`, `2 * c = z`, and `c * z^2 = 1`. -/
theorem exlw_endpoint_params {a c z : ℝ}
    (hz : 0 < z) (hza : z ≤ a / 2)
    (hca : 2 * c ≤ (54 : ℝ) ^ ((1 : ℝ) / 3) - a)
    (hcz : 1 ≤ c * z ^ 2) :
    let D : ℝ := (54 : ℝ) ^ ((1 : ℝ) / 3)
    a = 2 * D / 3 ∧ z = D / 3 ∧ 2 * c = z ∧ c * z ^ 2 = 1 := by
  intro D
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  have hD3 : D ^ 3 = 54 := by
    dsimp only [D]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_pos : 0 < a := by linarith
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have : c * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg z)
    linarith
  have h1 : c * z ^ 2 ≤ (D - a) * a ^ 2 / 8 := by
    have hz2 : z ^ 2 ≤ (a / 2) ^ 2 := by nlinarith
    have hc2 : c ≤ (D - a) / 2 := by linarith
    have hda : 0 ≤ D - a := by linarith
    nlinarith
  have hid : 4 * D ^ 3 - 27 * (D - a) * a ^ 2 = (3 * a - 2 * D) ^ 2 * (3 * a + D) := by ring
  have h2 : (D - a) * a ^ 2 / 8 ≤ 1 := by
    have hnn : 0 ≤ (3 * a - 2 * D) ^ 2 * (3 * a + D) := by positivity
    linarith [hid, hD3]
  have heq_sq : (3 * a - 2 * D) ^ 2 * (3 * a + D) = 0 := by linarith [hcz, h1, hid, hD3]
  have ha_eq : a = 2 * D / 3 := by
    have h3aD : 3 * a + D ≠ 0 := by linarith
    have hsq0 : (3 * a - 2 * D) ^ 2 = 0 := (mul_eq_zero.mp heq_sq).resolve_right h3aD
    have hlin : 3 * a - 2 * D = 0 := sq_eq_zero_iff.mp hsq0
    linarith
  have hcz_eq : c * z ^ 2 = 1 := le_antisymm (le_trans h1 h2) hcz
  have hprod_eq : c * z ^ 2 = (D - a) * a ^ 2 / 8 := by
    have hval : (D - a) * a ^ 2 / 8 = 1 := by rw [ha_eq]; nlinarith [hD3]
    linarith
  have h2c_eq : 2 * c = D - a := by
    by_contra hne
    have hlt : c < (D - a) / 2 := lt_of_le_of_ne (by linarith) (fun h => hne (by linarith))
    have hz2 : z ^ 2 ≤ (a / 2) ^ 2 := by nlinarith
    have : c * z ^ 2 < (D - a) * a ^ 2 / 8 := by nlinarith [sq_pos_of_pos hz]
    linarith
  have hz_eq : z = a / 2 := by
    by_contra hne
    have hlt : z < a / 2 := lt_of_le_of_ne hza hne
    have hlt2 : z ^ 2 < (a / 2) ^ 2 := by nlinarith
    have : c * z ^ 2 < (D - a) * a ^ 2 / 8 := by nlinarith
    linarith
  refine ⟨ha_eq, by linarith, by linarith, hcz_eq⟩

private lemma Ibeta_nonneg_of_lt_one {β y : ℝ} (hβ : β < 1) (hy : 0 < y) :
    0 ≤ Ibeta β y := by
  rw [Ibeta, ite_eq_right (fun h => absurd hy (not_lt.mpr h))]
  have hr : 0 ≤ y * (1 - β) := mul_nonneg hy.le (by linarith)
  have hfl_nn : 0 ≤ floorIntegral (y * (1 - β)) := by
    rw [floorIntegral, intervalIntegral.integral_of_le hr]
    apply setIntegral_nonneg measurableSet_Ioc
    intro x hx
    have h0 : (0 : ℤ) ≤ Int.floor ((1 + x) / 2) := Int.floor_nonneg.mpr (by linarith [hx.1])
    exact_mod_cast h0
  positivity

/-- **Theorem 12.5 (`exlw:convex`).** -/
theorem exlw_convex (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (w_inf : ℝ) (w : ℕ+ → ℝ)
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)))) :
    Integrable (fun t : ℝ => t⁻¹) μ ∧
    (∫ t, t⁻¹ ∂μ = 2) ∧
    IsProbabilityMeasure (tiltedMeasure μ) ∧
    (∫ t, t ∂(tiltedMeasure μ) = 1 / 2) ∧
    (∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (0 : ℝ) 1) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ →
      ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, φ t ∂(nuMeasure w_inf w)) ∧
    (1 / 2 ≤ ∫ t, t ∂μ) ∧
    (∫ t, t ∂μ ≤ 2 / 3 - (1 / 6) * ∑' k : ℕ+, w k / (k : ℝ) ^ 2) ∧
    (w 1 = 1 → μ = Measure.dirac (1 / 2)) := by
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioc (0 : ℝ) 1 := ae_iff.mpr hsupp
  let ν := nuMeasure w_inf w
  have hν_prob : IsProbabilityMeasure ν := nuMeasure_isProb w_inf w hw_inf hw hw_sum hw_tot
  -- Step 1: Integrability and ∫ t⁻¹ dμ ≤ 2 via Theorem 12.3
  have hle_sq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) ≤ (1 - β) ^ 2 := by
    intro β hβ
    have hterm : ∀ k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) ≤ w k * (1 - β) ^ 2 := fun k =>
      mul_le_mul_of_nonneg_left (Ibeta_le_sq hβ.1 hβ.2 (by positivity)) (hw k)
    have hsum_Ib : Summable (fun k : ℕ+ => w k * Ibeta β (2 * (k : ℝ))) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (Ibeta_nonneg_of_lt_one hβ.2 (by positivity)))
        hterm (hw_sum.mul_right _)
    have htsum_le : ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) ≤ (∑' k : ℕ+, w k) * (1 - β) ^ 2 := by
      rw [← tsum_mul_right]
      exact hsum_Ib.tsum_le_tsum hterm (hw_sum.mul_right _)
    nlinarith [hw_tot]
  have hinv_res := exlw_measure_inv_moment μ hsupp 1 1 zero_lt_one zero_lt_one (by norm_num)
    (fun β hβ => le_trans (hineq β hβ) (by
      simpa using ENNReal.ofReal_le_ofReal (hle_sq β hβ)))
  have hint_inv : Integrable (fun t : ℝ => t⁻¹) μ := hinv_res.1
  have hinv_le : ∫ t, t⁻¹ ∂μ ≤ 2 := by simpa using hinv_res.2
  -- Step 2: Comparison inequality for 0 ≤ β < 1
  have hcomp_β : ∀ β ∈ Set.Ico (0 : ℝ) 1,
      ∫ t, posPart (1 - β / t) ∂μ ≤ 2 * ∫ t, posPart (t - β) ∂ν := by
    intro β hβ
    have hβ' : β ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
    have hpos_meas : Measurable (fun t : ℝ => posPart (1 - β / t)) :=
      (measurable_const.sub (measurable_const.div measurable_id)).max measurable_const
    have hpos_int : Integrable (fun t : ℝ => posPart (1 - β / t)) μ := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hpos_meas.aestronglyMeasurable ?_
      filter_upwards [hae] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by have : 0 ≤ β / t := div_nonneg hβ.1 ht.1.le; linarith) (by norm_num)
    have hboch : ∫ t, posPart (1 - β / t) ∂μ ≤
        w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (f := fun t : ℝ => posPart (1 - β / t))
        (Filter.Eventually.of_forall fun t => le_max_right _ _) hpos_int.aestronglyMeasurable
      rw [h1]
      have hnn : 0 ≤ w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) := by
        apply add_nonneg (by positivity)
        apply tsum_nonneg
        intro k
        exact mul_nonneg (hw k) (Ibeta_nonneg_of_lt_one hβ.2 (by positivity))
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hineq β hβ')
      rwa [ENNReal.toReal_ofReal hnn] at h2
    have hrhs_eq : w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ)) =
        2 * ∫ t, posPart (t - β) ∂ν := by
      have hν_int := integral_nuMeasure_of_bounded hw_inf hw hw_sum
        (f := fun t => posPart (t - β)) (by unfold posPart; fun_prop) (M := 1) (by norm_num)
        (fun t ht => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [ht.2, hβ.1]) (by norm_num))
      rw [hν_int.2, mul_add, ← mul_assoc, mul_comm 2 w_inf, mul_assoc,
          ← sq_sub_eq_uniform hβ.1 hβ.2, ← tsum_mul_left]
      congr 1
      apply tsum_congr
      intro k
      rw [Ibeta_two_mul_nat hβ.1 hβ.2 k]
      ring
    linarith
  have hν_mean : ∫ t, t ∂ν = 1 / 2 := by
    have h1 := integral_nuMeasure_of_bounded hw_inf hw hw_sum (f := fun t : ℝ => t) measurable_id
      (M := 1) (by norm_num) (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2)
    rw [h1.2]
    simp only [midpointNu_mean, tsum_mul_right]
    linarith [hw_tot]
  -- Step 3: Prove ∫ t⁻¹ dμ ≥ 2 via right derivative at β = 0
  have hinv_ge : 2 ≤ ∫ t, t⁻¹ ∂μ := by
    have hβ_lower : ∀ β ∈ Set.Ioo (0 : ℝ) 1,
        2 * ∫ t, min (t / β) 1 ∂ν ≤ ∫ t, t⁻¹ ∂μ := by
      intro β hβ
      have hc := hcomp_β β ⟨hβ.1.le, hβ.2⟩
      have h1 : 1 - β * ∫ t, t⁻¹ ∂μ ≤ ∫ t, posPart (1 - β / t) ∂μ := by
        have hlin : 1 - β * ∫ t, t⁻¹ ∂μ = ∫ t, (1 - β / t) ∂μ := by
          have hsub : (fun t : ℝ => 1 - β / t) = (fun t : ℝ => (1 : ℝ) - β * t⁻¹) := by ext t; ring
          rw [hsub, integral_sub (integrable_const 1) (hint_inv.const_mul β),
              integral_const, smul_eq_mul, integral_const_mul]
          simp
        rw [hlin]
        have hint_lhs : Integrable (fun t : ℝ => 1 - β / t) μ := by
          have hsub : (fun t : ℝ => 1 - β / t) = (fun t : ℝ => (1 : ℝ) - β * t⁻¹) := by ext t; ring
          rw [hsub]; exact (integrable_const 1).sub (hint_inv.const_mul β)
        have hint_rhs : Integrable (fun t : ℝ => posPart (1 - β / t)) μ := by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            (((measurable_const.sub (measurable_const.div measurable_id)).max measurable_const).aestronglyMeasurable)
            ?_
          filter_upwards [hae] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by have : 0 ≤ β / t := div_nonneg hβ.1.le ht.1.le; linarith) (by norm_num)
        exact integral_mono hint_lhs hint_rhs (fun t => le_max_left _ _)
      have h2 : 1 - 2 * ∫ t, posPart (t - β) ∂ν = 2 * β * ∫ t, min (t / β) 1 ∂ν := by
        have hν_t := (integral_nuMeasure_of_bounded hw_inf hw hw_sum (f := fun t : ℝ => t) measurable_id
          (M := 1) (by norm_num) (fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2)).1
        have hν_p := (integral_nuMeasure_of_bounded hw_inf hw hw_sum
          (f := fun t => posPart (t - β)) (by unfold posPart; fun_prop) (M := 1) (by norm_num)
          (fun t ht => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [ht.2, hβ.1]) (by norm_num))).1
        have hdiff : ∫ t, t ∂ν - ∫ t, posPart (t - β) ∂ν = ∫ t, (t - posPart (t - β)) ∂ν :=
          (integral_sub hν_t hν_p).symm
        have heq_fn : (fun t : ℝ => t - posPart (t - β)) = (fun t : ℝ => β * min (t / β) 1) := by
          ext t; rw [posPart]
          by_cases htb : t ≤ β
          · rw [max_eq_right (sub_nonpos.mpr htb), sub_zero, min_eq_left ((div_le_one hβ.1).mpr htb),
                mul_div_cancel₀ _ hβ.1.ne']
          · push Not at htb
            rw [max_eq_left (sub_nonneg.mpr htb.le), min_eq_right ((le_div_iff₀ hβ.1).mpr (by linarith)),
                mul_one]
            ring
        rw [heq_fn, integral_const_mul] at hdiff
        linarith [hν_mean]
      have hmul : β * (2 * ∫ t, min (t / β) 1 ∂ν) ≤ β * ∫ t, t⁻¹ ∂μ := by linarith
      exact le_of_mul_le_mul_left hmul hβ.1
    let fn : ℕ → ℝ → ℝ := fun n t => min (t / (1 / ((n : ℝ) + 2))) 1
    have hν_ne0 : ∀ᵐ t ∂ν, t ≠ 0 := by
      rw [ae_iff]
      have : {a : ℝ | ¬a ≠ 0} = ({0} : Set ℝ) := by ext a; simp
      rw [this]
      exact nuMeasure_zero_singleton w_inf w
    have htend : Filter.Tendsto (fun n : ℕ => ∫ t, fn n t ∂ν) Filter.atTop (nhds (∫ _t, (1 : ℝ) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      · intro n; exact (continuous_id.div_const _ |>.min continuous_const).aestronglyMeasurable
      · exact integrable_const 1
      · intro n
        filter_upwards [ae_iff.mpr (nuMeasure_Icc_compl w_inf w)] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact min_le_right _ _
        · exact le_min (div_nonneg ht.1 (by positivity)) zero_le_one
      · filter_upwards [ae_iff.mpr (nuMeasure_Icc_compl w_inf w), hν_ne0] with t ht hne
        have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hne)
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / t))] with n hn
        have hnt : 1 ≤ ((n : ℝ) + 2) * t := by
          have h1 : 1 / t ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
          have h2 : 1 ≤ (n : ℝ) * t := (div_le_iff₀ htpos).mp h1
          nlinarith
        dsimp only [fn]
        have hdiv : t / (1 / ((n : ℝ) + 2)) = ((n : ℝ) + 2) * t := by
          rw [div_div_eq_mul_div, div_one, mul_comm]
        rw [hdiv, min_eq_right hnt]
    have htend2 : Filter.Tendsto (fun n : ℕ => 2 * ∫ t, fn n t ∂ν) Filter.atTop (nhds 2) := by
      have h1 : ∫ _t, (1 : ℝ) ∂ν = 1 := by simp
      rw [h1] at htend
      simpa using htend.const_mul 2
    exact le_of_tendsto htend2 (Filter.Eventually.of_forall fun n =>
      hβ_lower (1 / ((n : ℝ) + 2)) ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩)
  have hinv_eq : ∫ t, t⁻¹ ∂μ = 2 := le_antisymm hinv_le hinv_ge
  -- Step 4: Tilted measure μ̂ is a probability measure with mean 1/2
  have hμhat_prob : IsProbabilityMeasure (tiltedMeasure μ) := by
    constructor
    rw [tiltedMeasure, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint : ∫⁻ t, ENNReal.ofReal (1 / (2 * t)) ∂μ = ENNReal.ofReal (∫ t, (1 / (2 * t)) ∂μ) := by
      have hint_w : Integrable (fun t : ℝ => 1 / (2 * t)) μ := by
        have : (fun t : ℝ => 1 / (2 * t)) = (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) := by ext t; ring
        rw [this]; exact hint_inv.const_mul (1 / 2)
      have hnn : ∀ᵐ t ∂μ, 0 ≤ 1 / (2 * t) := hae.mono fun t ht => by have := ht.1; positivity
      exact (ofReal_integral_eq_lintegral_ofReal hint_w hnn).symm
    rw [hlint]
    have hval : ∫ t, (1 / (2 * t)) ∂μ = 1 := by
      have : (fun t : ℝ => 1 / (2 * t)) = (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) := by ext t; ring
      rw [this, integral_const_mul, hinv_eq]; norm_num
    rw [hval, ENNReal.ofReal_one]
  have hμhat_supp : tiltedMeasure μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [tiltedMeasure, MeasureTheory.withDensity_apply _ measurableSet_Ioc.compl]
    exact setLIntegral_measure_zero (Set.Ioc (0 : ℝ) 1)ᶜ _ hsupp
  have hμhat_Icc_compl : tiltedMeasure μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.Ioc_subset_Icc_self) hμhat_supp
  have hae_hat_Icc : ∀ᵐ t ∂(tiltedMeasure μ), t ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hμhat_Icc_compl
  have hμhat_int : ∀ (f : ℝ → ℝ), Measurable f →
      (∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) →
      ∫ t, f t ∂(tiltedMeasure μ) = ∫ t, (1 / (2 * t)) * f t ∂μ := by
    intro f _ _
    have hd_meas : Measurable (fun t : ℝ => ENNReal.ofReal (1 / (2 * t))) := by fun_prop
    rw [tiltedMeasure, integral_withDensity_eq_integral_toReal_smul hd_meas]
    · apply integral_congr_ae
      filter_upwards [hae] with t ht
      have := ht.1
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hμhat_mean : ∫ t, t ∂(tiltedMeasure μ) = 1 / 2 := by
    rw [hμhat_int (fun t : ℝ => t) measurable_id ⟨1, zero_le_one, fun t ht => by rw [abs_of_nonneg ht.1]; exact ht.2⟩]
    have hcongr : ∀ᵐ t ∂μ, (1 / (2 * t)) * t = (1 / 2 : ℝ) := by
      filter_upwards [hae] with t ht
      field_simp [ht.1.ne']
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul]
    simp
  -- Step 5: Convex order on [0, 1]
  have hpos_le : ∀ β ∈ Set.Ico (0 : ℝ) 1,
      ∫ t, posPart (t - β) ∂(tiltedMeasure μ) ≤ ∫ t, posPart (t - β) ∂ν := by
    intro β hβ
    have h1 := hcomp_β β hβ
    have h2 : ∫ t, posPart (t - β) ∂(tiltedMeasure μ) = (1 / 2) * ∫ t, posPart (1 - β / t) ∂μ := by
      rw [hμhat_int (fun t => posPart (t - β)) (by unfold posPart; fun_prop)
        ⟨1, zero_le_one, fun t ht => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [ht.2, hβ.1]) (by norm_num)⟩]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      have hpos : 0 < t := ht.1
      rw [posPart, posPart]
      by_cases htb : t ≤ β
      · have h1' : t - β ≤ 0 := by linarith
        have h2' : 1 - β / t ≤ 0 := by rw [sub_nonpos, one_le_div hpos]; exact htb
        rw [max_eq_right h1', max_eq_right h2', mul_zero, mul_zero]
      · push Not at htb
        have h1' : 0 ≤ t - β := by linarith
        have h2' : 0 ≤ 1 - β / t := by rw [sub_nonneg, div_le_one hpos]; exact htb.le
        rw [max_eq_left h1', max_eq_left h2']
        field_simp [hpos.ne']
    linarith
  have hconv_order : ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc (0 : ℝ) 1) →
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ → ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, φ t ∂ν := by
    intro φ hcont hconv
    suffices hε : ∀ ε : ℝ, 0 < ε → ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, φ t ∂ν + 2 * ε by
      by_contra hlt; push Not at hlt
      have := hε ((∫ t, φ t ∂(tiltedMeasure μ) - ∫ t, φ t ∂ν) / 4) (by linarith)
      linarith
    intro ε hε
    obtain ⟨a, b, N, c, β, hc_nn, hβ_mem, happrox⟩ := convex_polygonal_approx hcont hconv hε
    let g : ℝ → ℝ := fun t => a + b * t + ∑ i : Fin N, c i * posPart (t - β i)
    have hg_cont : Continuous g := by dsimp only [g, posPart]; fun_prop
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hφ_int_on : ∀ (m : Measure ℝ), IsProbabilityMeasure m → m (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
        Integrable φ m := by
      intro m _ hm
      have hres : m.restrict (Set.Icc (0 : ℝ) 1) = m := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hm)
      have hmeas : AEStronglyMeasurable φ m := by
        rw [← hres]
        exact hcont.aestronglyMeasurable measurableSet_Icc
      refine Integrable.mono' (integrable_const (max Mφ 0)) hmeas ?_
      filter_upwards [ae_iff.mpr hm] with t ht
      exact le_trans (hMφ t ht) (le_max_left _ _)
    have hg_int_on : ∀ (m : Measure ℝ), IsProbabilityMeasure m → m (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
        Integrable g m := by
      intro m _ hm
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      refine Integrable.mono' (integrable_const (max Mg 0)) hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hm] with t ht
      exact le_trans (hMg t ht) (le_max_left _ _)
    have hφ_int_hat := hφ_int_on (tiltedMeasure μ) hμhat_prob hμhat_Icc_compl
    have hφ_int_ν := hφ_int_on ν hν_prob (nuMeasure_Icc_compl w_inf w)
    have hg_int_hat := hg_int_on (tiltedMeasure μ) hμhat_prob hμhat_Icc_compl
    have hg_int_ν := hg_int_on ν hν_prob (nuMeasure_Icc_compl w_inf w)
    have hg_le : ∫ t, g t ∂(tiltedMeasure μ) ≤ ∫ t, g t ∂ν := by
      have hint_term : ∀ (m : Measure ℝ), IsProbabilityMeasure m → m (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
          ∫ t, g t ∂m = a + b * ∫ t, t ∂m + ∑ i : Fin N, c i * ∫ t, posPart (t - β i) ∂m := by
        intro m _ hm
        have ht_int : Integrable (fun t : ℝ => t) m := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hm] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
        have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
            Integrable (fun t : ℝ => c i * posPart (t - β i)) m := by
          intro i _
          refine (Integrable.mono' (integrable_const (1 : ℝ))
            (by unfold posPart; fun_prop : Continuous fun t : ℝ => posPart (t - β i)).aestronglyMeasurable ?_).const_mul (c i)
          filter_upwards [ae_iff.mpr hm] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [ht.2, (hβ_mem i).1]) (by norm_num)
        have hsum_int_all : Integrable (fun t : ℝ => ∑ i : Fin N, c i * posPart (t - β i)) m ∧
            ∫ t, (∑ i : Fin N, c i * posPart (t - β i)) ∂m =
              ∑ i : Fin N, ∫ t, c i * posPart (t - β i) ∂m := by
          have haux : ∀ s : Finset (Fin N),
              Integrable (fun t : ℝ => ∑ i ∈ s, c i * posPart (t - β i)) m ∧
              ∫ t, (∑ i ∈ s, c i * posPart (t - β i)) ∂m =
                ∑ i ∈ s, ∫ t, c i * posPart (t - β i) ∂m := by
            intro s
            induction s using Finset.induction with
            | empty =>
              exact ⟨by simp [integrable_zero], by simp⟩
            | insert i s' his ihs =>
              have hfun : (fun t : ℝ => ∑ j ∈ insert i s', c j * posPart (t - β j)) =
                  fun t => c i * posPart (t - β i) + ∑ j ∈ s', c j * posPart (t - β j) := by
                ext t; exact Finset.sum_insert his
              rw [hfun]
              refine ⟨(hsum_int i (Finset.mem_univ i)).add ihs.1, ?_⟩
              rw [integral_add (hsum_int i (Finset.mem_univ i)) ihs.1, ihs.2,
                  Finset.sum_insert his]
          exact haux Finset.univ
        have hlin_int : Integrable (fun t : ℝ => a + b * t) m :=
          (integrable_const a).add (ht_int.const_mul b)
        dsimp only [g]
        rw [integral_add hlin_int hsum_int_all.1,
            integral_add (integrable_const a) (ht_int.const_mul b),
            integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
            integral_const_mul, hsum_int_all.2]
        congr 1
        apply Finset.sum_congr rfl
        intro i _; rw [integral_const_mul]
      rw [hint_term (tiltedMeasure μ) hμhat_prob hμhat_Icc_compl,
          hint_term ν hν_prob (nuMeasure_Icc_compl w_inf w), hμhat_mean, hν_mean]
      have hsum_le : ∑ i : Fin N, c i * ∫ t, posPart (t - β i) ∂(tiltedMeasure μ) ≤
          ∑ i : Fin N, c i * ∫ t, posPart (t - β i) ∂ν :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpos_le (β i) (hβ_mem i)) (hc_nn i)
      linarith
    have h1 : ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, g t ∂(tiltedMeasure μ) + ε := by
      have hle : ∫ t, φ t ∂(tiltedMeasure μ) ≤ ∫ t, (g t + ε) ∂(tiltedMeasure μ) := by
        apply integral_mono_ae hφ_int_hat (hg_int_hat.add (integrable_const ε))
        filter_upwards [hae_hat_Icc] with t ht
        have hbd := (abs_le.mp (happrox t ht)).2
        change φ t - g t ≤ ε at hbd
        change φ t ≤ g t + ε
        linarith
      rw [integral_add hg_int_hat (integrable_const ε), integral_const, smul_eq_mul,
          Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hle
      exact hle
    have h2 : ∫ t, g t ∂ν ≤ ∫ t, φ t ∂ν + ε := by
      have hle : ∫ t, g t ∂ν ≤ ∫ t, (φ t + ε) ∂ν := by
        apply integral_mono_ae hg_int_ν (hφ_int_ν.add (integrable_const ε))
        filter_upwards [ae_iff.mpr (nuMeasure_Icc_compl w_inf w)] with t ht
        have hbd := (abs_le.mp (happrox t ht)).1
        change -ε ≤ φ t - g t at hbd
        change g t ≤ φ t + ε
        linarith
      rw [integral_add hφ_int_ν (integrable_const ε), integral_const, smul_eq_mul,
          Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hle
      exact hle
    linarith
  -- Step 6: Moment bounds
  have hsq_μhat : ∫ t, t ^ 2 ∂(tiltedMeasure μ) = (1 / 2) * ∫ t, t ∂μ := by
    rw [hμhat_int (fun t => t ^ 2) (by fun_prop)
      ⟨1, zero_le_one, fun t ht => by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]⟩]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    field_simp [ht.1.ne']
  have hμhat_t2 : Integrable (fun t : ℝ => t ^ 2) (tiltedMeasure μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (continuous_pow 2).aestronglyMeasurable ?_
    filter_upwards [hae_hat_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  have hμhat_t1 : Integrable (fun t : ℝ => t) (tiltedMeasure μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable ?_
    filter_upwards [hae_hat_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  have hexp_var : ∫ t, (t - 1 / 2) ^ 2 ∂(tiltedMeasure μ) =
      ∫ t, t ^ 2 ∂(tiltedMeasure μ) - 1 / 4 := by
    have hfn : (fun t : ℝ => (t - 1 / 2) ^ 2) = fun t => (t ^ 2 - t) + 1 / 4 := by ext t; ring
    have hsub_int : Integrable (fun t : ℝ => t ^ 2 - t) (tiltedMeasure μ) := hμhat_t2.sub hμhat_t1
    rw [hfn, integral_add hsub_int (integrable_const (1 / 4)),
        integral_sub hμhat_t2 hμhat_t1, integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul, hμhat_mean]
    ring
  have hlow : 1 / 2 ≤ ∫ t, t ∂μ := by
    have hvar : 0 ≤ ∫ t, (t - 1 / 2) ^ 2 ∂(tiltedMeasure μ) := integral_nonneg fun _ => sq_nonneg _
    linarith [hexp_var, hsq_μhat]
  have hν_sq : ∫ t, t ^ 2 ∂ν = 1 / 3 - (1 / 12) * ∑' k : ℕ+, w k / (k : ℝ) ^ 2 := by
    have h1 := integral_nuMeasure_of_bounded hw_inf hw hw_sum (f := fun t => t ^ 2) (by fun_prop)
      (M := 1) (by norm_num) (fun t ht => by rw [abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2])
    rw [h1.2, midpointNu_sq 0]
    simp only [↓reduceIte]
    have hsum_k : ∑' k : ℕ+, w k * ∫ t, t ^ 2 ∂(midpointNu k.val) =
        (∑' k : ℕ+, w k) * (1 / 3) - (1 / 12) * ∑' k : ℕ+, w k / (k : ℝ) ^ 2 := by
      have hfn : (fun k : ℕ+ => w k * ∫ t, t ^ 2 ∂(midpointNu k.val)) =
          fun k : ℕ+ => w k * (1 / 3) - (1 / 12) * (w k / (k : ℝ) ^ 2) := by
        ext k
        rw [midpointNu_sq k.val, ite_eq_right (fun h => absurd h k.ne_zero)]
        ring
      have hs1 : Summable (fun k : ℕ+ => w k * (1 / 3)) := hw_sum.mul_right (1 / 3)
      have hs2 : Summable (fun k : ℕ+ => (1 / 12) * (w k / (k : ℝ) ^ 2)) := by
        refine (Summable.of_nonneg_of_le (fun k => div_nonneg (hw k) (sq_nonneg _)) (fun k => ?_) hw_sum).mul_left (1 / 12)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
          nlinarith
        exact div_le_self (hw k) hk1
      rw [hfn, hs1.tsum_sub hs2, tsum_mul_right, tsum_mul_left]
    rw [hsum_k]
    linarith [hw_tot]
  have hhigh : ∫ t, t ∂μ ≤ 2 / 3 - (1 / 6) * ∑' k : ℕ+, w k / (k : ℝ) ^ 2 := by
    have hco := hconv_order (fun t => t ^ 2) (continuous_pow 2).continuousOn (convexOn_pow 2 |>.subset
      (fun t ht => ht.1) (convex_Icc 0 1))
    linarith [hco, hsq_μhat, hν_sq]
  -- Step 7: Uniqueness when w 1 = 1
  have huniq : w 1 = 1 → μ = Measure.dirac (1 / 2) := by
    intro hw1
    have hw_zero : ∀ k : ℕ+, k ≠ 1 → w k = 0 := by
      intro k hk
      have hle_sum : w 1 + w k ≤ ∑' j : ℕ+, w j := by
        have h1 := hw_sum.sum_le_tsum ({1, k} : Finset ℕ+) (fun j _ => hw j)
        rwa [Finset.sum_pair hk.symm] at h1
      linarith [hw k, hw_inf, hw_tot]
    have htsum_eq : ∑' k : ℕ+, w k / (k : ℝ) ^ 2 = 1 := by
      rw [tsum_eq_single (1 : ℕ+)]
      · simp [hw1]
      · intro k hk; simp [hw_zero k hk]
    rw [htsum_eq] at hhigh
    have hmean_μ : ∫ t, t ∂μ = 1 / 2 := by linarith
    have hvar0 : ∫ t, (t - 1 / 2) ^ 2 ∂(tiltedMeasure μ) = 0 := by linarith [hexp_var, hsq_μhat, hmean_μ]
    have hae_half_hat : ∀ᵐ t ∂(tiltedMeasure μ), t = 1 / 2 := by
      have hint_var : Integrable (fun t : ℝ => (t - 1 / 2) ^ 2) (tiltedMeasure μ) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (by fun_prop : Continuous fun t : ℝ => (t - 1 / 2) ^ 2).aestronglyMeasurable ?_
        filter_upwards [hae_hat_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [ht.1, ht.2]
      have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_var).mp hvar0
      filter_upwards [h0] with t ht
      have := sq_eq_zero_iff.mp ht
      linarith
    have hae_half : ∀ᵐ t ∂μ, t = 1 / 2 := by
      have hzero_set : tiltedMeasure μ {t : ℝ | t ≠ 1 / 2} = 0 := ae_iff.mp hae_half_hat
      have hset_eq : ({t : ℝ | t ≠ 1 / 2} : Set ℝ) = ({(1 / 2 : ℝ)}ᶜ) := by ext t; simp
      rw [tiltedMeasure, hset_eq, MeasureTheory.withDensity_apply _ (measurableSet_singleton (1 / 2)).compl] at hzero_set
      have hlint0 := (lintegral_eq_zero_iff (by fun_prop)).mp hzero_set
      rw [ae_iff]
      have hcompl : μ ({t : ℝ | t ≠ 1 / 2} ∩ Set.Ioc (0 : ℝ) 1) = 0 := by
        have hae_restrict : ∀ᵐ t ∂(μ.restrict ({(1 / 2 : ℝ)}ᶜ)), ENNReal.ofReal (1 / (2 * t)) = 0 := hlint0
        rw [ae_restrict_iff' (measurableSet_singleton (1 / 2)).compl] at hae_restrict
        have hsub2 : {t : ℝ | t ≠ 1 / 2} ∩ Set.Ioc (0 : ℝ) 1 ⊆
            {t : ℝ | ¬(t ∈ ({(1 / 2 : ℝ)}ᶜ : Set ℝ) → ENNReal.ofReal (1 / (2 * t)) = 0)} := by
          rintro t ⟨hne, hmem⟩ himp
          have h0' := himp hne
          rw [ENNReal.ofReal_eq_zero] at h0'
          have : 0 < 1 / (2 * t) := by have := hmem.1; positivity
          linarith
        exact measure_mono_null hsub2 (ae_iff.mp hae_restrict)
      have hunion : {t : ℝ | t ≠ 1 / 2} ⊆ (Set.Ioc (0 : ℝ) 1)ᶜ ∪ ({t : ℝ | t ≠ 1 / 2} ∩ Set.Ioc (0 : ℝ) 1) := by
        intro t ht
        by_cases hmem : t ∈ Set.Ioc (0 : ℝ) 1
        · exact Or.inr ⟨ht, hmem⟩
        · exact Or.inl hmem
      exact measure_mono_null hunion (measure_union_null hsupp hcompl)
    ext s hs
    have hzero_ne : μ {t : ℝ | t ≠ 1 / 2} = 0 := ae_iff.mp hae_half
    by_cases hmem : (1 / 2 : ℝ) ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem, Pi.one_apply]
      have hs_compl : μ sᶜ = 0 :=
        measure_mono_null (show sᶜ ⊆ {t : ℝ | t ≠ 1 / 2} from fun t ht hhalf => ht (hhalf ▸ hmem)) hzero_ne
      have hadd := measure_add_measure_compl hs (μ := μ)
      rw [hs_compl, add_zero, measure_univ] at hadd
      exact hadd
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      exact measure_mono_null (show s ⊆ {t : ℝ | t ≠ 1 / 2} from fun t ht hhalf => hmem (hhalf ▸ ht)) hzero_ne
  exact ⟨hint_inv, hinv_eq, hμhat_prob, hμhat_mean, hconv_order, hlow, hhigh, huniq⟩

private lemma Sbeta_bounds {w_inf : ℝ} {w : ℕ+ → ℝ}
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Sbeta w β ∧ Sbeta w β ≤ β ^ 2 ∧ Sbeta w β ≤ (1 - β) ^ 2 := by
  have hdist_le_self : ∀ k : ℕ+, distToInt ((k : ℝ) * β) ≤ (k : ℝ) * β := fun k => by
    calc distToInt ((k : ℝ) * β) ≤ |(k : ℝ) * β - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = (k : ℝ) * β := by simp [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hβ.1.le)]
  have hdist_le_comp : ∀ k : ℕ+, distToInt ((k : ℝ) * β) ≤ (k : ℝ) * (1 - β) := fun k => by
    have h1 : (k : ℝ) * (1 - β) = ((k.val : ℤ) : ℝ) - (k : ℝ) * β := by push_cast; ring
    rw [← distToInt_sub_int k.val ((k : ℝ) * β), ← h1]
    calc distToInt ((k : ℝ) * (1 - β)) ≤ |(k : ℝ) * (1 - β) - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = (k : ℝ) * (1 - β) := by
        rw [Int.cast_zero, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [hβ.2]))]
  have hterm_le1 : ∀ k : ℕ+, w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 ≤ w k * β ^ 2 := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
    have h1 : (distToInt ((k : ℝ) * β)) ^ 2 ≤ ((k : ℝ) * β) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hdist_le_self k) 2
    rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
    nlinarith [hw k]
  have hterm_le2 : ∀ k : ℕ+, w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 ≤ w k * (1 - β) ^ 2 := by
    intro k
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
    have h1 : (distToInt ((k : ℝ) * β)) ^ 2 ≤ ((k : ℝ) * (1 - β)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hdist_le_comp k) 2
    rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
    nlinarith [hw k]
  have hsum_S : Summable (fun k : ℕ+ => w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (mul_nonneg (hw k) (sq_nonneg _)) (sq_nonneg _))
      hterm_le1 (hw_sum.mul_right _)
  have hw_tsum_le : ∑' k : ℕ+, w k ≤ 1 := by linarith [hw_inf, hw_tot]
  refine ⟨tsum_nonneg fun k => div_nonneg (mul_nonneg (hw k) (sq_nonneg _)) (sq_nonneg _), ?_, ?_⟩
  · calc Sbeta w β ≤ ∑' k : ℕ+, w k * β ^ 2 := hsum_S.tsum_le_tsum hterm_le1 (hw_sum.mul_right _)
      _ = (∑' k : ℕ+, w k) * β ^ 2 := tsum_mul_right
      _ ≤ 1 * β ^ 2 := mul_le_mul_of_nonneg_right hw_tsum_le (sq_nonneg β)
      _ = β ^ 2 := one_mul _
  · calc Sbeta w β ≤ ∑' k : ℕ+, w k * (1 - β) ^ 2 := hsum_S.tsum_le_tsum hterm_le2 (hw_sum.mul_right _)
      _ = (∑' k : ℕ+, w k) * (1 - β) ^ 2 := tsum_mul_right
      _ ≤ 1 * (1 - β) ^ 2 := mul_le_mul_of_nonneg_right hw_tsum_le (sq_nonneg _)
      _ = (1 - β) ^ 2 := one_mul _

private lemma layer_cake_min (m : Measure ℝ) [IsProbabilityMeasure m]
    (hsupp : m (Set.Ioc (0 : ℝ) 1)ᶜ = 0) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t, min t β ∂m = ∫ r in (0 : ℝ)..β, (m (Set.Ioc r 1)).toReal := by
  rw [intervalIntegral.integral_of_le hβ.1.le]
  have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      min t β = ∫ r in Set.Ioc (0 : ℝ) β, Set.indicator {r : ℝ | r < t} (fun _ => (1 : ℝ)) r := by
    intro t ht
    have hset : Set.Ioc (0 : ℝ) β ∩ {r : ℝ | r < t} = Set.Ioo (0 : ℝ) (min t β) ∪
        (if β < t then {β} else ∅) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_Ioo, lt_min_iff]
      by_cases hbt : β < t
      · rw [if_pos hbt]
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hr0, hrβ⟩, hrt⟩
          by_cases hre : r = β
          · exact Or.inr hre
          · exact Or.inl ⟨hr0, hrt, lt_of_le_of_ne hrβ hre⟩
        · rintro (⟨hr0, hrt, hrβ⟩ | rfl)
          · exact ⟨⟨hr0, hrβ.le⟩, hrt⟩
          · exact ⟨⟨hβ.1, le_rfl⟩, hbt⟩
      · rw [if_neg hbt]
        simp only [Set.mem_empty_iff_false, or_false]
        constructor
        · rintro ⟨⟨hr0, hrβ⟩, hrt⟩; exact ⟨hr0, hrt, lt_of_lt_of_le hrt (not_lt.mp hbt)⟩
        · rintro ⟨hr0, hrt, hrβ⟩; exact ⟨⟨hr0, hrβ.le⟩, hrt⟩
    have hmeas_lt : MeasurableSet {r : ℝ | r < t} := measurableSet_lt measurable_id measurable_const
    rw [setIntegral_indicator hmeas_lt,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, hset]
    have hvol : volume (Set.Ioo (0 : ℝ) (min t β) ∪ (if β < t then {β} else ∅)) =
        ENNReal.ofReal (min t β) := by
      by_cases hbt : β < t
      · rw [if_pos hbt]
        have hu : volume (Set.Ioo (0 : ℝ) (min t β) ∪ {β}) = volume (Set.Ioo (0 : ℝ) (min t β)) :=
          le_antisymm
            (le_trans (measure_union_le _ _) (by rw [measure_singleton, add_zero]))
            (measure_mono Set.subset_union_left)
        rw [hu, Real.volume_Ioo, sub_zero]
      · rw [if_neg hbt, Set.union_empty, Real.volume_Ioo, sub_zero]
    rw [hvol, ENNReal.toReal_ofReal (le_min ht.1.le hβ.1.le)]
  have hLHS : ∫ t, min t β ∂m =
      ∫ t, (∫ r in Set.Ioc (0 : ℝ) β,
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ => (1 : ℝ)) (r, t)) ∂m := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr hsupp] with t ht
    exact h1 t ht
  rw [hLHS, integral_integral_swap]
  · apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards with r _
    have hae_eq : ∀ᵐ t ∂m,
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ => (1 : ℝ)) (r, t) =
        Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ)) t := by
      filter_upwards [ae_iff.mpr hsupp] with t ht
      by_cases hrt : r < t
      · simp [Set.indicator, hrt, ht.2]
      · simp [Set.indicator, hrt]
    rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioc,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  · have hmeas : Measurable (Function.uncurry fun (t r : ℝ) =>
        Set.indicator {p : ℝ × ℝ | p.1 < p.2} (fun _ => (1 : ℝ)) (r, t)) :=
      (measurable_const.indicator (measurableSet_lt measurable_fst measurable_snd)).comp
        (measurable_snd.prodMk measurable_fst)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards with p
    change ‖Set.indicator {q : ℝ × ℝ | q.1 < q.2} (fun _ => (1 : ℝ)) (p.2, p.1)‖ ≤ 1
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs <;> norm_num

private lemma integral_min_one_chord {C β : ℝ} (hC : 1 ≤ C) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ r in (0 : ℝ)..β, min 1 (C * (1 - r)) =
      β - (posPart (1 - C * (1 - β))) ^ 2 / (2 * C) := by
  have hCpos : 0 < C := by linarith
  by_cases hcase : 1 ≤ C * (1 - β)
  · rw [posPart, max_eq_right (by linarith), zero_pow (by norm_num), zero_div, sub_zero]
    have hc : Set.EqOn (fun r : ℝ => min 1 (C * (1 - r))) (fun _ => (1 : ℝ)) (Set.uIcc 0 β) := by
      intro r hr
      rw [Set.uIcc_of_le hβ.1.le] at hr
      exact min_eq_left (by nlinarith [hr.2])
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · push Not at hcase
    set r0 : ℝ := 1 - 1 / C with hr0_def
    have hr0_ge : 0 ≤ r0 := by rw [hr0_def, sub_nonneg, div_le_one hCpos]; exact hC
    have hr0_le : r0 ≤ β := by
      have : 1 - β < 1 / C := (lt_div_iff₀' hCpos).mpr hcase
      linarith
    have hint1 : IntervalIntegrable (fun r : ℝ => min 1 (C * (1 - r))) volume 0 r0 :=
      (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun r : ℝ => min 1 (C * (1 - r))) volume r0 β :=
      (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hI1 : ∫ r in (0 : ℝ)..r0, min 1 (C * (1 - r)) = r0 := by
      have hc : Set.EqOn (fun r : ℝ => min 1 (C * (1 - r))) (fun _ => (1 : ℝ)) (Set.uIcc 0 r0) := by
        intro r hr
        rw [Set.uIcc_of_le hr0_ge] at hr
        apply min_eq_left
        have : 1 / C ≤ 1 - r := by linarith [hr.2]
        have := mul_le_mul_of_nonneg_left this hCpos.le
        rwa [mul_one_div_cancel hCpos.ne'] at this
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hI2 : ∫ r in r0..β, min 1 (C * (1 - r)) = C * ((β - r0) - (β ^ 2 - r0 ^ 2) / 2) := by
      have hc : Set.EqOn (fun r : ℝ => min 1 (C * (1 - r))) (fun r => C * (1 - r)) (Set.uIcc r0 β) := by
        intro r hr
        rw [Set.uIcc_of_le hr0_le] at hr
        apply min_eq_right
        have : 1 - r ≤ 1 / C := by linarith [hr.1]
        have := mul_le_mul_of_nonneg_left this hCpos.le
        rwa [mul_one_div_cancel hCpos.ne'] at this
      have hint_id : IntervalIntegrable (fun r : ℝ => r) volume r0 β :=
        continuous_id.intervalIntegrable r0 β
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const hint_id,
          intervalIntegral.integral_const, integral_id, smul_eq_mul]
      ring
    rw [hI1, hI2, posPart, max_eq_left (by linarith), hr0_def]
    field_simp [hCpos.ne']
    ring

private lemma quad_solve_gain {C β S : ℝ} (hC : 1 ≤ C) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hS1 : S ≤ β ^ 2)
    (hquad : (1 - β) * C + Real.sqrt (β ^ 2 - S) * Real.sqrt C ≥ 1) :
    4 / (Real.sqrt (β ^ 2 - S) + Real.sqrt ((2 - β) ^ 2 - S)) ^ 2 ≤ C := by
  set A := Real.sqrt (β ^ 2 - S)
  set B := Real.sqrt ((2 - β) ^ 2 - S)
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by nlinarith [hβ.1, hβ.2, hS1])
  have hBA_diff : B ^ 2 - A ^ 2 = 4 * (1 - β) := by
    rw [Real.sq_sqrt (by nlinarith [hβ.1, hβ.2, hS1]), Real.sq_sqrt (by linarith)]
    ring
  have hsum_pos : 0 < A + B := by linarith
  have hroot : (1 - β) * (2 / (A + B)) ^ 2 + A * (2 / (A + B)) = 1 := by
    field_simp [hsum_pos.ne']
    nlinarith [hBA_diff]
  have hu_ge : 2 / (A + B) ≤ Real.sqrt C := by
    by_contra hlt; push Not at hlt
    have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt (by linarith)
    have h1β : 0 < 1 - β := by linarith [hβ.2]
    have hsq_lt : Real.sqrt C ^ 2 < (2 / (A + B)) ^ 2 := by
      have hu_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
      nlinarith
    have hlin_le : A * Real.sqrt C ≤ A * (2 / (A + B)) :=
      mul_le_mul_of_nonneg_left hlt.le hA_nn
    have hstrict : (1 - β) * Real.sqrt C ^ 2 + A * Real.sqrt C <
        (1 - β) * (2 / (A + B)) ^ 2 + A * (2 / (A + B)) := by nlinarith
    rw [hsq, hroot] at hstrict
    linarith
  have hsq_final : (2 / (A + B)) ^ 2 ≤ C := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / (A + B)) hu_ge 2
    rwa [Real.sq_sqrt (by linarith : 0 ≤ C)] at h1
  simpa only [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq_final

/-- **Corollary 12.6 (`exlw:gain`).** -/
theorem exlw_gain (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (w_inf : ℝ) (w : ℕ+ → ℝ)
    (hw_inf : 0 ≤ w_inf) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : Summable w) (hw_tot : w_inf + ∑' k : ℕ+, w k = 1)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (w_inf * (1 - β) ^ 2 + ∑' k : ℕ+, w k * Ibeta β (2 * (k : ℝ))))
    (C : ℝ)
    (hchord : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (tiltedMeasure μ (Set.Ioc r 1)).toReal ≤ min 1 (C * (1 - r))) :
    let gain (β : ℝ) : ℝ :=
      4 / (Real.sqrt (β ^ 2 - Sbeta w β) + Real.sqrt ((2 - β) ^ 2 - Sbeta w β)) ^ 2
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, gain β ≤ C) ∧
    (∀ β ∈ Set.Ioo (0 : ℝ) 1, gain β ≤ 2) ∧
    ((∃ k : ℕ+, 0 < w k) → ∃ β ∈ Set.Ioo (0 : ℝ) 1, 1 < gain β) ∧
    (w 1 = 1 → gain (1 / 2) = 2) := by
  intro gain
  have hcv := exlw_convex μ hsupp w_inf w hw_inf hw hw_sum hw_tot hineq
  haveI hμhat_prob : IsProbabilityMeasure (tiltedMeasure μ) := hcv.2.2.1
  have hμhat_mean : ∫ t, t ∂(tiltedMeasure μ) = 1 / 2 := hcv.2.2.2.1
  have hconv_order := hcv.2.2.2.2.1
  have hμhat_supp : tiltedMeasure μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [tiltedMeasure, MeasureTheory.withDensity_apply _ measurableSet_Ioc.compl]
    exact setLIntegral_measure_zero (Set.Ioc (0 : ℝ) 1)ᶜ _ hsupp
  have hC_ge_one : 1 ≤ C := by
    by_contra hlt; push Not at hlt
    have htend_meas : Filter.Tendsto
        (fun n : ℕ => (tiltedMeasure μ (Set.Ioc (1 / ((n : ℝ) + 2)) 1)).toReal)
        Filter.atTop (nhds 1) := by
      have hunion : (⋃ n : ℕ, Set.Ioc (1 / ((n : ℝ) + 2)) 1) = Set.Ioc (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
        · rintro ⟨ht0, ht1⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (1 / t)
          refine ⟨n, ?_, ht1⟩
          rw [div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ ht0).mp hn
          nlinarith
      have hmono : Monotone (fun n : ℕ => Set.Ioc (1 / ((n : ℝ) + 2)) 1) := by
        intro a b hab t ht
        refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := tiltedMeasure μ) hmono
      rw [hunion] at ht
      have hfull : tiltedMeasure μ (Set.Ioc (0 : ℝ) 1) = 1 := by
        have hadd := measure_add_measure_compl (s := Set.Ioc (0 : ℝ) 1)
          measurableSet_Ioc (μ := tiltedMeasure μ)
        rw [hμhat_supp, add_zero, measure_univ] at hadd
        exact hadd
      rw [hfull] at ht
      have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
      rw [ENNReal.toReal_one] at hcomp
      exact hcomp
    have hle_C : ∀ n : ℕ, (tiltedMeasure μ (Set.Ioc (1 / ((n : ℝ) + 2)) 1)).toReal ≤ max C 0 := by
      intro n
      have h1 := hchord (1 / ((n : ℝ) + 2)) ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
      have h2 : min 1 (C * (1 - 1 / ((n : ℝ) + 2))) ≤ C * (1 - 1 / ((n : ℝ) + 2)) := min_le_right _ _
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hf1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have hf2 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by linarith
      by_cases hC0 : C ≤ 0
      · have : C * (1 - 1 / ((n : ℝ) + 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hf1
        exact le_trans (le_trans h1 (le_trans h2 this)) (le_max_right C 0)
      · push Not at hC0
        have : C * (1 - 1 / ((n : ℝ) + 2)) ≤ C := by nlinarith
        exact le_trans (le_trans h1 (le_trans h2 this)) (le_max_left C 0)
    have h1_le := le_of_tendsto htend_meas (Filter.Eventually.of_forall hle_C)
    have : max C 0 < 1 := max_lt hlt zero_lt_one
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: gain β ≤ C
    intro β hβ
    have hSb := Sbeta_bounds hw_inf hw hw_sum hw_tot hβ
    have hlayer := layer_cake_min (tiltedMeasure μ) hμhat_supp hβ
    have hupper_int := integral_min_one_chord hC_ge_one hβ
    have hle_top : ∫ t, min t β ∂(tiltedMeasure μ) ≤ β - (posPart (1 - C * (1 - β))) ^ 2 / (2 * C) := by
      rw [hlayer, ← hupper_int, intervalIntegral.integral_of_le hβ.1.le, intervalIntegral.integral_of_le hβ.1.le]
      apply setIntegral_mono_ae_restrict
      · refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
        · exact (Antitone.measurable fun a b hab => ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (Set.Ioc_subset_Ioc_left hab))).aestronglyMeasurable
        · filter_upwards with r
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          have h1 : tiltedMeasure μ (Set.Ioc r 1) ≤ 1 := by
            calc tiltedMeasure μ (Set.Ioc r 1) ≤ tiltedMeasure μ Set.univ := measure_mono (Set.subset_univ _)
              _ = 1 := measure_univ
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      · exact (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))).integrableOn_Ioc
      · change ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) β)),
            (tiltedMeasure μ (Set.Ioc r 1)).toReal ≤ min 1 (C * (1 - r))
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton β)] with r hr hmem
        exact hchord r ⟨hmem.1, lt_of_le_of_lt hmem.2 hβ.2⟩
    have hge_bot : β - (β ^ 2 - Sbeta w β) / 2 ≤ ∫ t, min t β ∂(tiltedMeasure μ) := by
      have hmin_eq : ∫ t, min t β ∂(tiltedMeasure μ) = 1 / 2 - ∫ t, posPart (t - β) ∂(tiltedMeasure μ) := by
        have hfn : (fun t : ℝ => min t β) = fun t => t - posPart (t - β) := by
          ext t; rw [posPart]
          by_cases h : t ≤ β
          · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
          · push Not at h; rw [min_eq_right h.le, max_eq_left (by linarith)]; ring
        have ht1 : Integrable (fun t : ℝ => t) (tiltedMeasure μ) := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hμhat_supp] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg ht.1.le]; exact ht.2
        have hp1 : Integrable (fun t : ℝ => posPart (t - β)) (tiltedMeasure μ) := by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            (by unfold posPart; fun_prop : Continuous fun t : ℝ => posPart (t - β)).aestronglyMeasurable ?_
          filter_upwards [ae_iff.mpr hμhat_supp] with t ht
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [ht.2, hβ.1]) (by norm_num)
        rw [hfn, integral_sub ht1 hp1, hμhat_mean]
      have hco : ∫ t, posPart (t - β) ∂(tiltedMeasure μ) ≤ ∫ t, posPart (t - β) ∂(nuMeasure w_inf w) := by
        apply hconv_order (fun t => posPart (t - β))
          (by unfold posPart; fun_prop : Continuous fun t : ℝ => posPart (t - β)).continuousOn
        refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
        simp only [posPart, smul_eq_mul]
        have h1 : a * x + b * y - β = a * (x - β) + b * (y - β) := by
          calc a * x + b * y - β = a * x + b * y - (a + b) * β := by rw [hab, one_mul]
            _ = a * (x - β) + b * (y - β) := by ring
        rw [h1]
        exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
          (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have hν_pos : 2 * ∫ t, posPart (t - β) ∂(nuMeasure w_inf w) = (1 - β) ^ 2 - Sbeta w β := by
        have h1 := integral_nuMeasure_of_bounded hw_inf hw hw_sum (f := fun t => posPart (t - β))
          (by unfold posPart; fun_prop) (M := 1) (by norm_num)
          (fun t ht => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (by linarith [ht.2, hβ.1]) (by norm_num))
        rw [h1.2, mul_add, ← mul_assoc, mul_comm 2 w_inf, mul_assoc,
            ← sq_sub_eq_uniform hβ.1.le hβ.2, ← tsum_mul_left]
        have hterm_eq : ∀ k : ℕ+, 2 * (w k * ∫ t, posPart (t - β) ∂(midpointNu k.val)) =
            w k * (1 - β) ^ 2 - w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 := by
          intro k
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
          have hIb := Ibeta_two_mul_nat hβ.1.le hβ.2 k
          have hfl : Ibeta β (2 * (k : ℝ)) = (1 - β) ^ 2 - (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 := by
            rw [Ibeta, ite_eq_right (fun h => absurd (by positivity : (0 : ℝ) < 2 * (k : ℝ)) (not_lt.mpr h)),
                floorIntegral_eq _ (by nlinarith [hβ.2, hkpos])]
            have hsym : distToInt (2 * (k : ℝ) * (1 - β) / 2) = distToInt ((k : ℝ) * β) := by
              have h1' : 2 * (k : ℝ) * (1 - β) / 2 = ((k.val : ℤ) : ℝ) - (k : ℝ) * β := by push_cast; ring
              rw [h1', distToInt_sub_int]
            rw [hsym]
            field_simp [hkpos.ne']
            ring
          calc 2 * (w k * ∫ t, posPart (t - β) ∂(midpointNu k.val))
              = w k * (2 * ∫ t, posPart (t - β) ∂(midpointNu k.val)) := by ring
            _ = w k * Ibeta β (2 * (k : ℝ)) := by rw [← hIb]
            _ = w k * (1 - β) ^ 2 - w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 := by rw [hfl]; ring
        have hsum1 : Summable (fun k : ℕ+ => w k * (1 - β) ^ 2) := hw_sum.mul_right _
        have hsum2 : Summable (fun k : ℕ+ => w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2) := by
          refine Summable.of_nonneg_of_le (fun k => div_nonneg (mul_nonneg (hw k) (sq_nonneg _)) (sq_nonneg _))
            (fun k => ?_) (hw_sum.mul_right (1 / 4 : ℝ))
          have h1' : (distToInt ((k : ℝ) * β)) ^ 2 ≤ (1 / 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
            nlinarith
          have h2' := div_le_self (mul_nonneg (hw k) (sq_nonneg (distToInt ((k : ℝ) * β)))) hk1
          nlinarith [hw k]
        rw [tsum_congr hterm_eq, hsum1.tsum_sub hsum2, tsum_mul_right]
        change w_inf * (1 - β) ^ 2 + ((∑' k : ℕ+, w k) * (1 - β) ^ 2 - Sbeta w β) = (1 - β) ^ 2 - Sbeta w β
        nlinarith [hw_tot]
      linarith [hmin_eq, hco, hν_pos]
    have hquad : (1 - β) * C + Real.sqrt (β ^ 2 - Sbeta w β) * Real.sqrt C ≥ 1 := by
      have hCpos : 0 < C := by linarith
      have hsq_le : (posPart (1 - C * (1 - β))) ^ 2 ≤ (β ^ 2 - Sbeta w β) * C := by
        have h1 : (posPart (1 - C * (1 - β))) ^ 2 / (2 * C) ≤ (β ^ 2 - Sbeta w β) / 2 := by linarith
        rw [div_le_iff₀ (by positivity : 0 < 2 * C)] at h1
        linarith
      have hrt : posPart (1 - C * (1 - β)) ≤ Real.sqrt (β ^ 2 - Sbeta w β) * Real.sqrt C := by
        have hnn1 : 0 ≤ posPart (1 - C * (1 - β)) := le_max_right _ _
        have hnn2 : 0 ≤ Real.sqrt (β ^ 2 - Sbeta w β) * Real.sqrt C := by positivity
        have hsq2 : (Real.sqrt (β ^ 2 - Sbeta w β) * Real.sqrt C) ^ 2 = (β ^ 2 - Sbeta w β) * C := by
          rw [mul_pow, Real.sq_sqrt (by linarith [hSb.2.1]), Real.sq_sqrt hCpos.le]
        nlinarith
      have hge1 : 1 - C * (1 - β) ≤ posPart (1 - C * (1 - β)) := le_max_left _ _
      linarith
    exact quad_solve_gain hC_ge_one hβ hSb.2.1 hquad
  · -- Part 2: gain β ≤ 2
    intro β hβ
    have hSb := Sbeta_bounds hw_inf hw hw_sum hw_tot hβ
    set A := Real.sqrt (β ^ 2 - Sbeta w β)
    set B := Real.sqrt ((2 - β) ^ 2 - Sbeta w β)
    have hsq_ge : 2 ≤ (A + B) ^ 2 := by
      have hA2 : A ^ 2 = β ^ 2 - Sbeta w β := Real.sq_sqrt (by linarith [hSb.2.1])
      have hB2 : B ^ 2 = (2 - β) ^ 2 - Sbeta w β := Real.sq_sqrt (by nlinarith [hβ.1, hβ.2, hSb.2.1])
      have hAB_nn : 0 ≤ A * B := by positivity
      by_cases hhalf : β ≤ 1 / 2
      · have hB2_ge : 2 ≤ B ^ 2 := by nlinarith [hSb.2.1, hβ.1, hhalf]
        nlinarith [hA2, hB2, hAB_nn, sq_nonneg A]
      · have hsum2 : 2 ≤ A ^ 2 + B ^ 2 := by nlinarith [hSb.2.2, hβ.2, hhalf]
        nlinarith [hAB_nn]
    dsimp only [gain]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · -- Part 3: strict > 1 whenever some w k > 0
    rintro ⟨k, hwk⟩
    let β : ℝ := 1 / (2 * (k : ℝ))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, by dsimp only [β]; rw [div_lt_one (by positivity)]; linarith⟩
    refine ⟨β, hβ_mem, ?_⟩
    have hSb := Sbeta_bounds hw_inf hw hw_sum hw_tot hβ_mem
    have hS_pos : 0 < Sbeta w β := by
      have hterm_pos : 0 < w k * (distToInt ((k : ℝ) * β)) ^ 2 / (k : ℝ) ^ 2 := by
        have hkb : (k : ℝ) * β = 1 / 2 := by dsimp only [β]; field_simp [hkpos.ne']
        rw [hkb]
        have hd : distToInt (1 / 2 : ℝ) = 1 / 2 := by simp [distToInt, round_eq]; norm_num
        rw [hd]
        positivity
      have hsum_S : Summable (fun j : ℕ+ => w j * (distToInt ((j : ℝ) * β)) ^ 2 / (j : ℝ) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun j => div_nonneg (mul_nonneg (hw j) (sq_nonneg _)) (sq_nonneg _))
          (fun j => ?_) (hw_sum.mul_right (1 / 4 : ℝ))
        have h1 : (distToInt ((j : ℝ) * β)) ^ 2 ≤ (1 / 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
        have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := by
          have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
          nlinarith
        have h2 := div_le_self (mul_nonneg (hw j) (sq_nonneg (distToInt ((j : ℝ) * β)))) hj1
        nlinarith [hw j]
      have hle := hsum_S.le_tsum k (fun j _ => div_nonneg (mul_nonneg (hw j) (sq_nonneg _)) (sq_nonneg _))
      change 0 < ∑' j : ℕ+, w j * (distToInt ((j : ℝ) * β)) ^ 2 / (j : ℝ) ^ 2
      linarith
    set A := Real.sqrt (β ^ 2 - Sbeta w β)
    set B := Real.sqrt ((2 - β) ^ 2 - Sbeta w β)
    have hA_lt : A < β := by
      calc A = Real.sqrt (β ^ 2 - Sbeta w β) := rfl
        _ < Real.sqrt (β ^ 2) := Real.sqrt_lt_sqrt (by linarith [hSb.2.1]) (by linarith)
        _ = β := Real.sqrt_sq hβ_mem.1.le
    have hB_lt : B < 2 - β := by
      calc B = Real.sqrt ((2 - β) ^ 2 - Sbeta w β) := rfl
        _ < Real.sqrt ((2 - β) ^ 2) := Real.sqrt_lt_sqrt (by nlinarith [hβ_mem.1, hβ_mem.2, hSb.2.1]) (by linarith)
        _ = 2 - β := Real.sqrt_sq (by linarith [hβ_mem.2])
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by nlinarith [hβ_mem.1, hβ_mem.2, hSb.2.1])
    have hsum_pos : 0 < A + B := by linarith [Real.sqrt_nonneg (β ^ 2 - Sbeta w β)]
    dsimp only [gain]
    rw [one_lt_div (by positivity)]
    nlinarith
  · -- Part 4: w 1 = 1 → gain (1/2) = 2
    intro hw1
    have hw_zero : ∀ k : ℕ+, k ≠ 1 → w k = 0 := by
      intro k hk
      have hle_sum : w 1 + w k ≤ ∑' j : ℕ+, w j := by
        have h1 := hw_sum.sum_le_tsum ({1, k} : Finset ℕ+) (fun j _ => hw j)
        rwa [Finset.sum_pair hk.symm] at h1
      linarith [hw k, hw_inf, hw_tot]
    have hS_half : Sbeta w (1 / 2) = 1 / 4 := by
      dsimp only [Sbeta]
      rw [tsum_eq_single (1 : ℕ+)]
      · simp only [PNat.val_ofNat, Nat.cast_one, one_mul, one_pow, div_one, hw1]
        have hd : distToInt (1 / 2 : ℝ) = 1 / 2 := by simp [distToInt, round_eq]; norm_num
        rw [hd]; norm_num
      · intro k hk; simp [hw_zero k hk]
    dsimp only [gain]
    rw [hS_half]
    norm_num

end CarlssonExcess
