-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open MeasureTheory

private lemma distToInt_sq_eq_of_mem {x : ℝ} {k : ℤ}
    (h1 : (k : ℝ) - 1 / 2 ≤ x) (h2 : x ≤ (k : ℝ) + 1 / 2) :
    (distToInt x) ^ 2 = (x - (k : ℝ)) ^ 2 := by
  rw [distToInt]
  have hle : |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
    have hround := abs_sub_round x
    by_cases hlt : |x - (k : ℝ)| < 1 / 2
    · have hr : round x = k := by
        rw [round_eq]
        rw [Int.floor_eq_iff]
        have := abs_lt.mp hlt
        constructor <;> linarith
      rw [hr]
    · have heq : |x - (k : ℝ)| = 1 / 2 := by
        have hle2 : |x - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      rw [heq]
      exact hround
  have hge : |x - (k : ℝ)| ≤ |x - (round x : ℝ)| := by
    by_cases heq : round x = k
    · rw [heq]
    · have h1' : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
        have hne : round x - k ≠ 0 := sub_ne_zero.mpr heq
        have habs : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
        exact_mod_cast habs
      have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
        calc |(round x : ℝ) - (k : ℝ)| = |(x - (k : ℝ)) - (x - (round x : ℝ))| := by ring_nf
          _ ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
          _ = |x - (round x : ℝ)| + |x - (k : ℝ)| := add_comm _ _
      have hle2 : |x - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have habs_eq : |x - (round x : ℝ)| = |x - (k : ℝ)| := le_antisymm hle hge
  rw [habs_eq, sq_abs]

private lemma floorIntegral_interval_zero_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    floorIntegral r = 0 := by
  rw [floorIntegral, intervalIntegral.integral_of_le hr0]
  have hcongr : ∀ᵐ w ∂(volume.restrict (Set.Ioc (0 : ℝ) r)),
      (Int.floor ((1 + w) / 2) : ℝ) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with w hw hmem
    have hwlt : w < r := lt_of_le_of_ne hmem.2 hw
    have hfl : Int.floor ((1 + w) / 2) = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [hmem.1, hwlt]
    simp [hfl]
  rw [integral_congr_ae hcongr]
  simp

private lemma floorIntegral_step (k : ℕ) (r : ℝ)
    (hr1 : (2 * k + 1 : ℝ) ≤ r) (hr2 : r ≤ (2 * k + 3 : ℝ)) :
    ∫ w in (2 * k + 1 : ℝ)..r, (Int.floor ((1 + w) / 2) : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (r - (2 * k + 1 : ℝ)) := by
  rw [intervalIntegral.integral_of_le hr1]
  have hcongr : ∀ᵐ w ∂(volume.restrict (Set.Ioc (2 * k + 1 : ℝ) r)),
      (Int.floor ((1 + w) / 2) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton r)] with w hw hmem
    have hwlt : w < r := lt_of_le_of_ne hmem.2 hw
    have hfl : Int.floor ((1 + w) / 2) = (k + 1 : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hmem.1, hwlt, hr2]
    rw [hfl]
    push_cast
    rfl
  rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hr1), mul_comm]

private lemma floor_half_mono : Monotone (fun w : ℝ => (Int.floor ((1 + w) / 2) : ℝ)) := by
  intro a b hab
  exact Int.cast_le.mpr (Int.floor_mono (by linarith))

private lemma floorIntegral_odd (k : ℕ) :
    floorIntegral (2 * k + 1 : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
  induction k with
  | zero =>
    simpa using floorIntegral_interval_zero_one 1 (by norm_num) (by norm_num)
  | succ k ih =>
    have hint1 : IntervalIntegrable (fun w : ℝ => (Int.floor ((1 + w) / 2) : ℝ))
        volume 0 (2 * k + 1) := floor_half_mono.intervalIntegrable
    have hint2 : IntervalIntegrable (fun w : ℝ => (Int.floor ((1 + w) / 2) : ℝ))
        volume (2 * k + 1) (2 * (k + 1 : ℕ) + 1) := floor_half_mono.intervalIntegrable
    rw [floorIntegral, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    change floorIntegral (2 * k + 1 : ℝ) +
      ∫ w in (2 * k + 1 : ℝ)..(2 * (k + 1 : ℕ) + 1 : ℝ),
        (Int.floor ((1 + w) / 2) : ℝ) = _
    rw [ih, floorIntegral_step k (2 * (k + 1 : ℕ) + 1 : ℝ) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring

/-- **Floor integral identity (§12.3).**
For every real `r ≥ 0`, `∫_0^r ⌊(1 + w)/2⌋ dw = r^2 / 4 - ‖r / 2‖^2`. -/
theorem floorIntegral_eq (r : ℝ) (hr : 0 ≤ r) :
    floorIntegral r = r ^ 2 / 4 - (distToInt (r / 2)) ^ 2 := by
  by_cases hr1 : r ≤ 1
  · rw [floorIntegral_interval_zero_one r hr hr1]
    have hsq := distToInt_sq_eq_of_mem (x := r / 2) (k := 0) (by linarith) (by linarith)
    rw [hsq]
    norm_num
    ring
  · push Not at hr1
    set m : ℕ := Nat.floor ((r - 1) / 2) with hm_def
    have hm1 : (2 * m + 1 : ℝ) ≤ r := by
      have h1 : (m : ℝ) ≤ (r - 1) / 2 := Nat.floor_le (by linarith)
      linarith
    have hm2 : r ≤ (2 * m + 3 : ℝ) := by
      have h2 : (r - 1) / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hint1 : IntervalIntegrable (fun w : ℝ => (Int.floor ((1 + w) / 2) : ℝ))
        volume 0 (2 * m + 1) := floor_half_mono.intervalIntegrable
    have hint2 : IntervalIntegrable (fun w : ℝ => (Int.floor ((1 + w) / 2) : ℝ))
        volume (2 * m + 1) r := floor_half_mono.intervalIntegrable
    rw [floorIntegral, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    change floorIntegral (2 * m + 1 : ℝ) +
      ∫ w in (2 * m + 1 : ℝ)..r, (Int.floor ((1 + w) / 2) : ℝ) = _
    rw [floorIntegral_odd m, floorIntegral_step m r hm1 hm2]
    have hsq := distToInt_sq_eq_of_mem (x := r / 2) (k := (m + 1 : ℤ))
      (by push_cast; linarith) (by push_cast; linarith)
    rw [hsq]
    push_cast
    ring

/-- **Upper bound on `I_β(y)` (§12.3).**
For `-1 ≤ β < 1` and `y > 0`, `I_β(y) ≤ (1 - β)^2`. -/
theorem Ibeta_le_sq {β y : ℝ} (hβ1 : -1 ≤ β) (hβ2 : β < 1) (hy : 0 < y) :
    Ibeta β y ≤ (1 - β) ^ 2 := by
  rw [Ibeta, if_neg (not_le.mpr hy)]
  have hr : 0 ≤ y * (1 - β) := mul_nonneg hy.le (by linarith)
  rw [floorIntegral_eq _ hr]
  have hsq : 0 ≤ (distToInt (y * (1 - β) / 2)) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 4 / y ^ 2 := by positivity
  calc (4 / y ^ 2) * ((y * (1 - β)) ^ 2 / 4 - (distToInt (y * (1 - β) / 2)) ^ 2)
      ≤ (4 / y ^ 2) * ((y * (1 - β)) ^ 2 / 4) := by nlinarith
    _ = (1 - β) ^ 2 := by field_simp [hy.ne']

private lemma integral_finset_sum_dirac {ι : Type*} [DecidableEq ι]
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

/-- **Midpoint grid representation of `I_β(2k)` (§12.5).**
For `0 ≤ β < 1` and any positive integer `k ≥ 1`,
`I_β(2k) = 2 ∫ (t - β)_+ dν_k(t)` where `ν_k` is uniform on `{(2i - 1)/(2k) : 1 ≤ i ≤ k}`. -/
theorem Ibeta_two_mul_nat {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ+) :
    Ibeta β (2 * (k : ℝ)) = 2 * ∫ t, posPart (t - β) ∂(midpointNu k.val) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
  have hk0 : k.val ≠ 0 := k.ne_zero
  have hμ : midpointNu k.val = ((k.val : ENNReal)⁻¹) • ∑ i : Fin k.val,
      Measure.dirac ((2 * (i.val : ℝ) + 1) / (2 * (k.val : ℝ))) := by
    simp [midpointNu, hk0]
  rw [hμ, integral_smul_measure, integral_finset_sum_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  rw [Ibeta, if_neg (by linarith)]
  have hr : 0 ≤ 2 * (k : ℝ) * (1 - β) := by nlinarith
  rw [floorIntegral_eq _ hr]
  set m : ℕ := Nat.floor ((k : ℝ) * β + 1 / 2) with hm_def
  have hm_le_k : m ≤ k.val := by
    have : (k : ℝ) * β + 1 / 2 < (k : ℝ) + 1 := by nlinarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast this))
  have hm_lo : (m : ℝ) ≤ (k : ℝ) * β + 1 / 2 := Nat.floor_le (by positivity)
  have hm_hi : (k : ℝ) * β + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ∑ i : Fin k.val, posPart ((2 * (i.val : ℝ) + 1) / (2 * (k.val : ℝ)) - β) =
      ∑ i ∈ Finset.Ico m k.val, ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => posPart ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β)) k.val]
    rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (f := fun i : ℕ => posPart ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β))
          (Nat.zero_le m) hm_le_k]
    have hfirst : ∑ i ∈ Finset.Ico 0 m, posPart ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hi1 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi.2
      rw [posPart, max_eq_right]
      have : (2 * (i : ℝ) + 1) ≤ 2 * (k : ℝ) * β := by linarith
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      linarith
    rw [hfirst, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi1 : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
    rw [posPart, max_eq_left]
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    linarith
  rw [hsum]
  have hsum_eval : ∑ i ∈ Finset.Ico m k.val, ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β) =
      (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ)) - ((k : ℝ) - (m : ℝ)) * β) := by
    have hlin : ∑ i ∈ Finset.Ico m k.val, ((2 * (i : ℝ) + 1) / (2 * (k : ℝ)) - β) =
        (∑ i ∈ Finset.Ico m k.val, (2 * (i : ℝ) + 1)) / (2 * (k : ℝ)) -
        ∑ _i ∈ Finset.Ico m k.val, β := by
      rw [Finset.sum_sub_distrib, Finset.sum_div]
    rw [hlin, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm_le_k]
    have hodd : ∑ i ∈ Finset.Ico m k.val, (2 * (i : ℝ) + 1) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      have hrec : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]; push_cast; ring
      have hadd := Finset.sum_Ico_consecutive (f := fun i : ℕ => 2 * (i : ℝ) + 1) (Nat.zero_le m) hm_le_k
      simp only [← Finset.range_eq_Ico] at hadd
      rw [hrec m, hrec k.val] at hadd
      linarith
    rw [hodd]
  rw [hsum_eval]
  have hsq := distToInt_sq_eq_of_mem (x := 2 * (k : ℝ) * (1 - β) / 2)
    (k := ((k.val : ℤ) - (m : ℤ))) (by push_cast; linarith) (by push_cast; linarith)
  rw [hsq]
  push_cast
  field_simp [hkpos.ne']
  ring

/-- **Continuous uniform representation of `(1 - β)^2` (§12.5).**
For `0 ≤ β < 1`, `(1 - β)^2 = 2 ∫ (t - β)_+ dν_∞(t)` where `ν_∞` is uniform on `[0, 1]`. -/
theorem sq_sub_eq_uniform {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) ^ 2 = 2 * ∫ t, posPart (t - β) ∂(midpointNu 0) := by
  simp only [midpointNu, ↓reduceIte]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint1 : IntervalIntegrable (fun t : ℝ => posPart (t - β)) volume 0 β :=
    Continuous.intervalIntegrable (by unfold posPart; fun_prop) 0 β
  have hint2 : IntervalIntegrable (fun t : ℝ => posPart (t - β)) volume β 1 :=
    Continuous.intervalIntegrable (by unfold posPart; fun_prop) β 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ t in (0 : ℝ)..β, posPart (t - β) = 0 := by
    have hc : Set.EqOn (fun t : ℝ => posPart (t - β)) (fun _ => (0 : ℝ)) (Set.uIcc 0 β) := by
      intro t ht
      rw [Set.uIcc_of_le hβ0] at ht
      simp [posPart, max_eq_right (sub_nonpos.mpr ht.2)]
    rw [intervalIntegral.integral_congr hc]
    simp
  have h2 : ∫ t in β..(1 : ℝ), posPart (t - β) = (1 - β) ^ 2 / 2 := by
    have hc : Set.EqOn (fun t : ℝ => posPart (t - β)) (fun t => t - β) (Set.uIcc β 1) := by
      intro t ht
      rw [Set.uIcc_of_le hβ1.le] at ht
      simp [posPart, max_eq_left (sub_nonneg.mpr ht.1)]
    have hint_id : IntervalIntegrable (fun x : ℝ => x) volume β 1 :=
      continuous_id.intervalIntegrable β 1
    rw [intervalIntegral.integral_congr hc,
        intervalIntegral.integral_sub hint_id intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h1, h2]
  ring

/-- **Theorem 12.3 (`exlw:measure`, inverse-moment inequality (12.6)).**
Let `μ` be a probability measure on `ℝ` supported on `(0, 1]`, and let `c > 0`, `z > 0`
satisfy `c * z^2 ≥ 1`. If `∫⁻ (1 - β/t)_+ dμ(t) ≤ c * z^2 * (1 - β)^2` for all `-1 ≤ β < 1`,
then `t⁻¹` is `μ`-integrable and
`(1 / z) ∫ t⁻¹ dμ(t) ≤ 2 c z + 2 √(c (c z^2 - 1))`. -/
theorem exlw_measure_inv_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Ioc (0 : ℝ) 1)ᶜ = 0)
    (c z : ℝ) (hc : 0 < c) (hz : 0 < z) (hcz : 1 ≤ c * z ^ 2)
    (hineq : ∀ β ∈ Set.Ico (-1 : ℝ) 1,
      ∫⁻ t, ENNReal.ofReal (posPart (1 - β / t)) ∂μ ≤
        ENNReal.ofReal (c * z ^ 2 * (1 - β) ^ 2)) :
    Integrable (fun t : ℝ => t⁻¹) μ ∧
    (1 / z) * ∫ t, t⁻¹ ∂μ ≤ 2 * c * z + 2 * Real.sqrt (c * (c * z ^ 2 - 1)) := by
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioc (0 : ℝ) 1 := ae_iff.mpr hsupp
  have hmeas_inv : AEStronglyMeasurable (fun t : ℝ => t⁻¹) μ :=
    (measurable_inv.aemeasurable).aestronglyMeasurable
  have hneg1 := hineq (-1) (by simp)
  have hlint_le : ∫⁻ t, ENNReal.ofReal t⁻¹ ∂μ ≤ ENNReal.ofReal (c * z ^ 2 * (1 - (-1)) ^ 2) := by
    refine le_trans (lintegral_mono_ae ?_) hneg1
    filter_upwards [hae] with t ht
    apply ENNReal.ofReal_le_ofReal
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht.1
    have heq : 1 - (-1 : ℝ) / t = 1 + t⁻¹ := by ring
    rw [posPart, heq, max_eq_left (by linarith)]
    linarith
  have hint : Integrable (fun t : ℝ => t⁻¹) μ := by
    refine ⟨hmeas_inv, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ t, ‖t⁻¹‖ₑ ∂μ = ∫⁻ t, ENNReal.ofReal t⁻¹ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with t ht
      rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr ht.1.le)]
    rw [hnorm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hstep : ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∫ t, t⁻¹ ∂μ ≤ 2 * c * z ^ 2 + c * z ^ 2 * b + (c * z ^ 2 - 1) / b := by
    intro b hb0 hb1
    have hbmem : -b ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hle := hineq (-b) hbmem
    have hf_eq : ∀ᵐ t ∂μ, posPart (1 - (-b) / t) = 1 + b * t⁻¹ := by
      filter_upwards [hae] with t ht
      have hpos : 0 < b * t⁻¹ := mul_pos hb0 (inv_pos.mpr ht.1)
      have heq : 1 - (-b) / t = 1 + b * t⁻¹ := by ring
      rw [posPart, heq, max_eq_left (by linarith)]
    have hf_int : Integrable (fun t : ℝ => posPart (1 - (-b) / t)) μ :=
      ((integrable_const (1 : ℝ)).add (hint.const_mul b)).congr (hf_eq.mono fun t ht => ht.symm)
    have hf_nonneg : ∀ᵐ t ∂μ, 0 ≤ posPart (1 - (-b) / t) :=
      Filter.Eventually.of_forall fun t => le_max_right _ _
    have hboch : ∫ t, posPart (1 - (-b) / t) ∂μ ≤ c * z ^ 2 * (1 - (-b)) ^ 2 := by
      have h1 := integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_int.aestronglyMeasurable
      rw [h1]
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hboch_eval : ∫ t, posPart (1 - (-b) / t) ∂μ = 1 + b * ∫ t, t⁻¹ ∂μ := by
      rw [integral_congr_ae hf_eq, integral_add (integrable_const 1) (hint.const_mul b),
          integral_const, smul_eq_mul, integral_const_mul]
      simp
    rw [hboch_eval] at hboch
    have hmul : b * ∫ t, t⁻¹ ∂μ ≤ c * z ^ 2 * (1 + b) ^ 2 - 1 := by linarith
    rw [← le_div_iff₀' hb0] at hmul
    calc ∫ t, t⁻¹ ∂μ ≤ (c * z ^ 2 * (1 + b) ^ 2 - 1) / b := hmul
      _ = 2 * c * z ^ 2 + c * z ^ 2 * b + (c * z ^ 2 - 1) / b := by field_simp [hb0.ne']; ring
  have hbound : ∫ t, t⁻¹ ∂μ ≤ 2 * c * z ^ 2 + 2 * z * Real.sqrt (c * (c * z ^ 2 - 1)) := by
    by_cases hgt : 1 < c * z ^ 2
    · set b := Real.sqrt (1 - 1 / (c * z ^ 2)) with hb_def
      have hcz_pos : 0 < c * z ^ 2 := by positivity
      have hb_pos : 0 < b := Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one hcz_pos]; exact hgt)
      have hb_le : b ≤ 1 := by
        rw [hb_def, Real.sqrt_le_one]
        have : 0 < 1 / (c * z ^ 2) := by positivity
        linarith
      have hsq : b ^ 2 = (c * z ^ 2 - 1) / (c * z ^ 2) := by
        rw [hb_def, Real.sq_sqrt (by rw [sub_nonneg, div_le_one hcz_pos]; exact hcz)]
        field_simp [hcz_pos.ne']
      have hcalc := hstep b hb_pos hb_le
      have hprod : c * z ^ 2 * b = z * Real.sqrt (c * (c * z ^ 2 - 1)) := by
        have h1 : (c * z ^ 2 * b) ^ 2 = (z * Real.sqrt (c * (c * z ^ 2 - 1))) ^ 2 := by
          rw [mul_pow, mul_pow, hsq]
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]
          field_simp [hcz_pos.ne']
        have hpos1 : 0 ≤ c * z ^ 2 * b := by positivity
        have hpos2 : 0 ≤ z * Real.sqrt (c * (c * z ^ 2 - 1)) := by positivity
        nlinarith
      have hquot : (c * z ^ 2 - 1) / b = z * Real.sqrt (c * (c * z ^ 2 - 1)) := by
        rw [div_eq_iff hb_pos.ne']
        have h2 : c * z ^ 2 * b ^ 2 = c * z ^ 2 - 1 := by
          rw [hsq]; field_simp [hcz_pos.ne']
        nlinarith [hprod]
      linarith
    · have heq : c * z ^ 2 = 1 := le_antisymm (not_lt.mp hgt) hcz
      rw [heq]
      simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero]
      by_contra hlt
      push Not at hlt
      set ε := min 1 ((∫ t, t⁻¹ ∂μ - 2) / 2)
      have hε0 : 0 < ε := lt_min zero_lt_one (by linarith)
      have hε1 : ε ≤ 1 := min_le_left _ _
      have h1 := hstep ε hε0 hε1
      have h2cz : 2 * c * z ^ 2 = 2 := by rw [mul_assoc, heq, mul_one]
      have hcz_eps : c * z ^ 2 * ε = ε := by rw [heq, one_mul]
      have hcz_sub : (c * z ^ 2 - 1) / ε = 0 := by rw [heq]; simp
      rw [h2cz] at hlt h1
      rw [hcz_eps, hcz_sub, add_zero] at h1
      have hε2 : ε ≤ (∫ t, t⁻¹ ∂μ - 2) / 2 := min_le_right _ _
      linarith
  rw [one_div, inv_mul_le_iff₀ hz]
  linarith

end CarlssonExcess
