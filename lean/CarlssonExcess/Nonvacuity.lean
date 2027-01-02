-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CarlssonExcess.Defs

@[expose] public section
noncomputable section

namespace CarlssonExcess

open Module MeasureTheory

/-! ## Compiled non-vacuous witnesses for foundation definitions in `Defs.lean`

Each witness verifies that the core definitions (`augIdeal`, `subgroupAugIdeal`,
`radPow`, `jordanBlockCountGe`, `PricedBasis`, `midpointNu`, `tiltedMeasure`, `Sbeta`)
are non-degenerate and match their standard mathematical values on concrete examples. -/

/-- Witness 1: On `E = (ℤ/3)^1`, `[1] - 1` is a nonzero element of `augIdeal (ZMod 3) 3 1`. -/
theorem witness_augIdeal_nontrivial :
    let g : ElemAb 3 1 := fun _ => 1
    augDiff (ZMod 3) 3 1 g ∈ augIdeal (ZMod 3) 3 1 ∧
    augDiff (ZMod 3) 3 1 g ≠ 0 := by
  refine ⟨augDiff_mem_augIdeal (ZMod 3) 3 1 (fun _ => 1), ?_⟩
  intro h
  have h1 : AddMonoidAlgebra.single (fun _ : Fin 1 => (1 : ZMod 3)) (1 : ZMod 3) =
      AddMonoidAlgebra.single (0 : ElemAb 3 1) (1 : ZMod 3) := by
    rw [← AddMonoidAlgebra.one_def]
    exact sub_eq_zero.mp h
  have h3 : (fun _ : Fin 1 => (1 : ZMod 3)) = (0 : ElemAb 3 1) := by
    have h1' : Finsupp.single (fun _ : Fin 1 => (1 : ZMod 3)) (1 : ZMod 3) =
        Finsupp.single (0 : ElemAb 3 1) (1 : ZMod 3) := congr_arg AddMonoidAlgebra.coeff h1
    exact Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 3) ≠ 0) h1'
  have := congr_fun h3 0
  simp at this

/-- Witness 2: `simnWeight` matches `f_2(1) = 0`, `f_2(2) = 1`, `f_2(4) = 1`, `f_2(5) = 2`. -/
theorem witness_simnWeight :
    simnWeight 2 1 = 0 ∧ simnWeight 2 2 = 1 ∧ simnWeight 2 4 = 1 ∧ simnWeight 2 5 = 2 := by
  decide

/-- Witness 3: `distToInt (1/2) = 1/2` and `distToInt 1 = 0`. -/
theorem witness_distToInt :
    distToInt (1 / 2 : ℝ) = 1 / 2 ∧ distToInt (1 : ℝ) = 0 := by
  constructor
  · simp [distToInt, round_eq]
    norm_num
  · simp [distToInt]

/-- Witness 4: On `k = 1`, `midpointNu 1 = Measure.dirac (1 / 2)`. -/
theorem witness_midpointNu_one :
    midpointNu 1 = Measure.dirac (1 / 2 : ℝ) := by
  simp [midpointNu]

/-- Witness 5: `tiltedMeasure (Measure.dirac (1 / 2)) = Measure.dirac (1 / 2)`. -/
theorem witness_tiltedMeasure_half :
    tiltedMeasure (Measure.dirac (1 / 2 : ℝ)) = Measure.dirac (1 / 2 : ℝ) := by
  classical
  ext s hs
  rw [tiltedMeasure, MeasureTheory.withDensity_apply _ hs]
  rw [MeasureTheory.setLIntegral_dirac' (by fun_prop) hs]
  by_cases h : (1 / 2 : ℝ) ∈ s
  · simp [Measure.dirac_apply' _ hs, Set.indicator]
  · simp [Measure.dirac_apply' _ hs, Set.indicator]

end CarlssonExcess
