# Reading Guide for the Lean 4 Formalization

Theorem numbers as in version 1 of *In Detected-Product and Excess-Generator Regimes, Carlsson's (1986) Rank Conjecture Holds*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Architecture and Module Guide

All definitions referenced by the 14 compared statements live in a single library file, `CarlssonExcess/Defs.lean`. Every file uses Lean 4's `module` system and builds cleanly on Lean `v4.37.1` with Mathlib `v4.37.1`.

1. **`CarlssonExcess/Defs.lean`** — Core objects: the elementary abelian `p`-group `ElemAb p h = Fin h → ZMod p`, group algebra `GroupAlg k p h`, augmentation ideal `augIdeal`, group differences `augDiff`, subgroup augmentation ideals `subgroupAugIdeal`, radical powers `radPow`, shifted quotients `ShiftQuot` and `shiftDiff`, scalar extension actions `actExt`, `rankPow`, `genericRankPow`, `kerPowExt`, `MultSpaceExt`, `actMultSpace`, Jordan block statistics `jordanBlockCountGe`, `jordanBlockCountEq`, `jordanLongSize`, `simnWeight`, `simnFlagBound`, priced bases `PricedBasis`, floor integral `floorIntegral`, `distToInt`, `Ibeta`, midpoint laws `midpointNu`, `nuMeasure`, tilted measure `tiltedMeasure`, and endpoint spectral sum `Sbeta`.
2. **`CarlssonExcess/Nonvacuity.lean`** — Five concrete compiled witnesses verifying nonvacuity of `augIdeal`, `simnWeight`, `distToInt`, `midpointNu`, and `tiltedMeasure`.
3. **`CarlssonExcess/NestedDual.lean`** — Full proof of **Lemma 4.6 (`nest_dual`)** over any algebraically closed field via polynomial nonvanishing of maximal-rank minors on the dual space.
4. **`CarlssonExcess/SubgroupStabilizer.lean`** — Full proof of **Lemma 5.4 (`subg_group`)** and its finite-extension variant `stabilizer_bound_ext` used in Section 6.
5. **`CarlssonExcess/GenericRankMinor.lean`** — Full proof of **Lemma 6.2 (`jres_minor`)** via Schwartz–Zippel / finite-field polynomial averaging over a field `K` of cardinality `p^d`.
6. **`CarlssonExcess/MultiplicityCut.lean`** — Full proof of **Lemma 6.3 (`jres_small`)**: rank-additivity perturbation over the algebraic closure, supermodular unique maximizer, Frobenius descent to `K`, and subgroup stabilizer cuts on the multiplicity space `C_l`.
7. **`CarlssonExcess/ModularRestriction.lean`** — Full proof of **Theorem 6.1 (`jres_short`)** combining Lemmas 6.2 and 6.3 with a filtration descent on `K ⊗ B` and faithful descent to `B`, together with the finite-prime (`p >= 32000`) and asymptotic (`p >= 10^12`) parameter verifications of **Corollary 6.5 (`jres_numeric_finite`, `jres_numeric_asymptotic`)**.
8. **`CarlssonExcess/NilBase/`** (11 files) and **`CarlssonExcess/LongBlocks.lean`** — Full proofs of **Lemma 9.4 (`radq_long`)** and **Lemma 10.1 (`simn_flag`)** for linear families of commuting nilpotent operators over an infinite field of prime characteristic `p`. `CarlssonExcess/NilBase/` contains 11 foundation modules reused from our companion paper on arbitrary-action radical layers in this series, included self-contained with zero `sorry`.
9. **`CarlssonExcess/PricedBases.lean`** — Full proof of **Lemma 12.1 (`exlw_add`)** (priced-basis additivity via a matroid-style greedily ordered exchange basis) and the minimax dual **Theorem 12.2 (`exlw_law_minimax`)** via Hahn–Banach / convex separation.
10. **`CarlssonExcess/FloorIntegral.lean`** — Evaluation of `floorIntegral`, the upper bound `Ibeta β y ≤ (1 - β)^2`, the midpoint integral identity `Ibeta_two_mul_nat`, and the inverse-moment bound **Theorem 12.3 (`exlw_measure_inv_moment`)**.
11. **`CarlssonExcess/ConvexOrderEndpoint.lean`** — Full proof of **Theorem 12.5 (`exlw_convex`)** (exact inverse moment `2`, tilted probability measure `tiltedMeasure μ` of mean `1/2`, convex-order domination by `nuMeasure w_inf w`, upper/lower mean bounds, and Dirac concentration at `1/2` when `w 1 = 1`) and the analytic gain bound **Corollary 12.6 (`exlw_gain`)**.

## Statement Comparison and Independent Checking

- **`RegistryChallenge.lean`** states all 14 compared declarations with open proof bodies (`:= by sorry`), importing only `CarlssonExcess.Defs`.
- **`RegistrySolution.lean`** imports the proved `CarlssonExcess` library.
- **`comparator.json`** configures Comparator to verify that every declaration in `RegistrySolution` matches the corresponding declaration in `RegistryChallenge` up to definitional equality and uses only Lean's three standard axioms.
- **`PrintAxioms.lean`** prints the exact axiom dependencies of all 14 compared theorems and 5 nonvacuity witnesses.
- **Checkers run:**
  - **Lean 4 (`v4.37.1`)**: elaborates and kernel-checks all 26 Lean source files.
  - **Comparator (`lake comparator`)**: checks that the 14 proved theorems in `RegistrySolution` match their standalone statements in `RegistryChallenge` and depend only on Lean's three standard axioms.
  - **nanoda (`0.4.31` bundled and `0.4.32` standalone)**: two runs of the independent Rust proof checker verifying the exported solution kernel terms directly.

## What Is Not Formalized

See [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) and [`README.md`](README.md) for the complete accounting of all 58 numbered results. In particular, the topological/cohomological transfer machinery, Steenrod and augmentation-filtration arguments, and the asymptotic Sections 3, 4 (except Lemma 4.6), 5 (except Lemma 5.4), 6.4, 7–11 (except Lemmas 9.4 and 10.1), 12.4, and 13 remain unformalized in this partial release.
