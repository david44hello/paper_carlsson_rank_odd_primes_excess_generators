<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization: 14 compared declarations (8 standalone numbered results fully proved and 5 analytic, minimax, or numerical-parameter cores of numbered results), all proved using only Lean's three standard axioms with zero custom axioms. The remaining 45 of 58 numbered results of the paper are not formalized in Lean.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | proofs accepted by Lean 4 (`v4.37.1`) | passed |
| nanoda | independent proof checker, run alongside Comparator | passed |
| Comparator | the 14 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_carlsson_rank_odd_primes_excess_generators/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: In Detected-Product and Excess-Generator Regimes, Carlsson's (1986) Rank Conjecture Holds

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_carlsson_rank_odd_primes_excess_generators).

Theorem numbers as in version 1 of the paper.

## Scope and Honesty Statement

This folder is a **partial formalization** of version 1 of the paper (58 numbered results: 20 Theorems, 19 Corollaries, and 19 Lemmas). All 14 compared Lean declarations in `RegistryChallenge.lean` are proved unconditionally from their stated mathematical hypotheses using only Lean's three standard axioms, with zero `sorry` and zero custom axioms.

### Fully proved standalone results (8 numbered results)

| Paper result | Lean declaration | Module |
| --- | --- | --- |
| Lemma 4.6 | `CarlssonExcess.nest_dual` | `CarlssonExcess/NestedDual.lean` |
| Lemma 5.4 | `CarlssonExcess.subg_group` | `CarlssonExcess/SubgroupStabilizer.lean` |
| Theorem 6.1 | `CarlssonExcess.jres_short` | `CarlssonExcess/ModularRestriction.lean` |
| Lemma 6.2 | `CarlssonExcess.jres_minor` | `CarlssonExcess/GenericRankMinor.lean` |
| Lemma 6.3 | `CarlssonExcess.jres_small` | `CarlssonExcess/MultiplicityCut.lean` |
| Lemma 9.4 | `CarlssonExcess.radq_long` | `CarlssonExcess/LongBlocks.lean` |
| Lemma 10.1 | `CarlssonExcess.simn_flag` | `CarlssonExcess/LongBlocks.lean` |
| Lemma 12.1 | `CarlssonExcess.exlw_add` | `CarlssonExcess/PricedBases.lean` |

### Analytic, minimax, and parameter cores formalized (5 numbered results, 6 declarations)

| Paper result | Lean declaration(s) | What is proved vs. what remains unformalized |
| --- | --- | --- |
| Corollary 6.5 | `CarlssonExcess.jres_numeric_finite`, `CarlssonExcess.jres_numeric_asymptotic` | Proves all finite-prime (`p >= 32000`) and asymptotic (`p >= 10^12`) parameter inequalities feeding Theorem 6.4; the cohomological Betti deduction via Theorem 6.4 is not formalized. |
| Theorem 12.2 | `CarlssonExcess.exlw_law_minimax` | Proves existence of the universal probability law `μ` on a finite set `U` from the single-basis upper bound `hsingle`; the cohomological derivation of `hsingle` via Lemma 11.2 is not formalized. |
| Theorem 12.3 | `CarlssonExcess.exlw_measure_inv_moment` | Proves integrability of `t⁻¹` and the inverse-moment bound `(12.6)` from the integral bound `(12.5)` with `β ∈ [-1, 1)`; the weak-limit construction of `μ` and `π` from discrete laws is not formalized. |
| Theorem 12.5 | `CarlssonExcess.exlw_convex` | Proves all endpoint conclusions (`∫ t⁻¹ dμ = 2`, tilted probability measure of mean `1/2`, convex-order domination by `nuMeasure`, mean bounds `(12.10)`, and Dirac concentration at `1/2` when `w_1 = 1`) from the limiting integral inequality `hineq`; the weak-limit construction of `μ` and `π` yielding `hineq` is not formalized. |
| Corollary 12.6 | `CarlssonExcess.exlw_gain` | Proves `gain β ≤ C` from `hineq` and the tilted-tail chord bound `hchord`, `gain β ≤ 2`, strict excess `1 < gain β` whenever any `w_k > 0`, and `gain (1/2) = 2` when `w_1 = 1`; the weak-limit construction and rank-limit transfer via Theorem 12.4 are not formalized. |

### Not formalized in Lean (45 numbered results)

The remaining 45 numbered results are not formalized here: Section 3 (Theorems 3.1–3.3, 3.6; Corollaries 3.4, 3.5, 3.7), Section 4 except Lemma 4.6 (Theorems 4.1, 4.2; Corollary 4.3; Lemmas 4.4, 4.5, 4.7), Section 5 except Lemma 5.4 (Theorem 5.1; Corollary 5.2; Lemmas 5.3, 5.5), Theorem 6.4, Section 7 (Theorem 7.1; Corollary 7.2; Lemmas 7.3, 7.4), Section 8 (Theorem 8.1; Lemma 8.2; Corollary 8.3), Section 9 except Lemma 9.4 (Theorem 9.1; Corollaries 9.2, 9.3, 9.6; Lemma 9.5), Section 10 except Lemma 10.1 (Theorem 10.2; Corollaries 10.3, 10.4), Section 11 (Theorems 11.1, 11.6; Lemmas 11.2, 11.5; Corollaries 11.3, 11.4, 11.7), Theorem 12.4, and Section 13 (Theorem 13.1; Lemma 13.2; Corollaries 13.3, 13.4). See [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for a 1-to-1 table of all 58 numbered results.

## Assumptions and External Inputs

- Zero custom axioms are declared anywhere in this package.
- Every compared theorem in `RegistryChallenge.lean` uses only Lean's three standard axioms, verified by `PrintAxioms.lean` and Comparator.
- `CarlssonExcess/NilBase/` reuses 11 commuting-nilpotent foundation files from our companion paper in this series (cited in the manuscript as the arbitrary-action radical-layer paper); all 11 files are included directly here with zero `sorry` and zero custom axioms so this folder is completely self-contained.
- `CarlssonExcess/Nonvacuity.lean` compiles five explicit nonvacuity witnesses verifying that the core definitions (`augIdeal`, `simnWeight`, `distToInt`, `midpointNu`, `tiltedMeasure`) behave as intended on concrete examples.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a module-by-module reading guide and checker details.

## How to Verify

Install Lean 4 via `elan` (the toolchain `leanprover/lean4:v4.37.1` is pinned in `lean-toolchain`), then run from this `lean/` directory:

```bash
./scripts/check.sh
```

Expected final output: `Your solution is okay!` followed by `ALL CHECKS PASSED`, with exit code `0` and only Lean's three standard axioms reported by `PrintAxioms.lean`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`../LICENSE`](../LICENSE).
