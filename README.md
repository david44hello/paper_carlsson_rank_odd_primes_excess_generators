# In Detected-Product and Excess-Generator Regimes, Carlsson's (1986) Rank Conjecture Holds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/JFJFK.VLPBV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25839096  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25839095

## Abstract

Let p be an odd prime, let h ≥ 1, let E = (ℤ/p)^h, and let X be a connected nonempty finite free E-CW complex with ordinary mod-p cohomology M = H*(X; 𝔽_p) and group-algebra augmentation ideal J. Carlsson's (1986) rank conjecture predicts that the total mod-p Betti number satisfies dim_(𝔽_p) M ≥ 2^h without Poincaré duality or trivial-action hypotheses. We establish new sufficient conditions in two main directions that remove both cohomology-generation assumptions and rank cutoffs. First, suppose the first positive cohomology degree m is odd, the highest occupied degree is sm (1 ≤ s < h), and an E-invariant top-degree functional detects a product of s letters from an E-submodule W ⊆ H^m(X; 𝔽_p), with contraction kernel N ⊆ W and generated unital subalgebra Q ⊆ M. With no cohomology-generation, top-gap, integral-lift, or group-action hypothesis on W, we prove a modular restriction theorem for arbitrary 𝔽_p E-modules to small-codimension subgroups and deduce dim_(𝔽_p) Q ≥ 2^(s+1) (hence dim_(𝔽_p) M ≥ 2^h at s = h - 1) in every rank h whenever p ≥ 32000 and dim_(𝔽_p) N < (h - s)p/2000, and for all sufficiently large p whenever J^(⌊p - 26 p^(2/3)⌋) N = 0 regardless of dim_(𝔽_p) N; at smaller primes we also obtain explicit finite contraction-kernel bounds for p ≥ 7 (and a ℤ_(5)-liftable zero-kernel criterion at p = 5) under J^p W = 0, together with action-free quadratic (for N = 0, s = h - 1) and superexponential (for dim_(𝔽_p) N ≤ 7) rank bounds for sufficiently large p. Second, when M is generated as a unital algebra by its first positive group V = H^m(X; 𝔽_p) in odd degree m, with completely arbitrary E-action on V and no restriction on the highest occupied degree, we eliminate all rank caps and prove dim_(𝔽_p) M ≥ 2^h uniformly in h and m whenever p ≥ 32000 and dim_(𝔽_p) V < h + p^(5/3)/50 (or dim_(𝔽_p) V < h - 1 + p^(3/2) - 4p), and for every fixed ε > 0 and all sufficiently large primes p whenever dim_(𝔽_p) V < h + (∛61.02 - ε) p^(5/3) (where ∛61.02 ≈ 3.9369), while showing that any deficit dim_(𝔽_p) M < 2^h forces a cyclic subquotient of V over 𝔽̄_p with one-dimensional socle, dimension at least (∛61.02 - o(1)) p^(5/3), and simultaneous lower bounds across all radical layers, as well as single-radical-layer tests with no upper bound on dim_(𝔽_p) V and universal excess-degree probability laws (with a convex-order characterization at the ∛54 endpoint). The unrestricted odd-prime topological conjecture remains open.

## Contents

- `paper/carlsson_rank_odd_primes_excess_generators_v1.pdf`: the paper (v1, 69 pages).
- `paper/carlsson_rank_odd_primes_excess_generators_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 16:15:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
