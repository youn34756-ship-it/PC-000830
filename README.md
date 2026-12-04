# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** Complete mathematical argument for the precise checker target, pending independent scrutiny and Lean formalization. No checker pass is claimed. The broad open-ended classification of all structured ensembles is outside the theorem. The official gated challenge package is not included.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Verified snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47314745123): 85 audited theorems, successful `lake build`, all printed dependencies contained in `propext`, `Classical.choice`, `Quot.sound`. Includes `gordonMatrixLowerTailComparison`, the one-sided Gaussian matrix comparison with factor two for actual independent matrix and auxiliary Gaussian laws on compact index spaces.
- Subsequent commits prove finite signed-matrix equilibrium existence via a log-dual maximization argument. Those proofs are under CI verification. The population-saddle and random-matrix asymptotics still require complete formalization.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions). The official main theorem and official checker have **not** passed Lean verification. Auxiliary proof counts are not a measure of completion of the official theorem.
