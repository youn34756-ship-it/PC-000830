# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** Complete mathematical argument for the precise checker target, pending independent scrutiny and Lean formalization. No checker pass is claimed. The broad open-ended classification of all structured ensembles is outside the theorem. The official gated challenge package is not included.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Verified snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47331713009): 160 audited theorems, successful `lake build`, all printed dependencies contained in `propext`, `Classical.choice`, `Quot.sound`. Includes the matrix Gordon comparison, finite signed-matrix equilibrium existence and resource uniqueness, exact interior slack-saddle recovery, the extended-real Sion saddle framework, and existence of the population saddle on the actual product standard Gaussian law.
- [Subsequent individual kernel checks](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47334455372) verify the weak-disorder reference estimates, both strict norm bounds, nonzero abundance, strict negative resource correlation, scalar cone multiplier, and pointwise positive-cone projection. This workflow was not a successful full build: the subsequent variational proofs still required fixes.
- Work in progress: exact resource and consumer Euler equations, strict Gaussian abundance correlation and multiplier removal, population slack saddle and localization, empirical approximation, and the official asymptotic theorem.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions). The official main theorem and official checker have **not** passed Lean verification. Auxiliary proof counts are not a measure of completion of the official theorem.
