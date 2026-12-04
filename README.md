# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** Complete mathematical argument for the precise checker target, pending independent scrutiny and Lean formalization. No checker pass is claimed. The broad open-ended classification of all structured ensembles is outside the theorem. The official gated challenge package is not included.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Verified snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47334730079), commit `92b275505168d87c0b6ca84dcc54da25ebb79b14`: 237 audited theorems, successful `lake build` (9048 jobs), all printed dependencies contained in `propext`, `Classical.choice`, `Quot.sound`. Includes the matrix Gordon comparison, finite signed-matrix equilibrium existence and resource uniqueness, exact interior slack-saddle recovery, the extended-real Sion saddle framework, the actual Gaussian population saddle, weak-disorder reference estimates and strict interiority, nonzero consumer abundance, strict negative resource correlation, the two population Euler equations including the auxiliary sign multiplier, and scalar abundance monotonicity.
- Subsequent work develops strict Gaussian abundance correlation and removal of the scalar sign multiplier. These new theorems are being checked by CI; they are not included in the verified snapshot above.
- Remaining: population signed slack saddle, strong localization, empirical approximation, and the official asymptotic theorem.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions). The official main theorem and official checker have **not** passed Lean verification. Auxiliary proof counts are not a measure of completion of the official theorem.
