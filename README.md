# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** Complete mathematical argument for the precise checker target, pending independent scrutiny and Lean formalization. No checker pass is claimed. The broad open-ended classification of all structured ensembles is outside the theorem. The official gated challenge package is not included.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Verified snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47340783573), commit `4b585f22aa020410199c3bf8bdb6925fcf016968`: 294 audited declarations, successful `lake build` (9048 jobs), with printed axiom dependencies restricted to `propext`, `Classical.choice`, `Quot.sound`. Includes the matrix Gordon comparison, finite signed-matrix equilibrium existence and resource uniqueness, the actual Gaussian population saddle and strict norm interiority, exact population Euler equations, global signed slack saddle, forward and reverse population localization, complementary population support and convergence of continuous support cutoffs, Gaussian anti-concentration and square-integrable tail bounds.
- Subsequent [kernel checks](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47341551375) establish the uniform weak-disorder noise bounds and the exact energy of a constant resource; that run did not pass the whole build. Work in progress includes the weak-disorder majority packing estimate and the exact finite-array embedding into Gaussian L². The new majority-packing route establishes existence of a positive threshold, without claiming to verify the explicit numerical threshold in PROOF.md.
- Remaining: existence and convergence of accurate empirical partitions, approximation of test functions, finite random matrix localization and probability transfer, and assembly of the official asymptotic theorem.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions). The official main theorem and official checker have **not** passed Lean verification. Auxiliary proof counts are not a measure of completion of the official theorem.
