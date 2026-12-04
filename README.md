# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** Complete mathematical argument for the precise checker target, pending independent scrutiny and Lean formalization. No checker pass is claimed. The broad open-ended classification of all structured ensembles is outside the theorem. The official gated challenge package is not included.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Verified snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47346139347), commit `73b570c5d782683835e6b6018453c9cb03bfe20f`: 339 audited declarations; successful `lake build` and axiom audit with dependencies restricted to `propext`, `Classical.choice`, `Quot.sound`. Extends the previous [314-declaration snapshot](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47342279658) with exact arbitrary-mass Gaussian slicing, finite disjoint allocation, equal-mass partitions and maximal label matching, unmatched-mass and L² error bounds, sequential forward localization, support-cutoff continuity, the strong law for the countable Gaussian product, and exact finite-prefix laws. The verified population majority theorem establishes a positive threshold, not the explicit numerical threshold or stronger limit of one in PROOF.md.
- Work in progress: simultaneous simple-function approximation on matched partitions, asymptotic auxiliary value and gap estimates, finite random matrix probability transfer, and final official theorem assembly. The gated official package is not part of this repository.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions). The official main theorem and official checker have **not** passed Lean verification. Auxiliary proof counts are not a measure of completion of the official theorem.
