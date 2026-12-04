# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** The exact checker-facing theorem now compiles in Lean 4.35.0 with the pinned official Mathlib revision, and all 469 axiom audits pass. Official-statement comparator replay is running; no Physics Commons platform acceptance is claimed. The broader open-ended classification of all structured ensembles is outside the theorem. The explicit numerical threshold and stronger limit toward one in PROOF.md are mathematical claims beyond the formal target.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Submission file](submission/Solution.lean): self-contained official-format proof, with the original theorem name and definitions.
- [Verified build and axiom audit](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47399265526), proof commit `ff76efe7845cf3ceab08960223210b56b0044299`: all 469 declared audit targets pass, including the full checker-facing theorem. Dependencies are restricted to `propext`, `Classical.choice`, `Quot.sound`.
- [Submission validation run](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47399281664): includes the same Lean `lake comparator` command and original definitions and statement. Comparator replay is not yet confirmed.
- The Lean theorem proves existence of a positive disorder threshold and convergence in probability to a packing fraction strictly above one half. It does not formalize the stronger numerical threshold or limit as disorder tends to zero claimed in PROOF.md.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions).
