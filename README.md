# PC-000830 — weak Gaussian disorder and species packing

A mathematical proof of the precise official target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the fraction of surviving species converges in probability to a deterministic limit strictly greater than one half. In fact, the limiting packing fraction approaches one as the disorder strength approaches zero. The proof also gives a conservative sufficient threshold σ₀ = 10⁻⁷ (not a sharp threshold).

- [Full mathematical proof](PROOF.md)
- [Chinese summary](SUMMARY_ZH.md)

**Status:** The exact checker-facing theorem now compiles in Lean 4.35.0 with the pinned official Mathlib revision, and all 469 axiom audits pass. GitHub Actions independently passed the Lean `lake comparator` with the original definitions and statement and the three permitted axioms, including kernel replay. No Physics Commons platform acceptance is claimed. The broader open-ended classification of all structured ensembles is outside the theorem. The explicit numerical threshold and stronger limit toward one in PROOF.md are mathematical claims beyond the formal target.

Problem: https://openrsi.foundation/openrsi-physics/#commons/p/PC-830

## Lean formalization

- Standalone development: [PC830Aux.lean](PC830Aux.lean), Lean and Mathlib pinned by the project configuration.
- [Submission file](submission/Solution.lean): self-contained official-format proof, with the original theorem name and definitions.
- [Successful complete verification](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47400250110), proof commit `7f31eb39efabd9b431cac0ab12ff99bfeea60167`: successful `lake build`, all 469 axiom audits (including the exact main theorem), original-statement comparator, and Lean kernel replay. The final theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.
- [Validated artifact](https://github.com/youn34756-ship-it/PC-000830/actions/runs/47400250110/artifacts/15877300721): contains the self-contained submission, comparator log and axiom audit log. The committed `submission/Solution.lean` is identical to the validated generated solution (submission commit `c5fbeb3f5d70495005d4b04ea9810e9cca9fc7e6`).
- Comparator output: `Lean default kernel accepts the solution` and `Your solution is okay!`.
- The Lean theorem proves existence of a positive disorder threshold and convergence in probability to a packing fraction strictly above one half. It does not formalize the stronger numerical threshold or limit as disorder tends to zero claimed in PROOF.md. This GitHub verification is not a Physics Commons platform verdict.
- [Current CI runs](https://github.com/youn34756-ship-it/PC-000830/actions).
