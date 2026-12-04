# PC-000830 — weak Gaussian disorder and species packing

A complete Lean proof of the registered target `pc000830_weak_disorder_packing`: at each fixed sufficiently small positive Gaussian disorder strength, the packing fraction of an uninvadable equilibrium converges in probability to a deterministic limit strictly greater than one half, with full rank and equilibrium existence holding with probability tending to one. The accompanying mathematical manuscript also claims stronger conclusions, which are not part of the validated formal theorem.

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

## Official submission materials

- [submission/Solution.lean](submission/Solution.lean): the only file read by the PC-830 checker.
- [check_output.txt](check_output.txt): actual complete successful standalone comparator output, plus the final axiom audit.
- [log.md](log.md): development history, corrections and reproducibility record.
- [README.md](README.md): result, scope and verification.

## Reproduction

With Lean v4.35.0 and the pinned Mathlib revision, run `lake update`, `lake exe cache get`, `lake build` and `lake env lean PC830Aux.lean`. The reproducible standalone comparator setup and command are in [.github/workflows/lean.yml](.github/workflows/lean.yml). Runs 200 and 201 both passed. For the original Python wrapper, use the authorized PC-000830 task package and its prescribed Lean environment, and execute `python3 -I /path/to/PC-000830/tests/verifier/check.py "$PWD/submission"`. The actual official wrapper was not run in this session; its JSON verdict is pending platform verification. No gated task package is redistributed.

## References

- [Physics Commons PC-830](https://openrsi.foundation/openrsi-physics/#commons/p/PC-830), original task and registered theorem.
- Cui, Marsland and Mehta, Phys. Rev. Lett. 125, 048101 (2020), https://pmc.ncbi.nlm.nih.gov/articles/PMC8999492/
- Cui, Marsland and Mehta, Phys. Rev. E 104, 034416 (2021), https://doi.org/10.1103/PhysRevE.104.034416
- Thrampoulidis, Oymak and Hassibi, arXiv:1408.4837, https://arxiv.org/abs/1408.4837
