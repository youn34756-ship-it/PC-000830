# PC-000830 — work log

## Scope
The target is the registered theorem `pc000830_weak_disorder_packing`, for the original identity-specialist signed Gaussian ensemble at fixed sufficiently small positive disorder, with constant supply, dilution, and maintenance. The broad classification question is outside the formal target. See PROOF.md for the mathematical argument.

## Development
- Established deterministic mass balance, equilibrium conditions, compact saddle formulation and the two support cutoffs.
- Developed the Gaussian comparison in both optimization directions, the population saddle construction, empirical approximations and probability-transfer lemmas.
- Established the full-rank Gaussian matrix event, recovery of the untruncated uninvadable equilibrium and convergence of the exact strict-positive support count.
- Assembled the standalone target and the exact checker-facing theorem with its original definitions.
- GitHub Actions runs 183–197 exposed syntax, elaboration and measure-union proof errors; the proof was revised using the actual build diagnostics.
- Runs 198–199 compiled the entire proof and passed 469 axiom audits, but the comparator reported a strict constant mismatch at `PC000830.growthRate`. The unchanged reference definitions were moved ahead of the auxiliary development, fixing elaboration consistency.
- Runs 200 and 201 completed successfully, including full compilation, all 469 axiom audits, statement/definition comparison and kernel replay. Run 200 output: `Lean default kernel accepts the solution` and `Your solution is okay!`.

## Reproduction
Lean: v4.35.0. Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Commands actually run in GitHub Actions:
```sh
lake update
lake exe cache get
lake build
lake env lean PC830Aux.lean
lake comparator --config=comparator.json
```
The workflow generates an independent reference statement and the single-file submission, and permits only `propext`, `Quot.sound`, and `Classical.choice`. See .github/workflows/lean.yml for the exact configuration.

- Successful run 200: https://github.com/youn34756-ship-it/PC-000830/actions/runs/47400250110
- Successful run 201: https://github.com/youn34756-ship-it/PC-000830/actions/runs/47400265184
- Submission commit: `c5fbeb3f5d70495005d4b04ea9810e9cca9fc7e6`
- Submission Git blob: `0fe4464d944eb32afc6b0ad25e24759c276b9da8`
- Solution size: 632643 bytes.
- Actual complete comparator output is in check_output.txt. The original checker Python wrapper requires a prebuilt /opt/lean-env and was not run locally; no official JSON verdict or platform acceptance is claimed. The platform will run its original checker on a fresh copy.

## Tools and sources
ChatGPT (GPT-6.2), Lean 4, Mathlib, GitHub Actions and Lean comparator. The original task package was supplied by the contributor and is not redistributed. Scientific background: Cui et al., PRL 125, 048101 (2020), https://pmc.ncbi.nlm.nih.gov/articles/PMC8999492/ ; Cui et al., PRE 104, 034416 (2021), https://doi.org/10.1103/PhysRevE.104.034416 ; Thrampoulidis et al., arXiv:1408.4837, https://arxiv.org/abs/1408.4837 . The comparison argument is proved within the formal development.
