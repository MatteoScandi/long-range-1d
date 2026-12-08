# Lean 4 Certificates: Statistical Mechanics of One-Dimensional Long Range Quantum Systems

This repository accompanies the paper by **Matteo Scandi and Álvaro M. Alhambra**, *Statistical Mechanics of One-Dimensional Long Range Quantum Systems: Complex Time Evolution and Transfer Operators*.

The Lean formalization corroborates the results presented in the paper, but still requires careful independent checking of the formal statements, their hypotheses, and their correspondence with the physical models. It provides machine-checked proofs of estimates and abstract implications associated with Theorems 1–8 and their supporting arguments. Several physical-model constructions and analytical prerequisites remain explicit inputs. The certificates therefore do not yet constitute an unconditional, end-to-end formalization of all the physical claims.

In particular, names ending in `_unconditional` refer to the removal of specified auxiliary admissibility or smallness assumptions. They do not mean that the physical-model interfaces have been constructed. The Araki–Kishimoto KMS uniqueness theorem is not formalized here.

## Start here

- [MainResults.lean](MainResults.lean): documented entry points and theorem aliases.
- [Paper/Statements/](Paper/Statements/): the exact proposition bundles, including their hypotheses.
- [Paper/Proofs/](Paper/Proofs/): proofs assembling those bundles from the supporting libraries.
- [docs/ASSUMPTIONS.md](docs/ASSUMPTIONS.md): what is proved and what remains an input.
- [docs/THEOREM_MAP.md](docs/THEOREM_MAP.md): detailed manuscript-to-declaration index.
- [checks/VERIFICATION.md](checks/VERIFICATION.md): recorded checks, their scope, and how to repeat them.

The Lean signatures and definitions determine the formal results. Descriptive names and comments, including historical library notes, should be read subject to those signatures and the scope documented in `ASSUMPTIONS.md`.

## Verification

The project pins:

- Lean: `leanprover/lean4:v4.36.0-rc1`.
- Mathlib: `104616cfc1a7ce83fa467178135d6105ef2a5e54`.

With Lean's `elan` toolchain manager installed, run from the repository root:

```bash
lake exe cache get
python3 scripts/check_layout.py
lake build
lake env lean Paper/AxiomAudit.lean
```

The default target [Publication.lean](Publication.lean) imports the 124 project modules in the publication build. The layout check verifies that these modules are reachable and that the 104 files in `Proofs/` match the bundled SHA-256 manifest. Matching hashes establishes file integrity relative to that manifest; it does not establish mathematical correctness.

A local source rebuild on **7 December 2026** completed successfully, with no errors and no `sorry` warnings. The 17 guarded checks in [Paper/AxiomAudit.lean](Paper/AxiomAudit.lean) passed. A separate audit of the 51 declarations in the imported `Publication` namespace also passed. Their transitive axiom dependencies were confined to `propext`, `Classical.choice`, and `Quot.sound`.

The rebuild used an empty project build directory and matching cached third-party dependencies. It produced 257 other warning lines. This record is not a claim that Mathlib was rebuilt from source, that an independent kernel was used, or that a GitHub-hosted run has passed. See the [verification record](checks/VERIFICATION.md) and its retained evidence.

An axiom audit detects dependencies such as `sorryAx` and additional global axioms. It does not discharge ordinary theorem hypotheses or prove that a supplied structure represents the intended Hamiltonian.

## Manuscript-to-Lean summary

The following table describes the formal certificates under their stated hypotheses. It is not a claim that every physical-model instantiation has been completed.

| Manuscript result | Designated certificate in `Publication` | Formal content and scope |
|---|---|---|
| Theorem 1 / Result 1 | `theorem1` | Entire majorant, evolution bounds, and truncation/locality estimates in the stated quasi-local algebra setting. |
| Theorem 1 / Appendix A | `theorem1_thermodynamic_limit` | The k-body extension and entire thermodynamic-limit evolution under the hypotheses of the limit theorem. |
| Finite-volume example for Theorem 1 | `theorem1_concrete_spin_chain` | A complex matrix realization with diagonal local subalgebras and local occupation projections; not the full local quantum-spin net. |
| Theorem 2 | `theorem2` | Quasi-exponential finite-disk/locality estimates and dyadic-tree generating-function divergence. |
| Theorem 3 / Result 2 | `theorem3` | Norm-divergence certificates for the specified dyadic matrix model, including complex and rescaled versions with their respective thresholds. |
| Theorem 4 | `theorem4` | Gibbs-limit convergence, uniqueness of the normalized transfer eigenfunctional, block-size compatibility, a shift-invariant limiting functional, and normalized log-partition-function convergence, given the QTO interfaces. |
| Theorem 5 | `theorem5` | A Perron–Frobenius eigenpair obtained through norm-Cauchy iteration under the transfer-operator hypotheses. |
| Theorem 6 | `theorem6` | Convergence of normalized transfer-operator powers under the stated hypotheses. |
| Theorem 7 / Result 4 | `theorem7`, `theorem7_rate_*`, `theorem7_rate_*_unconditional` | Correlation estimates and decay rates; the latter certificates discharge auxiliary thresholds while retaining model and profile hypotheses. |
| Theorem 8 / Result 3 | `theorem8`, `theorem8_parameter_choice` | Holomorphic normalized log-partition-function limits given a block representation and Vitali–Porter input; the Fekete component derives real-slice convergence from explicit subadditivity and lower-bound hypotheses. |
| Appendix B | `LiebRobinson.lieb_robinson_1D`, `PowerLaw.lieb_robinson_powerLaw`, `TwoBody.Model.lieb_robinson_B40`, `LRNotes.row*` | Finite-volume Lieb–Robinson and filter estimates under their model assumptions; probability averages over local unitaries are treated, while identification with normalized partial traces remains a separate obligation. |

## Repository organization

```text
MainResults.lean                 Reader entry points
Publication.lean                 Default build target
Paper/Statements/Theorem1..8.lean Formal proposition bundles
Paper/Proofs/Theorem1..8.lean     Proofs of those bundles
Paper/CorrelationRates.lean       Quantitative rate certificates
Paper/AxiomAudit.lean             17 guarded certificate audits
Proofs/                          104 supporting proof modules
docs/ASSUMPTIONS.md               Formalization scope and remaining inputs
docs/THEOREM_MAP.md               Manuscript-to-declaration index
docs/LeanCertificates.tex         Appendix fragment for the manuscript
docs/source-manifest.json         Bundled proof-file hashes
checks/VERIFICATION.md            Verification record and procedure
checks/2026-12-07/                Retained local verification evidence
scripts/check_layout.py           Integrity and import-coverage check
```

The ten proof-library namespaces are `Thm1`, `Thm2`, `Thm3`, `KBody`, `QTO`, `Analytic`, `LiebRobinson`, `PowerLaw`, `TwoBody`, and `LRNotes`.

The appendix is a LaTeX fragment using the manuscript's macros, references, and bibliography; it must be compiled within the complete manuscript. Before a publication release, bind the verification evidence to the exact release commit, repeat the automated checks, and review the correspondence between the paper and the formal statements.

