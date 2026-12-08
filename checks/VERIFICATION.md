# Build and Axiom-Audit Verification Record

This record concerns the local verification performed on **7 December 2026** for the supplied `longRange1D` source snapshot. It was revised on **8 December 2026** to make its coverage and limitations explicit. The documentation revision does not change the Lean proofs or constitute a new compilation run.

The Lean formalization corroborates the results presented in the paper, but still requires careful independent checking of the formal statements, their hypotheses, and their correspondence with the physical models. Successful checks establish the recorded formal results under their stated hypotheses; they do not discharge the model and analytic inputs described in [ASSUMPTIONS.md](../docs/ASSUMPTIONS.md).

## Environment and source identity

| Item | Recorded value |
|---|---|
| Toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Lean commit | `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e` |
| Platform reported by Lean | `arm64-apple-darwin24.6.0` |
| Mathlib revision | `104616cfc1a7ce83fa467178135d6105ef2a5e54` |
| Project configuration | [lean-toolchain](../lean-toolchain), [lakefile.lean](../lakefile.lean), [lake-manifest.json](../lake-manifest.json) |
| Snapshot identity | [source-sha256.json](2026-12-07/source-sha256.json) |

The SHA-256 of that retained snapshot manifest is:

```text
c1afed2959f7d68613df7ea9518f4355704724ecbf511caefe57ee2bdb3a6aa7
```

The source was copied into a separate verification directory, excluding `.lake` and `.git`. Compilation started with an empty project build directory. Third-party dependencies and their compiled artifacts were reused from an earlier local build after checking that the complete `lake-manifest.json` matched. Mathlib was not downloaded afresh or rebuilt from source in this run.

The copied source files and the supplied originals matched the snapshot manifest at completion. A read-only comparison on 8 December also found no changes before preparing these revised documents.

The manifest identifies the **pre-revision snapshot**, including its earlier documentation. The four revised publication documents intentionally differ from their entries in that manifest. It is not a checksum manifest of the final release package. No release commit or GitHub run is certified by this record.

## Recorded checks

| Command | Exit status | Outcome |
|---|---|---|
| `python3 scripts/check_layout.py` | 0 | All 104 proof files matched the bundled manifest; all 124 publication modules were reachable from the default target. |
| `lake build` | 0 | Build completed successfully: 6,868 jobs. |
| `lake env lean Paper/AxiomAudit.lean` | 0 | All 17 guarded certificate checks passed. |
| `lake env lean ../FullPublicAudit.lean` | 0 | Supplementary audit of 51 imported `Publication` declarations passed. |

The full build reported **0 error lines**, **0 `sorry` warning lines**, and **257 other warning lines**, including deprecation, module-system, and unused-variable notices. Thus it was successful, but not warning-free. The number of build jobs includes dependency and build-artifact tasks; it is not a count of theorems.

Evidence retained from the run:

- [fresh-build.log](2026-12-07/fresh-build.log): complete source-build output.
- [axiom-audit.log](2026-12-07/axiom-audit.log): successful guarded audit; an empty log is expected when all message guards match.
- [full-public-audit.log](2026-12-07/full-public-audit.log): the supplementary namespace audit's result.
- [FullPublicAudit.lean.txt](2026-12-07/FullPublicAudit.lean.txt): exact successful supplementary audit program, retained as text rather than added to the publication module graph.
- [source-sha256.json](2026-12-07/source-sha256.json): hashes of the checked source snapshot.

The older `checks/build.log`, if retained, is not the evidence for this dated run.

## Build and audit coverage

The publication import graph contains 124 project modules:

- 104 modules in the ten proof-library namespaces under `Proofs/`;
- 18 modules under `Paper/`;
- `MainResults.lean` and `Publication.lean`.

The configuration file `lakefile.lean` and the supplementary audit program are not part of this count. [scripts/check_layout.py](../scripts/check_layout.py) checks the source locations named above and their reachability from [Publication.lean](../Publication.lean). New source locations require corresponding coverage checks.

The 17 designated certificates checked by [Paper/AxiomAudit.lean](../Paper/AxiomAudit.lean) are the following names, all prefixed by `Publication.`:

```text
theorem1
theorem1_thermodynamic_limit
theorem1_concrete_spin_chain
theorem2
theorem3
theorem4
theorem5
theorem6
theorem7
theorem7_rate_exponential
theorem7_rate_algebraic
theorem7_rate_twoBody
theorem7_rate_exponential_unconditional
theorem7_rate_algebraic_unconditional
theorem7_rate_twoBody_unconditional
theorem8
theorem8_parameter_choice
```

These guarded checks reported exactly `[propext, Classical.choice, Quot.sound]` for their transitive axiom dependencies. They exclude `sorryAx` and any other axiom from those dependencies. A check of selected certificates is not a blanket audit of every declaration in all imported namespaces.

The supplementary program imported `MainResults`, enumerated all 51 declarations whose names start with `Publication`, and used Lean's `collectAxioms` to check their transitive dependencies against the same three-axiom allowlist. It checked the declarations available in that imported namespace, including statement definitions, aliases, and helpers. It did not independently verify every declaration in Mathlib.

Both kinds of axiom audit leave ordinary theorem hypotheses in place. In particular, they do not construct `QTO.Chain`, `QBPType`, `Hastings`, or `BlockRepresentation` for the physical Hamiltonians, nor prove the assumed `VitaliPorter` statement.

## Repeat the checks

From the repository root with the pinned toolchain available:

```bash
lake exe cache get
python3 scripts/check_layout.py
lake build
lake env lean Paper/AxiomAudit.lean
```

To repeat the supplementary audit, save the retained `FullPublicAudit.lean.txt` as a file named `FullPublicAudit.lean` outside the project, then run from the project root:

```bash
lake env lean /path/to/FullPublicAudit.lean
```

It should report the number of declarations inspected and fail if it finds an axiom outside the allowlist. That count may change when the public interface changes.

For an additional kernel replay with this pinned toolchain:

```bash
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Publication
```

This last command was **not run** in the recorded verification. The `--fresh` argument matters because `Publication.lean` itself consists of imports: fresh mode replays its imported environment rather than only declarations defined directly in the root module. It uses Lean's kernel and is not an independent kernel implementation. Keep the separate axiom checks.

## Checks not established by this record

This local record does not establish:

- successful GitHub-hosted CI for a release commit;
- a fresh source build of Mathlib;
- an additional kernel replay or verification by an independent kernel;
- end-to-end correspondence between the formal interfaces and the physical Hamiltonians;
- compilation and visual inspection of the complete LaTeX manuscript.

Before release, run the checks on the final source revision, record the exact commit and CI run, and archive their evidence. Continue reviewing the theorem statements and remaining hypotheses as described in [ASSUMPTIONS.md](../docs/ASSUMPTIONS.md).

