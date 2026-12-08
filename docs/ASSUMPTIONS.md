# Formalization Scope and Remaining Hypotheses

The Lean formalization corroborates the results presented in the paper, but still requires careful independent checking of the formal statements, their hypotheses, and their correspondence with the physical models. The repository proves formal estimates and abstract implications. Several model constructions and analytical prerequisites remain inputs; the certificates do not yet constitute an unconditional, end-to-end formalization of all the physical claims.

This document distinguishes proved implications, discharged auxiliary conditions, and remaining mathematical obligations. The remaining obligations are not all routine infrastructure: some supply substantive estimates or connect independently formalized parts of the argument.

## Logical dependencies and mathematical hypotheses

The local verification on 7 December 2026 passed both the 17 guarded certificate checks in [Paper/AxiomAudit.lean](../Paper/AxiomAudit.lean) and a supplementary audit of 51 imported `Publication` declarations. Their transitive axiom dependencies were confined to:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

See [VERIFICATION.md](../checks/VERIFICATION.md) for the exact coverage and evidence.

These checks exclude `sorryAx` and additional global axioms from the audited proof dependencies. They do not eliminate ordinary hypotheses. A structure can contain fields that assert factorization, bounds, or convergence. A theorem taking that structure as an argument proves an implication conditional on all those fields.

## 1. Complex-time estimates and concrete examples

### Majorant, locality, and the thermodynamic limit

The `Thm1` library proves the analytic majorant and evolution/truncation estimates in its stated quasi-local algebra setting. In particular, `Thm1.Bξℂ_analyticAt` establishes analyticity of the majorant at every complex argument.

The `KBody` library proves the k-body estimates and the thermodynamic-limit conclusion exposed by `Publication.theorem1_thermodynamic_limit`, under the algebraic, locality, interaction, and completeness hypotheses appearing in its signature. These are formal theorems about supplied mathematical data; applying them to the intended spin system requires an appropriate realization of those data.

### Scope of the finite-volume realization

In [Proofs/Thm3/Main.lean](../Proofs/Thm3/Main.lean), `Thm3.spinChainQuasiLocal` uses a finite-dimensional complex matrix algebra with its operator norm. However, the local subalgebras defined through `IsSpinDiagLocal` and `spinLocalSubalgebra` consist of diagonal matrices with the specified configuration dependence. The certificate includes membership of occupation projections in their single-site subalgebras.

Thus the ambient algebra is noncommutative, but the specified local observable algebras are diagonal. This example does not construct the full local matrix algebras of a general quantum spin chain, and it is not an infinite half-chain `QTO.Chain` realization.

This limitation concerns the `spinChainQuasiLocal` construction. The separate dyadic matrix-model divergence results in `Publication.theorem3` have their own explicit definitions and hypotheses. Their real, complex, and unit-norm-rescaled versions should be read with their respective thresholds.

### Quasi-exponential estimates

`Publication.theorem2` combines finite-disk/locality estimates with dyadic-tree lower bounds and divergence of the specified generating function. As elsewhere, the formal statement fixes the interaction assumptions, parameter ranges, and normalization.

## 2. Transfer operators, Gibbs limits, and rates

### Proved implications

Given the stated `QTO` data, the library proves cone invariance, a Perron–Frobenius eigenpair through norm-Cauchy iteration, projective contraction, convergence of normalized powers, and correlation estimates.

The positive-map interface in [Proofs/QTO/PMap.lean](../Proofs/QTO/PMap.lean) specifies positivity and compatibility with the star operation. Complete positivity is not a field of that interface. Descriptions of what this layer verifies should therefore refer to positive maps, and to unitality where it is supplied or proved.

For [Theorem4Statement](../Paper/Statements/Theorem4.lean), the conclusions include convergence of the supplied finite-volume Gibbs functionals, uniqueness among normalized continuous transfer eigenfunctionals, and convergence of normalized log-partition functions. Compatibility of suitable transfer data for consecutive block sizes also yields a shift-invariant limiting functional `ωZ`.

The formal `ωZ` is a functional on the supplied ambient algebra `𝔄`. Identifying that algebra and functional with the paper's physical two-sided spin-chain state is a model-construction obligation; the symbol's name does not perform that identification.

### What the auxiliary admissibility results remove

`QTO.eventually_admissible` establishes eventual admissibility for a nonnegative, antitone, summable profile `Ξ` and `K ≥ 1`. For sufficiently large `ℓ` and `N ≥ 2ℓ + 1`, the relevant `Standing` and `Thresh` conditions follow for the supplied transfer data.

The rate results in [Paper/CorrelationRates.lean](../Paper/CorrelationRates.lean) additionally discharge the specified rate-smallness conditions. Their remaining inputs differ:

| Certificate suffix | Remaining profile inputs, besides the model data and parameter conditions |
|---|---|
| `exponential_unconditional` | An exact profile `Ξ(x) = c₀ exp(-νx)`, with `c₀ ≥ 0` and `ν > 0`; summability is derived. |
| `algebraic_unconditional` | Nonnegativity, antitonicity, **summability**, and the stated algebraic profile bound. |
| `twoBody_unconditional` | Nonnegativity, antitonicity, **summability**, and the stated two-body profile bound. |

All three still quantify over a supplied `C : QTO.Chain` and `q : QTO.QBPType`. They do not construct QBP data from a Hamiltonian. In this repository, “unconditional” in these identifiers means independent of the particular auxiliary thresholds discharged by the theorem. In particular, the two-body theorem's actual signature retains `hΞs : Summable Ξ`, regardless of the older comment above it.

### Model and compatibility inputs

The following structures carry mathematical content that must be established for the intended physical model:

- [QTO.Chain](../Proofs/QTO/Chain.lean): local algebras, conditional expectations, shifts, and weighted slice data with their specified properties.
- [QTO.QBPType](../Proofs/QTO/Cone.lean): dressing operators and the localization/approximation estimates in its fields.
- [QTO.Flow](../Proofs/QTO/TOE.lean): differentiable solutions of the specified operator ODEs. Bounds proved from such flows do not by themselves prove their existence.
- [QTO.Gibbs and QTO.Hastings](../Proofs/QTO/FiniteVolume.lean): finite-volume data, transfer/Gibbs compatibility, and the approximation control encoded by their fields.

The constructions and identities needed to provide these inputs for the physical Hamiltonians are not all assembled in the repository. This statement concerns the supplied formalization; it is not a claim about the absence of every relevant theorem from Mathlib.

### Non-vacuity and KMS uniqueness

[QTO.Model.nonvacuous](../Proofs/QTO/Model.lean) supplies a scalar example on `ℂ`. It establishes satisfiability of the relevant interfaces in that example. It does not construct an interacting noncommutative spin chain.

The Araki–Kishimoto KMS uniqueness theorem and the identification with the physical KMS state remain external to this formalization. Uniqueness of a normalized transfer eigenfunctional or of a limit of the supplied Gibbs sequence is not, on its own, uniqueness among all KMS states.

## 3. Lieb–Robinson bounds and averaging

The `LiebRobinson`, `PowerLaw`, and `TwoBody` libraries contain finite-volume bounds for the three decay regimes under their stated model assumptions. The `LRNotes` library develops averaging and thermal-filter estimates.

Despite the name `LRNotes.haarDepol`, the construction in [Proofs/LRNotes/Haar.lean](../Proofs/LRNotes/Haar.lean) uses a supplied probability measure supported on the specified local unitaries. It does not by itself establish the Haar invariance or the normalized-partial-trace identification required for the physical interpretation. Providing those identifications and matching the resulting rates to the physical QBP data remain separate obligations.

## 4. Analyticity and the remaining connections

### Proved analytic components

The `Analytic` library contains proofs of the star-ordered expansions, the Gibbs Hölder estimate, Kotecký–Preiss results, parameter-selection lemmas, and a Fekete convergence theorem, under their respective hypotheses.

The single-spacer estimates in [Proofs/Analytic/OneSpacer.lean](../Proofs/Analytic/OneSpacer.lean) take clustering, localization/decay, and master-inequality inputs. Their presence alongside QTO and Lieb–Robinson certificates does not establish that these inputs have been instantiated from those certificates for the physical model.

### Block representation

[Analytic.Main.BlockRepresentation](../Proofs/Analytic/Main.lean) supplies, among other fields:

- holomorphic prefactors and activities, with the stipulated logarithm bounds;
- the partition-function factorization;
- activity product bounds;
- the per-block Kotecký–Preiss smallness estimate.

Constructing this structure for the physical partition functions includes substantial mathematical obligations. It is more than tensor-product notation or bookkeeping. The separately proved expansion, Hölder, spacer, and parameter-selection lemmas do not automatically supply this structure without an explicit connection.

### Two forms of the Theorem 8 conclusion

[Theorem8Statement](../Paper/Statements/Theorem8.lean) has two conjuncts:

1. Given a block representation, positivity/reality on the real slice, convergence there, and `VitaliPorter`, it proves normalized holomorphic logarithms and locally uniform convergence to a holomorphic limit.
2. Given the same representation, positivity/reality, and `VitaliPorter`, it derives the real-slice convergence by Fekete from explicit approximate-subadditivity and linear-lower-bound hypotheses for `D.Z`.

For the second conjunct, writing `aₙ(x) = log Re(D.Z n x)`, the supplied inequalities are

```text
aₘ₊ₙ(x) ≤ aₘ(x) + aₙ(x) + K(x)
-c(x) n ≤ aₙ(x).
```

The proof applies Fekete to these hypotheses; it does not derive them for the physical partition functions merely by invoking QBP.

### Vitali–Porter input and physical free energy

`Analytic.Main.VitaliPorter U Uᵣ` is an explicit theorem-shaped hypothesis about convergence of holomorphic functions. The current formalization assumes it for the chosen domain and real slice. The domain, uniqueness-set, and dimensional conditions needed for a physical instantiation must be justified.

The formal conclusion concerns limits of holomorphic logarithms divided by the index `n`. Matching `n` to physical volume, identifying `D.Z` with the Hamiltonian partition functions, and applying the paper's free-energy normalization are part of the correspondence review.

## 5. Interpretation for publication

These are checked proofs of the stated formal implications, with explicit remaining hypotheses. An end-to-end formal derivation from the paper's spin-Hamiltonian assumptions would additionally supply the intended observable algebras and states, construct the required QBP and Gibbs data, establish the polymer representation and its bounds, connect the real-slice and spacer estimates, and discharge the applicable analytic convergence input.

Compilation and axiom audits are valuable evidence for the formal proofs. Independent review of the definitions, hypotheses, normalizations, and physical-model connections remains necessary.

