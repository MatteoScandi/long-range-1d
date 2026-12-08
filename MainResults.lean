import Paper.Proofs.Theorem1
import Paper.Proofs.Theorem2
import Paper.Proofs.Theorem3
import Paper.Proofs.Theorem4
import Paper.Proofs.Theorem5
import Paper.Proofs.Theorem6
import Paper.Proofs.Theorem7
import Paper.Proofs.Theorem8
import Paper.CorrelationRates

/-!
# Main Formalized Results: 1D Long-Range Quantum Statistical Mechanics

This file is the single, self-contained, human-readable entry point for the Lean 4 formalization
accompanying the manuscript:

> **Matteo Scandi and Álvaro M. Alhambra**,
> *"Statistical Mechanics of One-Dimensional Long Range Quantum Systems:
> Complex Time Evolution and Transfer Operators"*

Every declaration imported and re-exposed here is machine-checked in Lean 4
(`leanprover/lean4:v4.36.0-rc1`) on top of Mathlib (`104616cfc1a7ce83fa467178135d6105ef2a5e54`),
contains **zero `sorry`**, and is verified in `Paper/AxiomAudit.lean` to depend exclusively on
Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Physical and Mathematical Overview

A classic result of Araki (1969) proves the absence of finite-temperature phase transitions in
short-range 1D quantum spin chains by constructing a transfer operator from imaginary-time
Dyson expansionals `E_{(n,a)} = e^{-β H_{[1,a]}/2} e^{β (H_{[1,n]} + H_{[n+1,a]})/2}`, whose
control relies on the **entireness of complex time evolution**
`τ_z(Q) = e^{izH} Q e^{-izH}` (`z ∈ ℂ`) in the thermodynamic limit.

Whether complex time evolution remains entire—and whether thermal phase transitions remain absent
at all temperatures—for **long-range** 1D quantum systems with interactions decaying as `F(r)`
was previously open. This formalization certifies the manuscript's complete resolution of both
questions, revealing a sharp, purely quantum structural divide:

1. **Threshold for complex time evolution (§III & Appendix A — Theorems 1, 2, 3)**:
   - *Exponential decay (`F(r) ≤ e^{-ξ(r-1)}`, `ξ > 0`)*: Complex time evolution `τ_z^Λ(Q)` is
     uniformly bounded across all volumes by an entire majorant `𝓑_ξ`, admits exponentially
     accurate Dyson-order and spatial truncations (**Theorem 1** / **Result 1**), and converges
     uniformly on compact disks of `ℂ` as `Λ → ℤ` to an entire infinite-volume dynamics `τ_z^∞(Q)`,
     including for general `k`-body interactions (**Appendix A**).
   - *Sub-exponential / quasi-exponential decay (`F(r) = e^{-ξ r^ε}`, `0 < ε < 1`)*: Although
     `τ_z^Λ(Q)` remains analytic inside a finite disk `|z| < ε ξ^{1/ε} / (4 M Γ(1/ε))`, the
     infinite-volume cluster generating function `𝒯_{ξ,ε}` diverges outside a finite radius
     (**Theorem 2**). Crucially, this is not merely an artifact of the cluster bound: for an
     explicit translation-invariant dyadic 1D qubit Hamiltonian, `‖τ_{-is}^{[-2^k, 2^k]}(X_0)‖`
     genuinely diverges as `k → ∞` for `|s| ≥ 2 e^{ξ c_ε}` (**Theorem 3** / **Result 2**). Thus
     Araki's expansional transfer-operator method breaks down beyond exponential decay.

2. **Quantum Belief Propagation (QBP) transfer operator, thermodynamic limit, and clustering
   (§IV & Appendices B, C — Theorems 4, 5, 6, 7)**:
   - To bypass imaginary-time expansionals, the transfer operator `ℒ_{(N,a)}` is constructed using
     Hastings's **Quantum Belief Propagation** dressing operator `Φ_{(N,a)}`, whose generator
     integrates **real-time** Heisenberg evolution against a rapidly decaying thermal filter `f_β(t)`.
     Consequently, standard real-time Lieb–Robinson bounds (**Appendix B**) control `Φ_{(N,a)}`
     at *all* inverse temperatures `β > 0` whenever the surface energy across a cut is finite
     (`F₁ = ∑_{r ≥ 1} r F(r) < ∞`, i.e., `α > 2` for power laws `F(r) = O(r^{-α})`).
   - Unlike Araki's transfer operator, the QBP transfer operator is **non-compositional**
     (`ℒ_N^n ≠ ℒ_{nN}`), ruling out direct spectral-gap control of `ℒ_N^n`. Adapting Ruelle's
     cone method to non-commuting `C*`-algebras, `ℒ_N` preserves a Ruelle cone `𝒞(A⃗)` of positive
     operators, contracts Hilbert's projective oscillation via tilted unital CP maps (**Appendix C**,
     **Lemma 4**), admits a constructive Perron–Frobenius eigenpair `(h, μ_N)` and eigenstate `ρ_H`
     (**Theorem 5**), satisfies norm convergence `μ_N^{-n} ℒ_N^n(Q) → ρ_H(Q) h_N` (**Theorem 6**),
     yields existence and uniqueness of the infinite-volume Gibbs state `ω_β^ℤ` and free-energy
     density `(-β) ℱ_β = (1/N) log μ_N` (**Theorem 4**), and establishes decay of connected
     correlations at all temperatures with sharp exponential, log-algebraic, and two-body algebraic
     rates (**Theorem 7** / **Result 4**).

3. **Absence of thermal phase transitions at all temperatures for `α > 2` (§V — Theorem 8)**:
   - Extending the Cassandro–Olivieri renormalization/decimation method to quantum spin chains,
     the lattice is partitioned into alternating blocks `A_i` (size `L`) and buffer spacers `B_i`
     (size `M ≥ L`). Using `⋆`-time-ordered exponentials, the complex-perturbed partition function
     `𝒵_Λ(z, λ)` factorizes into decoupled finite-block factors times the partition function
     `Ξ_Λ(z, λ)` of a hard-core polymer gas (**Lemmas 7–9**).
   - Combining a complex Gibbs Hölder inequality (**Lemma 11**), Hadamard's three-lines theorem,
     real-time Lieb–Robinson locality, and uniform finite-volume clustering in each spacer `B_i`,
     the defect activity `d_{L,M}(β₀)` vanishes as `M → ∞` (**Lemma 12**). Choosing `L`, `M`, and
     polydisk radii `(r_β, r_λ)` enforces the Kotecký–Preiss criterion (**Lemma 10**), rendering
     `Ξ_Λ(z, λ)` zero-free with an `O(|Λ|)` holomorphic logarithm. Together with Fekete
     subadditivity on the real slice and the Vitali–Porter theorem, the free-energy density is
     jointly holomorphic around every `β₀ > 0` and `λ = 0` (**Theorem 8** / **Result 3**).

---

## 2. Alignment with the Manuscript's Numbering

In the manuscript, the four overview statements in Section I (`Intro.tex`) are labeled
**Result 1**–**Result 4**, and the eight main theorems proved in Sections III–V are numbered
**Theorem 1**–**Theorem 8**:

| Manuscript Theorem | Overview Result | LaTeX Label | Manuscript Section / File | Declarations in `Publication` |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1** | **Result 1** | `thm:timeEvDeco` | §III.A (`ComplexTime.tex`) | `main_theorem1` (`theorem1`), `main_theorem1_concrete_spin_chain` |
| **Theorem 1 & App. A** | **Result 1** | `app:kBodiesExp` | App. A (`kBodiesExp.tex`) | `main_theorem1_thermodynamic_limit` (`theorem1_thermodynamic_limit`) |
| **Theorem 2** | — | `thm:nonAnalyticityT` | §III.B (`ComplexTime.tex`) | `main_theorem2` (`theorem2`) |
| **Theorem 3** | **Result 2** | `thm:nonAnalyticityH` | §III.B (`ComplexTime.tex`) | `main_theorem3` (`theorem3`) |
| **Theorem 4** | — | `thm:thermodynamic-limit` | §IV.B (`quantumTransfer.tex`) | `main_theorem4` (`theorem4`) |
| **Theorem 5** | — | `thm:fixedPoint` | §IV.C (`ThermoLimitSupportingLemmas.tex`) | `main_theorem5` (`theorem5`) |
| **Theorem 6** | — | `thm:loc3` | §IV.C (`ThermoLimitSupportingLemmas.tex`) | `main_theorem6` (`theorem6`) |
| **Theorem 7** | **Result 4** | `thm:decayCorr` | §IV.D (`decayOfCorrelations.tex`) | `main_theorem7` (`theorem7`), `theorem7_rate_*`, `theorem7_rate_*_unconditional` |
| **Theorem 8** | **Result 3** | `thm:analyticity` | §V (`analytic.tex`) | `main_theorem8` (`theorem8`), `theorem8_parameter_choice` |

---

## 3. Architecture of the Repository

The Lean package (`longRange1D`) is structured into three layers:

1. **Public Entry Points (`MainResults.lean` and `Publication.lean`)**:
   - `MainResults.lean` (this file) imports and documents the paper-aligned statement and proof
     bundles `main_theorem1`–`main_theorem8` (together with `Paper.CorrelationRates`).
   - `Publication.lean` is the default `lake build` target that compiles every module in `Proofs/`
     and `Paper/`, including the automated axiom check `Paper/AxiomAudit.lean`.
2. **Paper Interface Layer (`Paper/`)**:
   - `Paper/Statements/Theorem1.lean` .. `Theorem8.lean`: Self-contained `Prop` definitions
     (`Theorem1Statement` .. `Theorem8Statement`) matching the manuscript's theorem numbering.
   - `Paper/Proofs/Theorem1.lean` .. `Theorem8.lean`: Short bridge proofs assembling the underlying
     certificates from `Proofs/` into `Publication.theorem1` .. `Publication.theorem8`.
   - `Paper/CorrelationRates.lean`: Quantitative exponential, log-algebraic, and two-body algebraic
     decay rates for Theorem 7, both in conditional and lifted unconditional form.
   - `Paper/AxiomAudit.lean`: `#guard_msgs in #print axioms` checks on all 17 public theorems.
3. **Ten Modular Proof Libraries (`Proofs/`)**:
   - `Proofs/Thm1/`: Combinatorial activation-process domination, entire majorant `𝓑_ξ(z)`, Dyson
     truncation `Δ_{m,z}`, and finite-range localization `B_{m,z}^R` (**Theorem 1**).
   - `Proofs/KBody/`: `k`-body exponential domination (`k ≥ 2`) and entire infinite-volume limit
     `τ_z^{[-L,L]}(Q) → τ_z^∞(Q)` (**Appendix A** & **Theorem 1**).
   - `Proofs/Thm2/`: Quasi-exponential disk analyticity (Item 1) and dyadic tree lower bound /
     cluster generating-function divergence (Item 2) (**Theorem 2**).
   - `Proofs/Thm3/`: Explicit dyadic qubit Hamiltonian norm divergence along the imaginary axis
     (**Theorem 3**) and concrete matrix-algebra realization of `Thm1.QuasiLocal`.
   - `Proofs/QTO/`: QBP transfer operators `ℒ_N` (**Lemmas 1–2**), invariant Ruelle cones `𝒞(A⃗)`
     (**Lemma 3**), constructive Perron–Frobenius fixed point (**Theorem 5**), tilted projective
     contraction (**Lemmas 4, 6, 13 / Appendix C**), convergence of normalized powers
     (**Theorem 6**), finite-volume comparison (**Lemma 5**), thermodynamic limit (**Theorem 4**),
     clustering and quantitative decay rates (**Theorem 7**), and automatic admissibility.
   - `Proofs/Analytic/`: `⋆`-time-ordered expansion (**Lemmas 8–9**), complex Gibbs Hölder bound
     (**Lemma 11**), single-spacer defect decay `d_{L,M}(β₀) → 0` (**Lemma 12**), Dobrushin
     proof of the Kotecký–Preiss theorem and parameter choice (**Lemma 10**), Fekete subadditive
     real-slice limit, and Vitali–Porter joint holomorphy (**Theorem 8**).
   - `Proofs/LiebRobinson/`, `Proofs/PowerLaw/`, `Proofs/TwoBody/`, `Proofs/LRNotes/`:
     Self-contained proofs of the 1D exponential, general power-law (`α > 2`), and improved
     two-body power-law Lieb–Robinson bounds, plus the Haar depolarizing filter estimates
     `G(r, t)`, `Ḡ(r)`, and `γ(a, n)` summarized in **Appendix B**.

---

## 4. Reader's Dictionary of Key Lean Types and Notation

When inspecting `Paper/Statements/Theorem*.lean`, the manuscript's mathematical objects correspond
to the following Lean definitions:

### Complex Time Evolution (`Thm1`, `KBody`, `Thm2`, `Thm3`)
* `𝔄 : Thm1.QuasiLocal A` — Quasi-local algebra structure over a complete normed `ℂ`-algebra `A`,
  assigning to each finite region `S : Finset ℤ` a closed subalgebra `𝔄.L S` such that `S ⊆ T`
  implies `𝔄.L S ≤ 𝔄.L T` and disjoint supports commute (`S ∩ T = ∅ ⟹ [𝔄.L S, 𝔄.L T] = 0`).
* `Thm1.ham Λ F h` — Finite-volume two-body Hamiltonian `H_Λ = ∑_{x < y ∈ Λ} F(|y - x|) h_{x,y}`.
  (Note: the formalization parametrizes `‖h_{x,y}‖ ≤ M` for arbitrary `M : ℝ≥0`; setting `M = 1`
  recovers the manuscript's normalization `‖h_{x,y}‖ ≤ 1` in Eq. (1).)
* `Thm1.tau H z Q` — Complex time evolution `τ_z(Q) = e^{izH} Q e^{-izH}` defined via the
  convergent commutator/Dyson series `∑_{n ≥ 0} ((iz)^n / n!) ad_H^n(Q)`.
* `Thm1.Dtrunc H z Q m` — Order-`m` Dyson truncation `D_{m,z}(Q) = ∑_{n=0}^m ((iz)^n / n!) ad_H^n(Q)`.
  Replacing `F` by `Thm1.Fshort F R` (which zeroes out couplings of range `r > R`) gives the
  spatially localized operator `B_{m,z}^R(Q) = Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m`,
  supported in the `(m · R)`-neighborhood `Thm1.nbhd S (m * R)`.
* `Thm1.pξ ξ`, `Thm1.q (Thm1.pξ ξ)` — Constants `p_ξ = e^{-ξ}` and `q_ξ = 2 / (1 - e^{-ξ})`.
* `Thm1.Bξ ξ` / `Thm1.Bξℂ ξ` — Majorant generating function `𝓑_ξ` (on `ℝ≥0` and on `ℂ`) solving
  `𝓑'_ξ(z) = (q_ξ² / 2) 𝓑_ξ(z) 𝓑_ξ(e^{-ξ} z)²`, `𝓑_ξ(0) = 1` (Eqs. (15) & (33)).
* `Thm2.Cxe ξ ε`, `Thm2.cε ε` — Quasi-exponential constants `C_{ξ,ε} = Γ(1/ε) / (ε ξ^{1/ε})`
  (Eq. (66)) and `c_ε = [2 (1 - 2^{-(1-ε)})]⁻¹` (Eq. (73)).
* `Thm3.B Λ`, `Thm3.Lam k` — Computational basis `𝒫(Λ)` of `(ℂ²)^{⊗ Λ}` (subsets of sites in
  state `|1⟩`) on the dyadic boxes `Λ_k = [-2^k, 2^k]`, with Pauli flip `Thm3.Xop`, occupation
  projector `Thm3.Nop` / `Thm3.Nopℂ`, dyadic Hamiltonian `Thm3.Ham`, and imaginary-time evolution
  `Thm3.tauI` (on real matrices) / `Thm3.tauIℂ` (on complex matrices with `ℓ²` operator norm).

### Quantum Transfer Operators (`QTO`)
* `C : QTO.Chain 𝔄` — Half-chain unital star-ordered `C*`-algebra `𝒜_ℕ` equipped with local
  `⋆`-subalgebras `C.loc S`, contractive conditional expectations `C.E k` (`𝔼_{[1,k]}`), isometric
  lattice shifts `C.T k` (`T_k`), partition functions `C.Z N` (`𝒵_N > 0`), and thermally weighted
  partial-trace slice maps `C.Sl N` (`T_{-N} Tr_{[1,N]}(e^{-β H_{[1,N]}} ·)`).
* `q : QTO.QBPType C N ℓ K Ξ` — Infinite-volume QBP transfer operator `ℒ_N` (denoted `q.M`, with
  `n`-th iterate `q.Lit n`) built from QBP dressing operators of norm/inverse-norm `≤ K` and
  localization error profile `Ξ : ℕ → ℝ` (constructed from QBP ODE flows in `QTO.QBPType.ofFlows`).
* `QTO.Cone C (QTO.Aseq K Ξ N)` — Ruelle cone `𝒞(A⃗)` of nonzero positive operators satisfying the
  operator-order localization sandwich `A_k⁻¹ 𝔼_{[1,k]}(Q) ≤ Q ≤ A_k 𝔼_{[1,k]}(Q)` (Eq. (182)).
* `q.hvec`, `q.mu`, `q.rhoH`, `q.hN` — Constructive Perron–Frobenius cone eigenoperator `h`
  (`‖h‖ = 1`, `ℒ_N(h) = μ_N h`), eigenvalue `μ_N > 0`, unique eigenstate `ρ_H` (`ρ_H ∘ ℒ_N = μ_N ρ_H`,
  `ρ_H(𝟙) = 1`), and `ρ_H`-normalized eigenoperator `h_N` (`ρ_H(h_N) = 1`).
* `QTO.Standing Ξ N ℓ K`, `q.Thresh hS` — Admissibility hypotheses encoding `K ≥ 1`, `N ≥ ℓ + 1`,
  progression summability of `Ξ`, and the projective contraction inequalities (Eqs. (185),
  (212)–(213)); proved to hold **automatically** for all large `ℓ` and `N ≥ 2ℓ + 1` whenever `Ξ`
  is nonnegative, antitone, and summable (`QTO.eventually_admissible`).
* `G : QTO.Gibbs C`, `H : QTO.Hastings G q` — Finite-volume Gibbs functionals `G.Gw a` with
  partition functions `G.Zg a = 𝒵_{[1,a]}` and expectation states `G.ω a = ω_β^{[1,a]}`, linked
  to finite-volume transfer operators `H.Lf a = ℒ_{(N, a+N)}` via the Hastings trace identity
  `G.Gw (a + N) X = G.Gw a (H.Lf a X)` (Eq. (107)) and boundary error `‖ℒ_{(N,a+N)} - ℒ_N‖ ≲ 𝒵_N ε(a)`.

### Polymer Expansion and Free-Energy Analyticity (`Analytic`)
* `D : Analytic.Main.BlockRepresentation U sp` — Packages the block-spacer factorization
  `Z_n(z) = P(z)^n Q(z) Ξ_n(z)` on a complex parameter domain `U ⊆ E` (Eq. (297), where `E` is any
  complex normed space, e.g. `ℂ × ℂ^m` for `(z, λ₁, …, λ_m)`), together with the hard-core polymer
  partition function `Analytic.KP.Xi`, activity majorant `‖w_n(Γ; z)‖ ≤ ∏_{g ∈ Γ} ζ_n(z, g)`
  (Eq. (376)), and per-block Kotecký–Preiss bound `∑_{g ∋ b} ζ_n(z, g) e^{2C |supp g|} ≤ C` (Eq. (395)).
* `Analytic.Main.VitaliPorter U Uᵣ` — The classical Vitali–Porter convergence theorem upgrading a
  uniformly bounded sequence of holomorphic functions on `U` that converges on the real slice `Uᵣ`
  to locally uniform convergence on `U` with a holomorphic limit.

---

## 5. Lifted Assumptions vs. Remaining Structural Interfaces

* **Assumptions lifted into proved Lean certificates**:
  1. Complex entireness of `𝓑_ξ : ℂ → ℂ` (`Thm1.Bξℂ_analyticAt`) and uniform compact-disk
     convergence to an entire infinite-volume evolution `τ_z^∞(Q)` for all `k`-body exponential
     models (`main_theorem1_thermodynamic_limit`).
  2. Concrete non-commutative spin-chain instantiation of `Thm1.QuasiLocal` on `2^{|Λ|} × 2^{|Λ|}`
     complex qubit matrices (`main_theorem1_concrete_spin_chain`).
  3. Complex `ℓ²` operator-norm divergence and unit-norm interaction rescaling `‖Ṽ_{x,y}‖ = 1`
     in Theorem 3 (`main_theorem3`).
  4. Constructive Perron–Frobenius fixed point on `𝒞(A⃗)` proved via norm-Cauchy convergence of
     normalized iterates, completely avoiding the Schauder–Tychonoff theorem (`main_theorem5`).
  5. Automatic discharge of transfer-operator admissibility (`Standing`, `Thresh`), profile
     summability (`summable_of_exp_profile`, `summable_of_rpow_profile`), and rate-smallness
     thresholds (`hsmall`, `hρs`, `hq1`) for all large `ℓ` and `N ≥ 2ℓ + 1`
     (`main_theorem4`–`main_theorem7`, `theorem7_rate_*_unconditional`).
  6. Self-contained proofs of all three 1D Lieb–Robinson bounds (exponential, general power-law,
     two-body power-law) and the Haar depolarizing filter table (`Proofs/LiebRobinson/`,
     `PowerLaw/`, `TwoBody/`, `LRNotes/`).
  7. Real-slice Fekete convergence from QBP subadditivity (`Analytic.Fekete.free_energy_real` in
     the second conjunct of `main_theorem8`), Dobrushin's inductive proof of the Kotecký–Preiss
     theorem (`Analytic.KP.exists_log`), single-spacer defect decay (`Analytic.OneSpacer.oneSpacer_limit`),
     and sequential KP parameter choice (`theorem8_parameter_choice`).

* **Remaining structural interfaces** (passed as explicit `structure` / `Prop` arguments where
  infinite-volume UHF `C*`-algebras or several-complex-variables normal families are outside
  current Mathlib coverage; see `docs/ASSUMPTIONS.md` for full details):
  1. Half-chain quasi-local `C*`-algebra and conditional-expectation axioms (`QTO.Chain`, `LRNotes.Depol`).
  2. Linear QBP differential-equation flows (`QTO.Flow`) and finite-volume Hastings trace identity
     (`QTO.Hastings.transfer`).
  3. Multi-spacer partial-trace tensor-product identification (`Analytic.Main.BlockRepresentation`).
  4. Several-complex-variables Vitali–Porter theorem (`Analytic.Main.VitaliPorter`).
-/

open scoped ENNReal NNReal Nat Matrix.Norms.L2Operator
open Filter Topology

namespace Publication

/-!
================================================================================
## Section 1: Complex Time Evolution (Theorems 1, 2, 3 & Appendix A)
================================================================================

This section exposes the machine-checked certificates for **Section III** (`ComplexTime.tex`) and
**Appendix A** (`kBodiesExp.tex`) of the manuscript:
* `main_theorem1` — **Theorem 1** (`thm:timeEvDeco`, **Result 1**): Entire majorant, volume-uniform
  bound, and Dyson/spatial decomposition of `τ_z^Λ(Q)` for 1D exponentially decaying interactions.
* `main_theorem1_thermodynamic_limit` — **Theorem 1 (Infinite-Volume Limit) & Appendix A**
  (`app:kBodiesExp`): Extension to `k`-body exponentially decaying potentials (`k ≥ 2`) and
  locally uniform convergence `τ_z^{[-L,L]}(Q) → τ_z^∞(Q)` to an entire infinite-volume evolution.
* `main_theorem1_concrete_spin_chain` — Concrete verification that `2^{|Λ|} × 2^{|Λ|}` complex
  qubit matrices satisfy `Thm1.QuasiLocal`.
* `main_theorem2` — **Theorem 2** (`thm:nonAnalyticityT`): Finite-disk analyticity vs. divergence
  of the cluster expansion generating function `𝒯_{ξ,ε}` for quasi-exponential decay `e^{-ξ r^ε}`.
* `main_theorem3` — **Theorem 3** (`thm:nonAnalyticityH`, **Result 2**): Genuine operator-norm
  divergence of imaginary-time evolution `τ_{-is}^{[-2^k,2^k]}(X_0)` as `k → ∞` for an explicit
  1D qubit Hamiltonian with quasi-exponential couplings.
-/

/-- **Theorem 1** (`\label{thm:timeEvDeco}` in `ComplexTime.tex`, **Result 1** in `Intro.tex`):
**Analyticity and spatial localization of complex time evolution for exponentially decaying
interactions.**

### Mathematical Statement (Manuscript §III.A, Eqs. (15)–(19))
Let `𝔄 : Thm1.QuasiLocal A` be any quasi-local normed `ℂ`-algebra, `ξ > 0`, `Λ ⊂ ℤ` any finite
lattice region, `F(r) ≤ e^{-ξ(r-1)}` (`r ≥ 1`), `h_{x,y} ∈ 𝔄.L {x, y}` pair interactions with
`‖h_{x,y}‖ ≤ M` (the manuscript sets `M = 1`), and `Q ∈ 𝔄.L S` a local observable supported on a
finite set `S ⊂ ℤ`. Define `p_ξ = e^{-ξ}` and `q_ξ = 2 / (1 - e^{-ξ})`. Then for every `z ∈ ℂ`,
truncation order `m : ℕ`, and interaction cutoff range `R : ℕ`, the decomposition
`τ_z^Λ(Q) = D_{m,z}^Λ(Q) + Δ_{m,z}^Λ(Q) = B_{m,z}^{Λ,R}(Q) + Γ_{m,z}^{Λ,R}(Q) + Δ_{m,z}^Λ(Q)`
(Eq. (17)) satisfies five certified properties (corresponding to the five conjuncts of
`Theorem1Statement` in `Paper/Statements/Theorem1.lean`):

1. **Entire complex majorant** (Eqs. (15), (33)–(35)): The majorant power series
   `𝓑_ξ(w) = ∑_{n ≥ 0} b_n w^n` solving `𝓑'_ξ(w) = (q_ξ² / 2) 𝓑_ξ(w) 𝓑_ξ(e^{-ξ} w)²`,
   `𝓑_ξ(0) = 1`, is summable and complex analytic (`AnalyticAt ℂ`) at every `w ∈ ℂ`.
2. **Volume-uniform operator-norm bound** (Eq. (16), `eq:tauEstimate`):
   `‖τ_z^Λ(Q)‖ ≤ ‖Q‖ · 𝓑_ξ(2M|z| e^{2M|z| q_ξ})^{2|S|}`, with right-hand side independent of `Λ`.
3. **Strict spatial locality of `B_{m,z}^{Λ,R}(Q)`**: The range-`R`, order-`m` approximation
   `B_{m,z}^{Λ,R}(Q)` belongs to `𝔄.L (nbhd S (m * R))`, i.e., is supported within distance
   `m · R` of `S = supp(Q)`.
4. **Exponential Dyson truncation decay** (Eq. (18), `eq:DeltaBound`): Whenever
   `m > 2|S| log 𝓑_ξ(2e²M|z| e^{2e²M|z| q_ξ})`, the series tail `Δ_{m,z}^Λ(Q) = τ_z^Λ(Q) - D_{m,z}^Λ(Q)`
   satisfies both the sharp bound `‖Δ_{m,z}^Λ(Q)‖ ≤ ‖Q‖ e^{-(m+2)}` and (for `S ≠ ∅`) the
   manuscript's stated form `‖Δ_{m,z}^Λ(Q)‖ ≤ |S| · ‖Q‖ · C₁ e^{-m}` with `C₁ = 1`.
5. **Exponential long-range truncation decay** (Eq. (19), `eq:GammaDecay`): The long-bond remainder
   `Γ_{m,z}^{Λ,R}(Q) = D_{m,z}^Λ(Q) - B_{m,z}^{Λ,R}(Q)` satisfies
   `‖Γ_{m,z}^{Λ,R}(Q)‖ ≤ ‖Q‖ · C₂(z) e^{-ξR/2}` (and `≤ |S| · ‖Q‖ · C₂(z) e^{-ξR/2}` for `S ≠ ∅`),
   with explicit volume-independent constant `C₂(z) = 𝓑_{ξ/2}(2M|z| e^{2M|z| q_{ξ/2}})^{2|S|}`.

### Proof Outline & Source Modules
* **Dominating unrooted activation process**: Nested commutators `ad_{H_Λ}^n(Q)` are majorized by
  connected cluster trajectories `T_n(S)` (`Proofs/Thm1/Operator.lean`), which are grouped by
  active-set histories into *stay moves* and *activation moves* via Stirling numbers of the second
  kind (Eq. (26), `Proofs/Thm1/Dominate.lean`, `Egf.lean`).
* **Shielding at the origin & ODE bootstrap**: Because `0 ∈ S₀` shields positive from negative
  half-line distances, activation weights split combinatorially into half-line recurrences bounded
  by the functional ODE coefficients `b_n` (`Proofs/Thm1/Comb.lean`). Majorizing `p_ξ < 1` by `1`
  gives a positive initial convergence radius, which `p_ξ`-contraction bootstraps to all of `ℂ`
  (`Thm1.bootstrap`, `Thm1.Bξℂ_analyticAt` in `Proofs/Thm1/Entire.lean`, `Paper.lean`). -/
theorem main_theorem1 : Theorem1Statement :=
  theorem1

/-- **Theorem 1 (Infinite-Volume Limit) & Appendix A** (`\label{app:kBodiesExp}`, `kBodiesExp.tex`):
**Existence and entireness of the thermodynamic-limit complex-time evolution `τ_z^∞(Q)` for
general `k`-body exponentially decaying interactions.**

### Mathematical Statement (Manuscript §III.A & Appendix A, Eq. (A11))
Let `k ≥ 2` (covering two-body Hamiltonians at `k = 2` as well as general `k`-body interactions),
`ξ > 0`, and `Φ : Finset ℤ → A` be a `k`-body interaction (`Φ(X) ∈ 𝔄.L X`, supported on sets
`2 ≤ |X| ≤ k`) satisfying the exponential diameter decay `‖Φ(X)‖ ≤ M e^{-ξ diam(X)}`. For every
local observable `Q ∈ 𝔄.L S` (`S ≠ ∅`), considering the exhausting symmetric intervals
`Λ_L = [-L, L]`, there exists a limiting map `τ_inf : ℂ → A` (representing `τ_z^ℤ(Q)`) such that:

1. **Entireness on `ℂ`**: `τ_inf` is complex analytic (`AnalyticAt ℂ τ_inf z`) at every `z ∈ ℂ`.
2. **Locally uniform thermodynamic limit**: `τ_z^{[-L,L]}(Q) → τ_inf(z)` as `L → ∞`, uniformly on
   every closed disk `{|z| ≤ R} ⊂ ℂ` (`TendstoUniformlyOn`).
3. **Global majorant bound**: For all `z ∈ ℂ`,
   `‖τ_inf(z)‖ ≤ ‖Q‖ · 𝓑_{ξ/(2k)}(2 M C_k |z| e^{2 M C_k |z| q_{ξ/(2k)}})^{2|S|}` with explicit
   combinatorial factor `C_k = 2 exp(2 / (e^{ξ/(2(k-1))} - 1))`.

### Proof Outline & Source Modules
* **`k`-body to two-body potential domination (`Proofs/KBody/Main.lean`)**: Each `k`-body cluster
  step `(S_j, x_j, X_j)` is projected onto an auxiliary two-body jump `(x̃_j, ỹ_j)` using the
  potential `D(S, S̃) = ∑_{x ∈ S} dist(x, S̃)` (Eqs. (A1)–(A8)), reducing `T_n^{(k)}` to the
  two-body weights of Theorem 1 at effective decay rate `ξ / (2k)`.
* **Direct power-series limit (`Proofs/KBody/Limit.lean`)**: Rather than passing through
  finite-dimensional matrix algebras, the formalization proves directly in any Banach quasi-local
  algebra `A` that each commutator coefficient `ad_{H_{[-L,L]}}^n(Q) → c_n` converges as `L → ∞` by
  dominated series convergence, and that `τ_inf(z) := ∑_{n ≥ 0} ((iz)^n / n!) c_n` defines a
  `FormalMultilinearSeries` of infinite radius of convergence. -/
theorem main_theorem1_thermodynamic_limit : Theorem1ThermodynamicLimitStatement :=
  theorem1_thermodynamic_limit

/-- **Concrete Quantum Spin-Chain Realization of `Thm1.QuasiLocal`** (`Proofs/Thm3/Main.lean`):
**Non-vacuity of the abstract quasi-local algebra interface on complex multi-qubit spin chains.**

Constructs `Thm3.spinChainQuasiLocal Λ` on the finite-volume `2^{|Λ|} × 2^{|Λ|}` complex matrix
algebra `Matrix (Thm3.B Λ) (Thm3.B Λ) ℂ ≅ ℬ((ℂ²)^{⊗ Λ})` equipped with the `ℓ²` operator norm
(where `L X` consists of matrices whose entries commute with spin flips and projections outside `X`),
verifying all axioms of `Thm1.QuasiLocal` and certifying that every local occupation projector
`Nopℂ Λ x = |1⟩⟨1|_x` belongs to the single-site algebra `(spinChainQuasiLocal Λ).L {x}`. -/
theorem main_theorem1_concrete_spin_chain (Λ : Finset ℤ) (x : ℤ) :
    Thm3.Nopℂ Λ x ∈ (Thm3.spinChainQuasiLocal Λ).L {x} :=
  theorem1_concrete_spin_chain Λ x

/-- **Theorem 2** (`\label{thm:nonAnalyticityT}` in `ComplexTime.tex`):
**Disk analyticity and non-entireness of the cluster expansion for quasi-exponentially decaying
interactions `F(r) ~ exp(-ξ r^ε)` (`ξ > 0`, `0 < ε < 1`).**

### Mathematical Statement (Manuscript §III.B, Eqs. (63)–(77))
Bundles the two complementary halves of Theorem 2 (`Theorem2Statement` in
`Paper/Statements/Theorem2.lean`):

* **Item 1 — Analyticity and locality inside a finite complex disk (first conjunct)**:
  Suppose `F(r) ≤ exp(-ξ r^ε)` for `r ≥ 1`, `‖h_{x,y}‖ ≤ M`, and `Q ∈ 𝔄.L S` (`S ≠ ∅`). Set
  `C_{ξ,ε} = Γ(1/ε) / (ε ξ^{1/ε})` (Eq. (66), `Thm2.Cxe ξ ε`). Then:
  - For all `z ∈ ℂ`, the localized truncation `B_{m,z}^{Λ,R}(Q)` has support inside `nbhd(S, mR)`.
  - Inside the open disk `4 M C_{ξ,ε} |z| < 1` (improving previous high-temperature radii):
    1. `‖τ_z^Λ(Q)‖ ≤ ‖Q‖ / (1 - 4 M C_{ξ,ε} |z|)^{|S|}` uniformly in `Λ` (Eq. (67));
    2. `‖Δ_{m,z}^Λ(Q)‖ ≤ ‖Q‖ · C₁ e^{-m C₂}` with `C₂ > 0` independent of `Λ` (Eq. (64));
    3. `‖Γ_{m,z}^{Λ,R}(Q)‖ ≤ ‖Q‖ · C₃ R^{1-ε} e^{-ξ R^ε}` for all `R ≥ 1`, uniformly in `Λ` and `m`
       (Eq. (65)).

* **Item 2 — Factorial dyadic-tree lower bound and cluster divergence (second conjunct)**:
  Suppose `F(r) ≥ exp(-ξ r^ε)` for `r ≥ 1`, and set `c_ε = [2 (1 - 2^{-(1-ε)})]⁻¹` (Eq. (73),
  `Thm2.cε ε`). Then:
  - In every volume `Λ ⊇ [0, 2^k)` with `n_k = 2^k - 1`, restricting `T_{n_k}({0})` to growth
    orderings of the recursive dyadic tree `G_k` on `{0, …, 2^k - 1}` and applying the tree
    hook-length formula `n_k! / ∏_{v ≠ 0} s(v) = n_k! · 2^k / 2^{n_k}` (Eqs. (74)–(76)) yields
    `T_{n_k}({0}) ≥ n_k! · (2^k / 2^{2^k - 1}) · exp(-ξ c_ε (2^k - 2^{kε}))`.
  - Consequently, the volume-supremum cluster generating function diverges (`= ⊤` in `ℝ≥0∞`) for
    every real argument `x ≥ 2 e^{ξ c_ε}`, proving that `𝒯_{ξ,ε}` has finite radius of convergence
    `R_𝒯 ≤ 2 e^{ξ c_ε}` and is **not entire** (`Proofs/Thm2/Lower.lean`, `Main.lean`). -/
theorem main_theorem2 : Theorem2Statement :=
  theorem2

/-- **Theorem 3** (`\label{thm:nonAnalyticityH}` in `ComplexTime.tex`, **Result 2** in `Intro.tex`):
**Genuine norm divergence of complex time evolution in the thermodynamic limit for an explicit 1D
qubit Hamiltonian with quasi-exponential decay.**

### Mathematical Statement (Manuscript §III.B, Eqs. (78)–(87))
Theorem 2 leaves open whether destructive interference between commutators might rescue analyticity
of `τ_z^Λ(Q)` despite divergence of the cluster majorant (as occurs along the real time axis).
Theorem 3 rules out any such cancellation along the imaginary time axis (`z = -is`, corresponding
to thermal/imaginary time `β = s`) by constructing an explicit translation-invariant qubit model on
`ℋ_{Λ_k} = (ℂ²)^{⊗ Λ_k}` (`Λ_k = [-2^k, 2^k]`):
`H_{Λ_k; ξ, ε} = ∑_{x < y ∈ Λ_k, y - x = 2^j} e^{-ξ (2^j)^ε} V_{x,y}`,
where `V_{x,y} = |1⟩⟨1|_x ⊗ X_y + X_x ⊗ |1⟩⟨1|_y` and `X_x` is the Pauli bit-flip matrix (Eqs. (78)–(79)).

For every `ξ > 0` and `ε < 1`, taking the single-site observable `Q = X_0` at the origin, the three
conjuncts of `Theorem3Statement` (`Paper/Statements/Theorem3.lean`) certify:

1. **Divergence along both halves of the imaginary axis (`|s| ≥ 2 e^{ξ c_ε}`)**:
   `‖τ_{-is}^{Λ_k}(X_0)‖ → ∞` as `k → ∞`, proved both in the real matrix algebra
   `Matrix (B Λ_k) (B Λ_k) ℝ` (`Thm3.nonAnalyticityH`) and in the full complex qubit algebra
   `Matrix (B Λ_k) (B Λ_k) ℂ` equipped with the `ℓ²` operator norm (`Thm3.nonAnalyticityH_complex`).
2. **Explicit finite-size lower bound** (Eq. (87)): For every `s ≥ 0` and `k : ℕ` (`n_k = 2^k - 1`),
   `‖τ_{-is}^{Λ_k}(X_0)‖ ≥ (s / 2)^{n_k} · exp(-ξ c_ε ((n_k + 1) - (n_k + 1)^ε)) · 2^k`.
   (At the threshold `s = 2 e^{ξ c_ε}`, this grows at least exponentially in `k` as `2^k e^{-ξ c_ε}`.)
3. **Unit-norm interaction normalization**: Because `‖V_{x,y}‖ = √2`, rescaling the two-site
   interaction to `Ṽ_{x,y} = V_{x,y} / √2` enforces the manuscript's unit-norm convention
   `‖Ṽ_{x,y}‖ = 1` (Eq. (1)) and shifts the divergence threshold to `|s| ≥ 2√2 e^{ξ c_ε}`
   (`Thm3.nonAnalyticityH_unitNorm`).

### Proof Outline & Source Module (`Proofs/Thm3/Main.lean`)
* In the subset basis `|S⟩` (`S ⊆ Λ_k`), `H_{Λ_k} |∅⟩ = 0` (so `e^{-s H_{Λ_k}} |∅⟩ = |∅⟩`),
  `X_0 |∅⟩ = |{0}⟩`, and `V_{x,y}` has exclusively **nonnegative** matrix entries (Eqs. (80)–(81)).
* Bounding the operator norm below by the matrix element between `⟨{0, …, 2^k - 1}|` and `|∅⟩`,
  positivity of all Taylor terms of `e^{s H_{Λ_k}}` allows dropping every order except `n = n_k = 2^k - 1`
  (Eqs. (82)–(86)), where `⟨{0, …, n_k}| H_{Λ_k}^{n_k} |{0}⟩` is bounded below by the exact dyadic
  tree weight from Theorem 2 (`Thm2.D_lower_gen`). -/
theorem main_theorem3 : Theorem3Statement :=
  theorem3

/-!
================================================================================
## Section 2: Quantum Transfer Operators & Thermodynamic Limit (Theorems 4, 5, 6)
================================================================================

This section exposes the machine-checked certificates for **Section IV.A–C**
(`quantumTransfer.tex`, `QBPtransferOperator.tex`, `ThermoLimitSupportingLemmas.tex`) and
**Appendix C** (`TiltedOperators.tex`):
* In the manuscript's narrative order, **Theorem 4** (§IV.B) states the physical existence and
  uniqueness of the thermodynamic-limit Gibbs state and free-energy density, while **Theorem 5**
  and **Theorem 6** (§IV.C) provide the Ruelle-cone fixed-point and projective-contraction engine
  on which Theorem 4 rests.
* Supporting QBP flow bounds (**Lemmas 1–2**, `QTO.QBPType.ofFlows` and `QTO.Lmap_close_of_flows`),
  cone invariance (**Lemma 3**, `QTO.QBPType.cone_invariant`), tilted projective contraction
  (**Lemmas 4 & 13**, `QTO.Tilt.contraction` and `QTO.Tilt.osc_decay`), and finite-volume
  transfer-operator comparison (**Lemma 5**, `QTO.Hastings.finiteVolume`) are all formalized in
  `Proofs/QTO/` and imported into these theorems.
-/

/-- **Theorem 4** (`\label{thm:thermodynamic-limit}` in `quantumTransfer.tex`):
**Thermodynamic limit of 1D quantum Gibbs states and free-energy density for long-range systems
with `α > 2`.**

### Mathematical Statement (Manuscript §IV.B, Eq. (171))
For a half-chain algebra `C : QTO.Chain 𝔄`, finite-volume Gibbs data `G : QTO.Gibbs C`, and QBP
transfer operator `q : QTO.QBPType C N ℓ K Ξ` linked by `H : QTO.Hastings G q`, the two top-level
conjuncts of `Theorem4Statement` (`Paper/Statements/Theorem4.lean`) certify:

* **Part A — Conditional certificate (given `hS : Standing Ξ N ℓ K` and `hTH : q.Thresh hS`)**:
  1. **Half-chain Gibbs convergence**: For *every* quasi-local observable `Q ∈ 𝒜_ℕ` (not merely
     strictly local ones), `lim_{a → ∞} ω_β^{[1,a]}(Q) = ρ_H(Q)` (`G.ω a Q → q.rhoH hS hTH Q`).
  2. **Uniqueness of the transfer-operator eigenstate**: Any continuous functional `ρ : 𝔄 →L[ℂ] ℂ`
     with `ρ(𝟙) = 1` and `ρ ∘ ℒ_N = μ_N ρ` satisfies `ρ = ρ_H`.
  3. **Ergodic projection convergence (Theorem 6)**: `μ_N^{-n} ℒ_N^n(Q) → ρ_H(Q) h_N` in norm.
  4. **Thermodynamic limit of the free-energy density** (Eq. (171)):
     `lim_{a → ∞} (1 / a) log 𝒵_{[1,a]} = (1 / N) log μ_N`.
  5. **Block-size independence & unique two-sided translation-invariant state `ω_β^ℤ`**:
     Whenever `N` and `N + 1` both admit QBP transfer operators `q, q'` for `G`, their half-chain
     limits coincide (`ρ_H = ρ'_H`), and the translation limit `ω^ℤ(Y) := lim_{k → ∞} ρ_H(T_k Y)`
     exists for every `Y ∈ 𝒜_ℕ`, defines a normalized positive functional (`ω^ℤ(𝟙) = 1`), and is
     translation-invariant under single-site shifts (`ω^ℤ(T_1 Y) = ω^ℤ(Y)`). (An explicit
     Chinese-Remainder-Theorem argument on `N` and `N + 1` in `Proofs/QTO/Infinite.lean` aligns all
     residue classes modulo `N`.)
  6. **`N`-independence of `(1/N) log μ_N`**: For any two admissible block sizes `N` and `N'`,
     `(1 / N) log μ_N = (1 / N') log μ_{N'}`.

* **Part B — Lifted unconditional admissibility certificate**:
  For *any* nonnegative, antitone, summable QBP decay profile `Ξ : ℕ → ℝ` (covering exponential
  decay and all algebraic profiles with `α > 2`) and any `K ≥ 1`, there exists `ℓ₀ : ℕ` such that
  for all `ℓ ≥ ℓ₀` and all block sizes `N ≥ 2ℓ + 1`, `Standing Ξ N ℓ K` and `q.Thresh` hold
  **automatically**, yielding both Gibbs-state convergence and free-energy convergence without
  any manual threshold assumptions (`QTO.eventually_admissible` in `Proofs/QTO/Admissible.lean`). -/
theorem main_theorem4
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem4Statement (𝔄 := 𝔄) :=
  theorem4

/-- **Theorem 5** (`\label{thm:fixedPoint}` in `ThermoLimitSupportingLemmas.tex`):
**Constructive Perron–Frobenius fixed-point theorem for `ℒ_N` on the invariant Ruelle cone `𝒞(A⃗)`.**

### Mathematical Statement (Manuscript §IV.C, Eqs. (203)–(206))
For an infinite-volume QBP transfer operator `q : QTO.QBPType C N ℓ K Ξ`, `Theorem5Statement`
(`Paper/Statements/Theorem5.lean`) bundles the conditional Perron–Frobenius certificate together
with its lifted unconditional admissibility form:

1. **Strictly positive cone eigenoperator**: There exists `h = q.hvec ∈ 𝒞(A⃗)` with `‖h‖ = 1`,
   `D⁻² 𝟙 ≤ h ≤ 𝟙` (where `D = 4 K⁴`), and `ℒ_N(h) = μ_N h`.
2. **Eigenvalue sandwich** (Eq. (204)): The Perron–Frobenius eigenvalue `μ_N = q.mu > 0` satisfies
   `𝒵_N / (K² D²) ≤ μ_N ≤ K² 𝒵_N`.
3. **Dual eigenstate & normalization** (Eqs. (203), (205)): There exists a positive state
   `ρ_H = q.rhoH` satisfying `ρ_H(ℒ_N(Q)) = μ_N ρ_H(Q)` for all `Q ∈ 𝒜_ℕ`, `ρ_H(𝟙) = 1`, and
   `ρ_H(h_N) = 1` for the rescaled eigenoperator `h_N = h / ρ_H(h)`.
4. **Uniform two-sided control of all iterates `ℒ_N^n`** (Eq. (206)): Despite non-compositionality
   (`ℒ_N^n ≠ ℒ_{nN}`), every power `n ≥ 0` satisfies `D⁻² μ_N^n 𝟙 ≤ ℒ_N^n(𝟙) ≤ D² μ_N^n 𝟙`.
5. **Lifted unconditional certificate**: For any nonnegative, antitone, summable `Ξ` and `K ≥ 1`,
   `Standing` and `Thresh` hold automatically for all `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`.

### Proof Highlight & Formalization Refinement (`Proofs/QTO/FixedPoint.lean`)
* **Purely constructive proof (no Schauder–Tychonoff)**: The manuscript proves existence of `h`
  and `ρ_H` non-constructively via the Schauder–Tychonoff fixed-point theorem on weak-`*` compact
  sets. In Lean, `QTO.FixedPoint` proves a stronger constructive theorem: the normalized iterates
  `g_n = ℒ_N^n(𝟙) / ‖ℒ_N^n(𝟙)‖` form a non-stationary tilted family whose spectral diameter
  contracts geometrically (`QTO.Tilt.osc_decay`), making `(g_n)` norm-Cauchy in `𝒜_ℕ` so that
  `h = lim_{n → ∞} g_n` exists directly by completeness.
* **Operator-cone sandwich exponent (`D⁻²` vs. `D⁻¹`)**: Formulating the Ruelle cone directly in
  the `C*`-algebra partial order (`A_k⁻¹ 𝔼_{[1,k]} Q ≤ Q ≤ A_k 𝔼_{[1,k]} Q`) avoids quantifying
  over dual state spaces and replaces `D⁻¹` by `D⁻²` in the uniform lower bound on `h`, with all
  downstream theorems unaffected. -/
theorem main_theorem5
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem5Statement (𝔄 := 𝔄) :=
  theorem5

/-- **Theorem 6** (`\label{thm:loc3}` in `ThermoLimitSupportingLemmas.tex`):
**Pointwise norm convergence of the rescaled transfer-operator powers to a rank-one projection.**

### Mathematical Statement (Manuscript §IV.C, Eq. (216))
Define the rescaled transfer operator `ℒ̂_N := μ_N⁻¹ ℒ_N` and the rank-one projection
`Π(Q) := ρ_H(Q) h_N`. `Theorem6Statement` (`Paper/Statements/Theorem6.lean`) certifies:
1. **Pointwise norm convergence**: For every quasi-local observable `Q ∈ 𝒜_ℕ`,
   `lim_{n → ∞} ‖μ_N^{-n} ℒ_N^n(Q) - ρ_H(Q) h_N‖ = 0`.
2. **Lifted unconditional convergence**: For any nonnegative, antitone, summable `Ξ` and `K ≥ 1`,
   there exists `ℓ₀` such that for all `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`, admissibility holds and
   `μ_N^{-n} ℒ_N^n(Q) → ρ_H(Q) h_N` for every `Q ∈ 𝒜_ℕ`.

### Proof Outline & Source Modules (`Proofs/QTO/Tilt.lean`, `Contraction.lean`, `Loc3.lean`)
Conjugating `ℒ̂_N` by `h^{1/2}` produces the unital completely positive tilted map
`P(Q) = μ_N⁻¹ h^{-1/2} ℒ_N(h^{1/2} Q h^{1/2}) h^{-1/2}` (**Lemma 4**, Eq. (211)), which contracts
the spectral-diameter seminorm `‖·‖_{sp}` up to a local-seminorm tail `4 ‖Q‖_{N-ℓ-1}` (Eq. (214))
while shifting local approximations outward by `N` sites per step (Eq. (215)). Iterating these two
coupled inequalities drives `‖P^n(h^{-1/2} Q h^{-1/2})‖_{sp} → 0`, forcing `P^n` to collapse onto
scalar multiples of `𝟙` and hence `ℒ̂_N^n(Q) → ρ_H(Q) h_N`. -/
theorem main_theorem6
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem6Statement (𝔄 := 𝔄) :=
  theorem6

/-!
================================================================================
## Section 3: Decay of Correlations & Quantitative Rates (Theorem 7)
================================================================================

This section exposes the qualitative clustering certificates of **Theorem 7** (`main_theorem7`
below). In addition, because this file imports `Paper.CorrelationRates`, the `Publication`
namespace also re-exports the six **quantitative rate certificates** corresponding to Eqs. (6)–(8)
and (249)–(251) of the manuscript:

* **Conditional quantitative rates** (given admissible `N, ℓ` and explicit rate-smallness):
  - `Publication.theorem7_rate_exponential`: `Ξ(x) = c₀ e^{-νx}` ⟹ `Δ(r) ≤ C e^{-ν' r}` (`ν' > 0`).
  - `Publication.theorem7_rate_algebraic`: general algebraic `Ξ` (`α > 2`) ⟹
    `Δ(r) ≤ C log^{α-1}(e + r) / (1 + r)^{α - 2}` (using `log(e + r)` so the bound stays strictly
    positive at `r = 0` while matching `log(1 + r)` asymptotically).
  - `Publication.theorem7_rate_twoBody`: two-body algebraic `Ξ` (`α > 2`) ⟹
    `Δ(r) ≤ C / (1 + r)^{α - 2}` (logarithm-free power-law rate).

* **Lifted unconditional quantitative rates** (automatically discharging `Standing`, `Thresh`,
  `Summable Ξ` where applicable, and the rate-smallness inequalities `hsmall`, `hρs`, `hq1` for all
  `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`):
  - `Publication.theorem7_rate_exponential_unconditional`
  - `Publication.theorem7_rate_algebraic_unconditional`
  - `Publication.theorem7_rate_twoBody_unconditional`
-/

/-- **Theorem 7** (`\label{thm:decayCorr}` in `decayOfCorrelations.tex`, **Result 4** in `Intro.tex`):
**Decay of connected correlations in finite-volume and infinite-volume 1D quantum Gibbs states.**

### Mathematical Statement (Manuscript §IV.D, Eqs. (248)–(251), and §V, Eq. (293))
`Theorem7Statement` (`Paper/Statements/Theorem7.lean`) bundles three clustering certificates:

1. **Infinite-volume clustering (half-chain `ω_β^ℕ = ρ_H` and two-sided chain `ω_β^ℤ`)**:
   When block sizes `N` and `N + 1` are admissible, there exists an antitone decay function
   `Δ : ℕ → ℝ` with `lim_{r → ∞} Δ(r) = 0` such that for every `b, r : ℕ`, every local observable
   `X ∈ 𝒜_{[1,b]}`, and every quasi-local observable `Y ∈ 𝒜_ℕ` (shifted by `T_{b+r}` so its support
   lies in `[b + r + 1, ∞)` at distance `≥ r` from `[1, b]`):
   - `|ρ_H(X · T_{b+r}(Y)) - ρ_H(X) ρ_H(T_{b+r}(Y))| ≤ Δ(r) ‖X‖ ‖Y‖`, and
   - `|ω^ℤ(X · T_{b+r}(Y)) - ω^ℤ(X) ω^ℤ(Y)| ≤ Δ(r) ‖X‖ ‖Y‖` (uniformly in `b`).

2. **Uniform finite-volume clustering (`QTO.Hastings.corr_fin`, Eq. (293))**:
   There exists an antitone finite-volume decay profile `Δ_fin : ℕ → ℝ` with `lim_{r → ∞} Δ_fin(r) = 0`,
   **independent of the system size `a` and support sizes `b, c`**, such that whenever
   `b + r + c ≤ a`, `X ∈ 𝒜_{[1,b]}`, and `Y ∈ 𝒜_{[1,c]}`:
   `|ω_β^{[1,a]}(X · T_{b+r}(Y)) - ω_β^{[1,a]}(X) ω_β^{[1,a]}(T_{b+r}(Y))| ≤ Δ_fin(r) ‖X‖ ‖Y‖`.
   *(Crucial link to Section V: this finite-volume clustering bound supplies Hypothesis (i) of
   Theorem 8 / Lemma 12 for the finite spacer blocks `B_i`!)*

3. **Lifted unconditional clustering certificate**:
   For any nonnegative, antitone, summable `Ξ` and `K ≥ 1`, there exists `ℓ₀` such that for all
   `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`, admissibility holds **simultaneously** at block sizes `N` and `N + 1`,
   yielding the two-sided state `ω^ℤ` and clustering `Δ(r) → 0` without assuming `Standing` or `Thresh`.

### Proof Outline & Source Modules (`Proofs/QTO/DecayCorr.lean`, `FiniteCorr.lean`, `DecayRates*.lean`)
* Applying `j ≈ (b + r/2) / N` transfer steps integrates out `X` while keeping `T_{b+r}(Y)` at
  distance `≳ r/2` from the cut; approximate factorization of localized transfer operators
  (Eq. (154) / (226)) decouples `X` from `Y` up to `O(S_N(⌊r/2⌋))`, while the forgetting coefficient
  `η_N(⌊r/(2N)⌋ - 1)` bounds the collapse of the tilted image of `X` onto a scalar.
* Quantitative exponential and algebraic bounds on `η_N` are proved in `DecayRates.lean`–`DecayRates3.lean`
  (using a one-step invariance argument in the exponential regime and the dyadic doubling recursion
  Eqs. (284)–(292) in the algebraic regime) and exposed via `Paper/CorrelationRates.lean`. -/
theorem main_theorem7
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem7Statement (𝔄 := 𝔄) :=
  theorem7

/-!
================================================================================
## Section 4: Analyticity of the Free-Energy Density (Theorem 8)
================================================================================

This section exposes **Theorem 8** (`main_theorem8` below), proving the absence of finite-temperature
phase transitions—defined as joint holomorphy of the thermodynamic-limit free-energy density in
both complex inverse temperature `z` around any `β₀ > 0` and complex perturbation couplings
`λ = (λ₁, …, λ_m)` around `0`—for all translation-invariant 1D quantum Hamiltonians with finite
surface energy (`F₁ < ∞`, i.e., `α > 2`), clustering of correlations, and a Lieb–Robinson bound.

Because this file imports `Paper.Proofs.Theorem8`, the `Publication` namespace also re-exports:
* `Publication.theorem8_parameter_choice` (`Analytic.Params.choose`): The machine-checked proof of
  the sequential parameter-selection step in **Lemma 10** (Eqs. (399)–(404)), certifying that given
  long-range tail decay `J_W(L) → 0` as `L → ∞` and single-spacer defect decay `δ(L, M) → 0` as
  `M → ∞` (itself proved in **Lemma 12**, `Analytic.OneSpacer.oneSpacer_limit`), one can sequentially
  choose block size `L`, spacer size `M ≥ L`, temperature radius `0 < r_β ≤ min(1, r₀(L, M))`, and
  perturbation radius `λ_* > 0` so that the per-block Kotecký–Preiss bound Eq. (395) holds.
-/

/-- **Theorem 8** (`\label{thm:analyticity}` in `analytic.tex`, **Result 3** in `Intro.tex`):
**Joint holomorphy of the infinite-volume free-energy density around `(β₀, 0)`.**

### Mathematical Statement (Manuscript §V, Eqs. (299)–(307))
Let `E` be a complex normed space of control parameters (in the manuscript, `E = ℂ × ℂ^m` carrying
`(z, λ₁, …, λ_m)`), `U ⊆ E` an open complex neighborhood (polydisk around `(β₀, 0)`), and
`Uᵣ ⊆ U` a preconnected real slice containing `x₀ = (β₀, 0)` on which the finite-chain partition
functions `Z_n(x)` are real and strictly positive. Given a block-spacer polymer representation
`D : BlockRepresentation U sp` (`Z_n(z) = P(z)^n Q(z) Ξ_n(z)` with `Ξ_n` satisfying the per-block
Kotecký–Preiss activity bound) and `VitaliPorter U Uᵣ`, `Theorem8Statement`
(`Paper/Statements/Theorem8.lean`) bundles two certificates:

1. **Core Polymer + Kotecký–Preiss + Vitali–Porter Certificate (first conjunct)**:
   Assuming the real-slice normalized log-partition functions converge (`(1/n) log Re Z_n(x) → φ(x)`
   for all `x ∈ Uᵣ`), there exist a sequence of holomorphic logarithms `ℓ_n : E → ℂ` on `U` and a
   holomorphic limiting function `f : E → ℂ` on `U` such that:
   - `ℓ_n` is holomorphic on `U` and `exp(ℓ_n(z)) = Z_n(z)` for all `z ∈ U` (confirming in
     particular that `Z_n` is **zero-free** on `U` for all system sizes `n`);
   - `ℓ_n(x) = log(Re Z_n(x))` agrees with the real logarithm everywhere on the real slice `Uᵣ`;
   - `f` is complex differentiable (`DifferentiableOn ℂ f U`, i.e., jointly holomorphic on `U`);
   - `ℓ_n(z) / n → f(z)` locally uniformly on `U` (`TendstoLocallyUniformlyOn`); and
   - `f(x) = φ(x)` agrees with the thermodynamic real free-energy limit on `Uᵣ`.
   *(Dividing `f(z)` by `(-z)(L + M)` yields the jointly holomorphic free-energy density
   `ℱ_z(H_Λ, λ)` of Eq. (299).)*

2. **Lifted Fekete Certificate (second conjunct)**:
   Eliminates the real-slice convergence hypothesis `hφ` and proves it directly from QBP
   subadditivity `log Re Z_{m+n}(x) ≤ log Re Z_m(x) + log Re Z_n(x) + K(x)` (Eqs. (302)–(304)) and
   the linear lower bound `log Re Z_n(x) ≥ -c(x) n` on `Uᵣ` via Fekete's subadditive lemma
   (`Analytic.Fekete.free_energy_real`), then deduces full complex holomorphy on `U`.

### Supporting Proof Modules in `Proofs/Analytic/`
* `StarComp.lean` — Formalizes `⋆`-time-ordered multiplication (**Lemma 8**, Eq. (309)) and the
  subset expansion Eq. (320) (**Lemma 9**).
* `Holder.lean` — Proves the complex Gibbs Hölder inequality (**Lemma 11**, Eq. (340)) by induction
  and Hadamard three-lines interpolation without needing Schatten-norm libraries.
* `OneSpacer.lean` — Combines Hadamard three-lines interpolation on `0 ≤ Re ξ ≤ λ`, Lieb–Robinson
  truncation, and finite-volume clustering to prove `lim_{M → ∞} d_{L,M}(β₀) = 0` (**Lemma 12**).
* `TreeSum.lean`, `KP.lean`, `Polymer.lean` — Proves the Kotecký–Preiss theorem from scratch via
  Dobrushin's deletion–contraction induction (`Xi_ne_zero`, `exists_log`), vertex-peeling tree
  summation (Eq. (395)), and the uniform `O(n)` bound on `‖log Ξ_n‖` (**Lemma 10**).
* `Main.lean` — Normalizes the holomorphic branch `ℓ_n` across the preconnected real slice `Uᵣ`
  (`const_of_int_valued`) so that no principal-branch cut issues can arise as `n → ∞`, and applies
  `VitaliPorter` to pass to the holomorphic thermodynamic limit. -/
theorem main_theorem8
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] {sp : Ed → Finset V} :
    Theorem8Statement (E := E) (sp := sp) :=
  theorem8

end Publication
