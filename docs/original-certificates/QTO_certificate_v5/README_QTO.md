# Module Guide: `Proofs/QTO/` — Quantum Transfer Operators, Thermodynamic Limit & Correlation Decay (§IV & Appendix C)

* **Proof Library**: `Proofs/QTO/` (31 modules, ~7,850 lines of Lean 4)
* **Public Entry Points**: `Publication.main_theorem4`–`main_theorem7` (`theorem4`–`theorem7`), `Publication.theorem7_rate_*`, and `Publication.theorem7_rate_*_unconditional` in [`MainResults.lean`](../../../MainResults.lean) and [`Paper/CorrelationRates.lean`](../../../Paper/CorrelationRates.lean)
* **Manuscript Scope**: Section IV (`quantumTransfer.tex`, `QBPtransferOperator.tex`, `ThermoLimitSupportingLemmas.tex`, `decayOfCorrelations.tex`) and Appendix C (`TiltedOperators.tex`) — **Theorems 4–7** (**Result 4**), **Lemmas 1–6**, and **Lemma 13**
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/QTO/Check.lean` and `Paper/AxiomAudit.lean`).

```bash
lake build QTO.Main QTO.DecayRates3 QTO.FiniteCorr
```

---

## 1. Overview of Certified Results

### 1.1 Thermodynamic Limit of Gibbs States and Free Energy (`QTO/Main.lean`, Theorem 4)
* **`QTO.thermodynamic_limit`**:
  1. *Half-chain Gibbs limit*: $\lim_{a \to \infty} \omega_\beta^{[1,a]}(Q) = \rho_H(Q)$ for **every** quasi-local observable $Q \in \mathcal{A}_{\mathbb{N}}$ (extending convergence from local to all quasi-local observables).
  2. *Eigenstate uniqueness*: Any continuous linear functional $\rho$ with $\rho(\mathbbm{1}) = 1$ and $\rho \circ \mathcal{L}_N = \mu_N \rho$ satisfies $\rho = \rho_H$.
  3. *Normalized power convergence (**Theorem 6**)*: $\lim_{n \to \infty} \|\mu_N^{-n}\mathcal{L}_N^n(Q) - \rho_H(Q)h_N\| = 0$.
  4. *Free-energy density limit*: $\lim_{a \to \infty} \frac{1}{a}\log\mathcal{Z}_{[1,a]} = \frac{1}{N}\log\mu_N$ (independent of $N$).
* **`QTO.thermodynamic_limit_Z`**:
  When block sizes $N$ and $N + 1$ are admissible, $\rho_H$ is independent of $N$ and extends uniquely via $\omega_\beta^{\mathbb{Z}}(Y) = \lim_{k \to \infty} \rho_H(T_k Y)$ to a translation-invariant state $\omega_\beta^{\mathbb{Z}}$ on the two-sided chain ($\omega_\beta^{\mathbb{Z}} \circ T_1 = \omega_\beta^{\mathbb{Z}}$).

### 1.2 Infinite-Volume and Finite-Volume Decay of Correlations (`QTO/DecayCorr.lean`, `FiniteCorr.lean`, Theorem 7)
* **Infinite-volume clustering (`QTO.decayCorr`, `QTO.QBPType.rhoH_corr`)**:
  In both the two-sided Gibbs state $\omega_\beta^{\mathbb{Z}}$ and the half-chain Gibbs state $\omega_\beta^{\mathbb{N}} = \rho_H$, for every $b, r \in \mathbb{N}$, $X \in \mathcal{A}_{[1,b]}$, and $Y \in \mathcal{A}_{\mathbb{N}}$,
  $$|\omega_\beta^{\mathbb{Z}}(X\, T_{b+r}(Y)) - \omega_\beta^{\mathbb{Z}}(X)\,\omega_\beta^{\mathbb{Z}}(Y)| \le \Delta(r)\|X\|\|Y\|,$$
  uniformly in $b$, where $\Delta(r)$ is antitone and $\lim_{r \to \infty} \Delta(r) = 0$.
* **Uniform finite-volume clustering (`QTO.Hastings.corr_fin`, Eq. (293))**:
  For every $b + r + c \le a$, $X \in \mathcal{A}_{[1,b]}$, and $Y \in \mathcal{A}_{[1,c]}$,
  $$|\omega_\beta^{[1,a]}(X\, T_{b+r}(Y)) - \omega_\beta^{[1,a]}(X)\,\omega_\beta^{[1,a]}(T_{b+r}(Y))| \le \Delta_{\mathrm{fin}}(r)\|X\|\|Y\|,$$
  with $\Delta_{\mathrm{fin}}$ independent of $(a, b, c)$, antitone, and satisfying $\lim_{r \to \infty} \Delta_{\mathrm{fin}}(r) = 0$. This supplies the finite-volume spacer clustering input required in Section V (Lemma 12 / Theorem 8).

### 1.3 Quantitative Correlation Decay Rates (`QTO/DecayRates*.lean`, `Paper/CorrelationRates.lean`)
Both the one-step exponential invariance argument and the dyadic doubling recursion (`QTO.rate_recursion`) for algebraic forgetting coefficients $\eta_N$ (Eqs. (276)–(292)) are certified:

| Interaction Regime | QBP Tail Profile $\Xi(x)$ | Certified Correlation Rate $\Delta(r)$ | Core Lean Theorem |
| :--- | :--- | :--- | :--- |
| **Exponential** | $\Xi(x) = c_0 e^{-\nu x}$ ($\nu > 0$) | $C e^{-\nu' r}$, $\nu' > 0$ | `QTO.QBPType.decay_exp` |
| **General algebraic** ($\alpha > 2$) | $\min\{N(1+x)^{1-\alpha}, (1+x)^{2-\alpha}\} + \big(\frac{\log(e+x)}{1+x}\big)^{\alpha-1}$ | $C \frac{\log^{\alpha-1}(e+r)}{(1+r)^{\alpha-2}}$ | `QTO.QBPType.decay_algLog_sharp` |
| **Two-body algebraic** ($\alpha > 2$) | $\min\{N(1+x)^{1-\alpha}, (1+x)^{2-\alpha}\}$ | $\frac{C}{(1+r)^{\alpha-2}}$ | `QTO.QBPType.decay_twoBody` |
| **General log-power law** | $c_0 \log^s(e+x)(1+x)^{-(p+1)}$ ($p > 0, s \ge 0$) | $C \log^s(e+r)(1+r)^{-p}$ | `QTO.QBPType.decay_logalg` |

Moreover, `QTO.eventually_admissible` (`Admissible.lean`) and `Publication.theorem7_rate_*_unconditional` (`Paper/CorrelationRates.lean`) prove that all admissibility and rate-smallness hypotheses hold automatically for all sufficiently large $\ell$ and $N \ge 2\ell + 1$.

---

## 2. Detailed Lemma-by-Lemma Mapping

| Manuscript Statement | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| **Lemma 1** (`lemma:QBPprop`), Item 1: $\|\Phi^{\pm 1}\| \le K$ | `QTO.Flow.dress`, `QTO.Dyn.norm_gen_le`, `QTO.fβ_prob` | `TOE.lean`, `QBPLayer.lean`, `Fbeta.lean` |
| **Lemma 1**, Items 2–3: Duhamel flow stability, generator locality & $D_n$ sums | `QTO.Flow.norm_sub_le`, `QTO.Dyn.norm_gen_sub_le`, `QTO.Dyn.norm_gen_sub_E_le`, `QTO.Dn_le` | `TOE.lean`, `QBPLayer.lean` |
| **Lemma 2** (`lemma:transferOp`): QBP transfer operator & boundary error | `QTO.QBPType.ofFlows`, `QTO.Lmap_close_of_flows` | `QBPLayer.lean` |
| **Lemma 3** (`lemma:RuelleCone`): Ruelle cone bounds & invariance $\mathcal{L}_N \mathcal{C}(\vec{A}) \subseteq \mathcal{C}(\vec{A})$ | `QTO.Cone`, `QTO.QBPType.cone_invariant` | `Cone.lean`, `Invariance.lean` |
| **Theorem 5** (`thm:fixedPoint`): Constructive Perron–Frobenius eigenpair $(h, \mu_N)$ & $\rho_H$ | `QTO.QBPType.gseq_cauchy`, `hvec_spec`, `Lit_one_bounds`, `rhoH_L`, `rhoH_hN` | `FixedPoint.lean`, `Loc3.lean`, `State.lean` |
| **Lemmas 4, 6 & 13** (`lemma:localization`, `lemma:decCorr`, `lemma:abstract`): Tilted UCP contraction | `QTO.Tilt.contraction`, `tails`, `telescope`, `decouple`, `osc_decay` | `Tilt.lean`, `Contraction.lean`, `Tails.lean`, `Telescope.lean`, `Recursion.lean` |
| **Theorem 6** (`thm:loc3`): Norm convergence $\mu_N^{-n}\mathcal{L}_N^n(Q) \to \rho_H(Q)h_N$ | `QTO.QBPType.loc3` | `Loc3.lean` |
| **Lemma 5** (`lemma:finiteVolume`): Finite-volume sequential product comparison | `QTO.Hastings.finiteVolume`, `omega_close` | `FiniteVolume.lean`, `ThermoLimit.lean` |
| Automatic admissibility & non-vacuity of axioms | `QTO.admissible`, `eventually_admissible`, `QTO.Model.nonvacuous` | `Admissible.lean`, `Model.lean` |

---

## 3. Structural Interfaces and Formalization Refinements

### Algebraic and Dynamical Interfaces
1. **Half-chain algebra (`QTO.Chain` in `Chain.lean`)**: Models $\mathcal{A}_{\mathbb{N}}$ as a unital star-ordered $C^*$-algebra equipped with closed monotone local $\star$-subalgebras `loc S` commuting on disjoint regions, conditional expectations `E k` ($\mathbb{E}_{[1,k]}$) with quasi-locality $\|X - \mathbb{E}_{[1,k]}X\| \to 0$, isometric right shifts `T k`, and weighted slice maps `Sl N` ($T_{-N}\mathrm{Tr}_{[1,N]}(e^{-\beta H_{[1,N]}}\,\cdot\,)$).
2. **QBP ODE flows and Hastings trace identity (`QTO.Flow` in `TOE.lean`, `QTO.Hastings` in `FiniteVolume.lean`)**: `QTO.Flow` models differentiable solutions of $\Phi' = g\Phi$, $\widetilde{\Phi}' = -\widetilde{\Phi}g$, from which all Grönwall and Duhamel estimates are machine-checked. `QTO.Hastings.transfer` encodes the finite-volume trace identity $\mathrm{Tr}_{[1,a+N]}(e^{-\beta H_{[1,a+N]}}Q) = \mathrm{Tr}_{[1,a]}(e^{-\beta H_{[1,a]}}\mathcal{L}_{(N,a+N)}(Q))$.

### Constructive Improvements Over the Paper Proofs
1. **Constructive Perron–Frobenius fixed point (no Schauder–Tychonoff)**: Instead of invoking Schauder–Tychonoff on a weak-$*$ compact convex set, `FixedPoint.lean` proves that the normalized iterates $g_{n+1} = \mathcal{L}_N(g_n)/\|\mathcal{L}_N(g_n)\|$ satisfy $\|g_{n+p} - g_n\| \le D^2\,\mathrm{osc}(P^{(0,n)} g_p) \to 0$ uniformly in $p$, yielding $h = \lim_{n \to \infty} g_n$ by norm completeness.
2. **Direct operator-order Ruelle cone**: Defining $\mathcal{C}(\vec{A})$ directly via the operator inequalities $A_k^{-1}\mathbb{E}_{[1,k]}Q \le Q \le A_k \mathbb{E}_{[1,k]}Q$ avoids dual state-space quantification and produces the uniform sandwich $D^{-2}\mathbbm{1} \le h \le \mathbbm{1}$ ($D = 4K^4$).
3. **Square-root perturbation via Löwner operator monotonicity (`Sqrt.lean`)**: Replaces the improper integral identity Eq. (C18) by the elementary $C^*$-algebraic inequality $\|\sqrt{a} - \sqrt{b}\| \le \|a - b\| / (2\sqrt{\kappa})$ for $a, b \ge \kappa\mathbbm{1}$.
4. **Discrete Grönwall telescoping in finite volume (`FiniteVolume.lean`)**: Writing $\mathcal{L}^{[n]} - \mathcal{L}_N^n = \sum_{k < n} \mathcal{L}_N^k (\mathcal{L}_{(N,\cdot)} - \mathcal{L}_N)\mathcal{L}^{[n-k-1]}$ uses the bulk bound $\|\mathcal{L}_N^k\| \le 2 D^2 \mu_N^k$ and closes in one discrete Grönwall step without requiring finite-volume backward tilted operators $\widetilde{P}_k$ for infinite-volume clustering.
5. **Chinese-Remainder-Theorem two-sided limit (`Infinite.lean`)**: Aligning transfer operators at coprime block sizes $N$ and $N + 1$ shows constructively that $\rho_H(T_k Y)$ converges along all residue classes modulo $N$ to the same translation-invariant limit $\omega_\beta^{\mathbb{Z}}(Y)$.

---

## 4. Module Dependency Order

```text
Order ─▶ Sqrt ─▶ PMap ─▶ Chain ─▶ Cone ─▶ Invariance ─▶ Local ─▶ Tilt ─▶ Contraction
  ─▶ Telescope ─▶ Tails ─▶ Recursion ─▶ FixedPoint ─▶ Limit ─▶ Loc3 ─▶ State
  ─▶ FiniteVolume ─▶ ThermoLimit ─▶ Infinite ─▶ Admissible ─▶ TOE ─▶ Fbeta ─▶ QBPLayer
  ─▶ Main ─▶ Model ─▶ DecayCorr ─▶ DecayRates ─▶ DecayRates2 ─▶ DecayRates3 ─▶ FiniteCorr ─▶ Check
```
