# Module Guide: `Proofs/Analytic/` — From Decay of Correlations to Analyticity (§V)

* **Proof Library**: `Proofs/Analytic/` (10 proof modules + root module, ~2,400 lines of Lean 4)
* **Public Entry Points**: `Publication.main_theorem8` (`Publication.theorem8`) and `Publication.theorem8_parameter_choice` in [`MainResults.lean`](../../../MainResults.lean)
* **Manuscript Scope**: Section V (`analytic.tex`, **Theorem 8** / **Result 3**, **Lemmas 7–12**)
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/Analytic/Check.lean` and `Paper/AxiomAudit.lean`).

```bash
lake build Analytic
```

---

## 1. Certified Results and Manuscript Correspondence

| Manuscript Statement (`analytic.tex`) | Lean Declaration(s) | Source File |
| :--- | :--- | :--- |
| **Theorem 8**, real-slice convergence via perturbed Fekete subadditivity (Eqs. (304)–(305)) | `Analytic.Fekete.fekete_perturbed`, `free_energy_real`, `limit_along_blocks` | `Fekete.lean` |
| **Lemma 8** (`lemma:starComp`), $\star$-time-ordered exponential additivity (Eq. (309)) | `Analytic.StarComp.prod_add_expand`, `dyson_term_expand` | `StarComp.lean` |
| **Lemma 9**, subset expansion inside $\mathcal{T}_\star$ (Eq. (320)) | `Analytic.StarComp.expand_320` | `StarComp.lean` |
| **Lemma 11** (`lemma:holder`), complex Gibbs Hölder inequality (Eq. (340)) | `Analytic.Holder.holder_list`, `holder_gibbs` | `Holder.lean` |
| Strip bound $\|\widetilde{C}_i(\xi)\| \le 2$ on $0 \le \operatorname{Re}\xi \le \lambda$ | `Analytic.Holder.holder_strip` | `Holder.lean` |
| Kotecký–Preiss theorem (zero-freeness and holomorphic logarithm of $\Xi_\Lambda$) | `Analytic.KP.Xi_ne_zero`, `norm_Xi_ge`, `exists_log` | `KP.lean` |
| Vertex-peeling tree-sum induction (Eq. (395)) | `Analytic.Tree.Phi_le` | `TreeSum.lean` |
| **Lemma 10** (`lemma:KP`), polymer KP criterion and linear bound on $\|\log \Xi_\Lambda\|$ | `Analytic.Polymer.KP_criterion`, `total_le`, `log_bound` | `Polymer.lean` |
| **Lemma 12** (`lemma:oneSpacer`), Gaussian Hadamard three-lines bound (Eqs. (370)–(371)) | `Analytic.OneSpacer.three_lines_gauss` | `OneSpacer.lean` |
| **Lemma 12**, imaginary-line Lieb–Robinson + clustering estimate (Eqs. (366)–(369)) | `Analytic.OneSpacer.imag_line_bound` | `OneSpacer.lean` |
| **Lemma 12**, master defect bound and spacer limit $\lim_{M \to \infty} d_{L,M}(\beta_0) = 0$ (Eqs. (351), (375)) | `Analytic.OneSpacer.term_bound`, `master_bound`, `oneSpacer_limit` | `OneSpacer.lean` |
| **Lemma 10**, sequential parameter choice of $(L, M, r_\beta, \lambda_*)$ (Eq. (404)) | `Analytic.Params.choose` (`Publication.theorem8_parameter_choice`), `sum_exp_sub_one_le` | `Params.lean` |
| **Theorem 8** (`thm:analyticity`), real-slice branch normalization and Vitali–Porter assembly | `Analytic.Main.const_of_int_valued`, `Analytic.Main.analyticity` (`Publication.theorem8`) | `Main.lean` |

---

## 2. Key Mathematical Techniques in the Formalization

* **Complex Gibbs Hölder Inequality Without Schatten Norms (`Holder.lean`)**:
  Because Mathlib does not yet formalize non-commutative $L^p$ / Schatten Hölder inequalities, the trace estimate
  $$|\mathrm{Tr}(P^{w_1} O_1 \cdots P^{w_n} O_n R)| \le (\mathrm{Tr}\, P) \|R\| \prod_{j=1}^n \|O_j\| \qquad \Big(\operatorname{Re} w_j \ge 0,\ \sum_{j=1}^n \operatorname{Re} w_j = 1\Big)$$
  is proved directly by induction on $n$ using Mathlib's Hadamard three-lines theorem on the vertical strip $0 \le \operatorname{Re}\xi \le 1$ applied to $\xi \mapsto \mathrm{Tr}(P^\xi O_1 \prod_{j \ge 2} P^{(1-\xi)c_j} O_j R)$: on $\operatorname{Re}\xi = 0$, trace cyclicity absorbs $P^{i y} O_1$ into $R$ and invokes the induction hypothesis; on $\operatorname{Re}\xi = 1$, all remaining powers $P^{(1-\xi)c_j}$ are unitary. Allowing complex exponents unifies Lemma 11 (`holder_gibbs`) and the strip bound (`holder_strip`) required in Lemma 12 into a single theorem.
* **Self-Contained Proof of the Kotecký–Preiss Theorem via Dobrushin's Induction (`KP.lean`)**:
  Rather than axiomatizing the Kotecký–Preiss cluster expansion from the literature, `KP.lean` proves zero-freeness and holomorphic-logarithm bounds directly for finite polymer sets via the deletion–contraction recursion $\Xi(S \cup \{\gamma\}) = \Xi(S) + w(\gamma)\Xi(S \setminus N[\gamma])$. Strong induction establishes $|\Xi(S \setminus \{\gamma\})| \le e^{|w(\gamma)|e^{a(\gamma)}}|\Xi(S)|$, implying $\Xi(S) \ne 0$, $|\Xi(S)| \ge \exp(-\sum_\gamma |w(\gamma)|e^{a(\gamma)})$, and existence of a holomorphic logarithm $L = \sum_k \mathrm{Log}(\Xi(S_k)/\Xi(S_{k-1}))$ (with each ratio inside $|r - 1| \le 1/2$) satisfying $|L| \le \frac{3}{2}\sum_\gamma |w(\gamma)|e^{a(\gamma)}$ on arbitrary multi-variable complex parameter domains.
* **Exact Vertex-Peeling Tree Induction (`TreeSum.lean`)**:
  Equation (395) is formalized without double-counting ambiguity by inducting over subsets of hyperedges and peeling one block vertex at a time via $\Psi(T, W \cup \{v\}) \le (1 + \Phi(T, v))\Psi(T, W)$, where $\Psi(T, W)$ sums over compatible polymer families every component of which meets $W$.

---

## 3. Hypotheses and Structural Interfaces

### Verification of the Three Physical Hypotheses of Theorem 8
1. **Finite surface energy ($F_1 < \infty$)**: Enters quantitatively through $C_1 = 2 d^2 F_1$ in `OneSpacer.master_bound`, the vanishing boundary-truncation tail $C_2(\ell) = 2 d^2 D_L(\ell) \to 0$ as $\ell \to \infty$, the long-range block tail $J_W(L) \to 0$ as $L \to \infty$ in `Params.choose`, and the QBP subadditivity constant in `Fekete.free_energy_real`.
2. **Lieb–Robinson locality ($\theta_T(r) \to 0$, Eq. (294))**: Certified in `Proofs/LRNotes/` across all three interaction regimes (`row1_G`, `row2_G`, `row3_G`), uniformly in the finite volume $\Lambda$ (in particular for each spacer $\Lambda = B_i$).
3. **Uniform finite-volume clustering ($\Delta(r) \to 0$, Eq. (293))**: Certified in `Proofs/QTO/FiniteCorr.lean` (`QTO.Hastings.corr_fin`, `Δfin_anti`, `Δfin_tendsto`, bundled in `Publication.theorem7`), uniformly in the interval length $a$ and observable support sizes.

### Explicit Structural Interfaces in `Analytic.Main`
* **Multi-block partial-trace representation (`Analytic.Main.BlockRepresentation`)**: Encapsulates the $n$-block factorization $Z_n(z) = P(z)^n Q(z) \Xi_n(z)$ (Lemma 7, Eq. (297)), the activity product majorant $|w(\Gamma)| \le \prod_{g \in \Gamma}\zeta(g)$ (Eq. (376)), and the per-block KP sum bound Eq. (395) established by `OneSpacer.oneSpacer_limit` and `Params.choose`.
* **Several-variable Vitali–Porter theorem (`Analytic.Main.VitaliPorter`)**: Packages the classical normal-families convergence theorem upgrading uniform boundedness on an open domain $U \subset E$ and convergence on a preconnected real slice $U_r \subset U$ to locally uniform convergence on $U$ with a holomorphic limit.

---

## 4. Technical Refinements Documented by the Formalization

1. **Holomorphic branch normalization on the real slice**: Because $Z_n(z)$ can wind around the origin in $\mathbb{C}$ as $n$ grows, the principal branch $\mathrm{Log}\, Z_n(z)$ need not remain continuous on a fixed neighborhood $U$ uniformly in $n$. Instead, `Analytic.Main.analyticity` constructs $\ell_n(z) = n\,\mathrm{Log}\, P(z) + \mathrm{Log}\, Q(z) + L_n(z) - i m_n$ where $m_n \in 2\pi\mathbb{Z}$ is proved constant along the preconnected real slice $U_r$ (`const_of_int_valued`), guaranteeing that $\ell_n$ is holomorphic on $U$ and coincides with the real logarithm everywhere on $U_r$.
2. **Sequential order of KP parameter choices (`Params.choose`)**: Ensuring that $K_0$ in Eq. (390) is independent of $L$ and $M$ requires choosing $L$ first, then $M \ge L$, then $0 < r_\beta \le \min(1, r_0(L, M))$ below the finite-volume continuity radius $r_0(L, M)$, and finally $\lambda_* > 0$. `Params.choose` makes this quantifier order explicit and bounds multi-edge residual sums cleanly via $\sum_e (e^{x_e} - 1) \le e^{\sum_e x_e} - 1$ (`sum_exp_sub_one_le`).
3. **Reflexive polymer incompatibility (`Polymer.Inc`)**: In Lemma 10, the Kotecký–Preiss sum over $\Gamma \not\sim \Gamma_0$ includes $\Gamma = \Gamma_0$ (`Γ = Γ' ∨ (supp Γ ∩ supp Γ').Nonempty`), matching the reflexive incompatibility relation required by Dobrushin's induction in `KP.lean`.
4. **Linear lower bound in Fekete's lemma (`Fekete.free_energy_real`)**: To rule out convergence to $-\infty$, perturbed subadditivity $a_{m+n} \le a_m + a_n + K$ is paired with the linear lower bound $\log Z_n \ge -c n$ (physically immediate from $\mathrm{Tr}(e^{-\beta_0 H_\Lambda}) \ge d^{|\Lambda|} e^{-\beta_0\|H_\Lambda\|}$).

---

## 5. Module Dependency Order

```text
Fekete · StarComp · Holder · TreeSum ──▶ KP ──▶ Polymer ──▶ Main · OneSpacer · Params ──▶ Check
```
