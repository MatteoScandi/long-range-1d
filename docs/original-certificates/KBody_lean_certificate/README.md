# Module Guide: `Proofs/KBody/` — $k$-Body Exponentially Decaying Interactions & Infinite-Volume Limit (Appendix A & Theorem 1)

* **Proof Library**: `Proofs/KBody/` (3 modules + root module, ~970 lines of Lean 4, building on `Proofs/Thm1/` and `Proofs/Thm2/Upper.lean`)
* **Public Entry Point**: `Publication.main_theorem1_thermodynamic_limit` (`Publication.theorem1_thermodynamic_limit`) in [`MainResults.lean`](../../../MainResults.lean)
* **Manuscript Scope**: Appendix A (`kBodiesExp.tex`, `app:kBodiesExp`) and the thermodynamic-limit assertion of **Theorem 1** / **Result 1** (§III.A)
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/KBody/Check.lean` and `Paper/AxiomAudit.lean`).

```bash
lake build KBody
```

---

## 1. Mathematical Setting and Main Certified Theorems

Let `𝔄 : Thm1.QuasiLocal A` be a quasi-local structure over a complete normed $\mathbb{C}$-algebra `A`, where local subalgebras `𝔄.L X` (`X : Finset ℤ`) are monotone in `X` and commute on disjoint regions. Fix a body rank $k \ge 2$ (including two-body models at $k = 2$), a decay rate $\xi > 0$, and an interaction $\Phi : \mathrm{Finset}\,\mathbb{Z} \to A$ satisfying $\Phi(X) \in \mathfrak{A}.L(X)$ and
$$\|\Phi(X)\| \le M e^{-\xi\,\mathrm{diam}(X)}$$
(setting $M = 1$ matches the normalization of the manuscript). On any finite region $\Lambda \subset \mathbb{Z}$, the $k$-body Hamiltonian is $H_\Lambda = \sum_{X \subseteq \Lambda,\, 2 \le |X| \le k} \Phi(X)$, generating complex time evolution $\tau_z^\Lambda(Q) = e^{iz H_\Lambda} Q e^{-iz H_\Lambda}$ for $Q \in \mathfrak{A}.L(S)$ ($S \ne \emptyset$).

Define the effective two-body rate $\beta = \xi / (2k)$, combinatorial prefactor $C_k = 2 \exp\!\big(2 / (e^{\xi / (2(k-1))} - 1)\big)$, and majorant
$$K_k(|z|) := \mathcal{B}_{\xi/(2k)}\!\Big(2 M C_k |z| \, e^{2 M C_k |z| q_{\xi/(2k)}}\Big)^{2|S|},$$
where $\mathcal{B}_{\xi/(2k)}$ is the entire majorant from Theorem 1 (`Thm1.Bξ`).

### Theorem K.1 — Volume-Uniform $k$-Body Operator Bound (`KBody.kbody_tau`)
For every finite volume $\Lambda \subset \mathbb{Z}$ and every $z \in \mathbb{C}$,
$$\|\tau_z^\Lambda(Q)\| \le \|Q\| \cdot K_k(|z|).$$

### Theorem K.2 — Entire Infinite-Volume Thermodynamic Limit (`KBody.kbody_thermodynamic_limit`)
Along the exhausting symmetric intervals $\Lambda_L = [-L, L]$, there exists a limiting dynamics $\tau^\infty(Q) : \mathbb{C} \to A$ such that:
1. $\tau^\infty(Q)$ is complex analytic (`AnalyticAt ℂ`) at every $z \in \mathbb{C}$ (i.e., entire);
2. $\tau_z^{[-L,L]}(Q) \to \tau_z^\infty(Q)$ as $L \to \infty$, uniformly on every closed disk $\{|z| \le R\} \subset \mathbb{C}$;
3. $\|\tau_z^\infty(Q)\| \le \|Q\| \cdot K_k(|z|)$ for all $z \in \mathbb{C}$.

---

## 2. Correspondence with Appendix A (`kBodiesExp.tex`)

| Manuscript Object (`kBodiesExp.tex`) | Lean Declaration | Mathematical Role |
| :--- | :--- | :--- |
| $k$-body cluster process $T_n^{(k)}$ | `KBody.Tk`, `adK_pow_le` | $\|\mathrm{ad}_{H_\Lambda}^n(Q)\| \le \|Q\| (2M)^n T_n^{(k)}(S)$ |
| Potential $D(S_j, \tilde{S}_j) = \sum_{x \in S_j} \mathrm{dist}(x, \tilde{S}_j)$ (Eq. (A1)) | `KBody.Dpot`, `dist` | Tracks spatial spread of $k$-body active sets relative to auxiliary two-body sets |
| One-step potential variation (Eqs. (A2)–(A6)) | `KBody.pot_step` | $D(S \cup X, \tilde{S} \cup \{\tilde{x}, \tilde{y}\}) + |\tilde{x} - \tilde{y}| \le D(S, \tilde{S}) + k\,\mathrm{diam}(X)$ |
| Preimage domination bound (Eqs. (A7)–(A9)) | `KBody.Tk_le`, `Tk_le_T` | $T_n^{(k)}(S) \le C_k^n e^{\beta D(S, \tilde{S})} T_n(\tilde{S})$ against two-body weights at rate $\beta = \xi/(2k)$ |
| Fiber constant bound (Eq. (A10)) | `KBody.hC_explicit` | $\sum_{X \ni v,\, 2 \le |X| \le k} e^{-(\xi/2)\,\mathrm{diam}(X)} \le \exp\!\big(2/(e^{\xi/(2(k-1))} - 1)\big)$ |
| Global majorant bound (Eq. (A11)) | `KBody.series_bound`, `kbody_tau` | Theorem K.1 |
| Infinite-volume entireness | `KBody.coeff_tendsto`, `kbody_thermodynamic_limit` | Theorem K.2 (`Publication.theorem1_thermodynamic_limit`) |

---

## 3. Proof Architecture

1. **Dynamic-Programming Domination (`KBody/Main.lean`)**:
   Rather than choosing a global trajectory map $t_n \mapsto \tilde{t}_n$ a posteriori, the domination is formulated inductively on pairs $(S, \tilde{S})$ with $\tilde{S} \subseteq S$, carrying the potential weight $e^{\beta D(S, \tilde{S})}$. At each step, an active anchor $x_j \in X \cap S$ is projected to a nearest point $\tilde{x}_j \in \tilde{S}$, paired with a distinct site $\tilde{y}_j \in X \setminus \{\tilde{x}_j\}$, and summed over all admissible supports $X$ ($2 \le |X| \le k$) producing $(\tilde{x}_j, \tilde{y}_j)$. Using $e^{-(\xi/2)\,\mathrm{diam}(X)} \le \prod_{x \in X \setminus \{v\}} e^{-b|x - v|}$ with $b = \xi / (2(k-1))$ bounds the fiber sum uniformly across all cardinalities $2 \le |X| \le k$.
2. **Direct Banach-Algebra Thermodynamic Limit (`KBody/Limit.lean`)**:
   * *Termwise commutator convergence*: For each order $n$, $\mathrm{ad}_{H_{[-L,L]}}^n(Q)$ converges in norm to a limit $c_n \in A$ as $L \to \infty$ by induction on $n$ and dominated series convergence (Tannery's theorem), using Theorem K.1 at $|z| = 1$ to obtain volume-independent factorial bounds on $\mathrm{ad}_{H_\Lambda}^n([\Phi(X), Q])$.
   * *Entire power series*: Passing to the limit $L \to \infty$ in finite-volume partial sums yields $\sum_{n < N} \frac{r^n}{n!}\|c_n\| \le \|Q\| K_k(r)$ for all $r \ge 0$, so $\tau_z^\infty(Q) := \sum_{n=0}^\infty \frac{(iz)^n}{n!} c_n$ defines a `FormalMultilinearSeries` with infinite radius of convergence, certifying `AnalyticAt ℂ` everywhere on $\mathbb{C}$ and uniform convergence on every closed disk $\{|z| \le R\}$ without needing finite-dimensional matrix compactness.

---

## 4. Module Map

* `Proofs/KBody/Main.lean` — Geometry on $\mathbb{Z}$, potential $D(S, \tilde{S})$, $k$-body to two-body domination, fiber constant $C_k$, and `kbody_tau`.
* `Proofs/KBody/Limit.lean` — Convergence of nested commutator coefficients, `FormalMultilinearSeries` analyticity on $\mathbb{C}$, and `kbody_thermodynamic_limit`.
* `Proofs/KBody/Check.lean` — `#print axioms` verification.
