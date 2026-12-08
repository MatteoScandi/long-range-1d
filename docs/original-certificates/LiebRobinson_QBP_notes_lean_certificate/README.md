# Module Guide: `Proofs/LiebRobinson/` — Exponential Lieb–Robinson Bound (Appendix B.1)

* **Proof Library**: `Proofs/LiebRobinson/` (6 modules + root module)
* **Primary Theorems**: `LiebRobinson.lieb_robinson`, `LiebRobinson.lieb_robinson_card`, `LiebRobinson.lieb_robinson_1D`
* **Manuscript Scope**: Appendix B.1 (`LR.tex`, `subsec:ExpDecLR`, Eq. (B4) / `eq:expLR`), also supplying the short-range input to `Proofs/PowerLaw/` and `Proofs/TwoBody/`
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/LiebRobinson/Check.lean`).

```bash
lake build LiebRobinson
```

---

## 1. Context and Mathematical Setting

This library provides a self-contained, general $C^*$-algebraic proof of the Nachtergaele–Sims exponential Lieb–Robinson bound on arbitrary pseudometric spaces, together with its one-dimensional interval specialization Eq. (B4):

* **Lattice Geometry**: Any pseudometric space `V` (specialized to $V = \mathbb{Z}$ with $d(x, y) = |x - y|$ in `OneD.lean`).
* **Observable Algebra**: Any unital $C^*$-algebra `𝔄` (`[CStarAlgebra 𝔄]`) equipped with a localization family `loc : Set V → Set 𝔄` satisfying disjoint-support commutativity (`X ∩ Y = ∅ ⟹ [loc X, loc Y] = 0`).
* **Hamiltonian and Dynamics**: A finite family of self-adjoint interaction terms $\Phi_i \in \mathrm{loc}(S_i)$ ($i \in \iota$, $S_i$ finite and nonempty) generating $H = \sum_{i \in \iota} \Phi_i$ and real-time Heisenberg evolution $\tau_t(B) = e^{itH} B e^{-itH}$ via Mathlib's unitary exponential `selfAdjoint.expUnitary` (`Dynamics.lean`).
* **Nachtergaele–Sims Interaction Norm**:
  $$\sup_{x \in V} \sum_{i\,:\, x \in S_i} \|\Phi_i\| \cdot |S_i| \cdot e^{\mu\,\mathrm{diam}(S_i)} \le K \qquad (\mu > 0).$$
  All resulting Lieb–Robinson constants depend solely on $(\mu, K)$ and are completely independent of the system volume $|\Lambda|$.

---

## 2. Certified Theorems

| Lean Declaration | Formalized Bound |
| :--- | :--- |
| `LiebRobinson.norm_comm_τ_le_two` | Isometry bound $\|[A, \tau_t(B)]\| \le 2\|A\|\|B\|$ for all $t \in \mathbb{R}$ |
| `LiebRobinson.lieb_robinson` | General surface-sum bound for $A \in \mathrm{loc}(X)$, $B \in \mathrm{loc}(Y)$, $X \cap Y = \emptyset$, $t \in \mathbb{R}$: $\|[A, \tau_t(B)]\| \le 2\|A\|\|B\|(e^{2K\|t\|} - 1)\sum_{x \in X} e^{-\mu\,d(x, Y)}$ |
| `LiebRobinson.lieb_robinson_card` | Cardinality form: $\|[A, \tau_t(B)]\| \le 2\|A\|\|B\|\,\|X\|(e^{2K\|t\|} - 1)e^{-\mu\,d(X, Y)}$ |
| `LiebRobinson.lieb_robinson_1D` | **1D interval bound (Eq. (B4))**: For $X = [a, b] \subset \mathbb{Z}$ disjoint from $Y$, $\|[A, \tau_t(B)]\| \le \|A\|\|B\|\min\!\big\{2,\, (e^{v_{\mathrm{LR}}\|t\|} - 1)e^{-\mu\,d(X, Y)}\big\}$ with $v_{\mathrm{LR}} = \frac{8K}{1 - e^{-\mu}}$ |

---

## 3. Proof Strategy

The formalization avoids time-ordered Dyson integrals entirely, working exclusively with time-independent $C^*$-unitaries `exp(t • (I • H))`:

1. **Interaction-Picture Differential Inequality (`Bound.lean`)**: Splitting $H = H_1 + V_X$ where $H_1$ sums terms disjoint from $X$ (so $[H_1, A] = 0$), the rotated commutator $F(t) = e^{-itH_1}[A, \tau_t(B)]e^{itH_1}$ has norm $\|[A, \tau_t(B)]\|$ and derivative $F'(t) = e^{-itH_1}[A, [i V_X, \tau_t(B)]]e^{itH_1}$ by the Jacobi identity, giving $\|F'(t)\| \le 2\|A\|\sum_{S_j \cap X \ne \emptyset}\|[\Phi_j, \tau_t(B)]\|$.
2. **Sup-Norm Vector Grönwall Estimate (`term_bound`)**: Applying Step 1 to each interaction term $A = \Phi_i$ and rescaling $G_i(t) = \frac{e^{\mu\,d(S_i, Y)}}{\|\Phi_i\|\,|S_i|} F_i(t)$ in the $\ell^\infty$ product space $\iota \to \mathfrak{A}$ yields $\|G'(t)\| \le 2K\|G(t)\|$ with $\|G(0)\| \le 2\|B\|$. Mathlib's Grönwall inequality (`norm_le_gronwallBound_of_norm_deriv_right_le`) immediately implies $\|[\Phi_j, \tau_t(B)]\| \le 2\|B\|\,\|\Phi_j\|\,|S_j|\,e^{2Kt - \mu\,d(S_j, Y)}$.
3. **1D Surface Geometric Sum and Bernoulli Absorption (`OneD.lean`)**: When $X = [a, b] \subset \mathbb{Z}$ is a contiguous interval (including single-site observables $a = b$ as in Eq. (B4), or blocks/half-chains), $d(x, Y) \ge d([a, b], Y) + \min(x - a, b - x)$ sums via two geometric series to $\sum_{x \in [a,b]} e^{-\mu\,d(x, Y)} \le \frac{2}{1 - e^{-\mu}} e^{-\mu\,d([a,b], Y)}$. Applying $c(e^s - 1) \le e^{cs} - 1$ ($c \ge 1$) absorbs the prefactor $\frac{4}{1 - e^{-\mu}}$ into $v_{\mathrm{LR}} = \frac{8K}{1 - e^{-\mu}}$ with zero loss in the spatial decay exponent $\mu$. *(Note: for disconnected interleaved supports $X$ of arbitrary size, a surface factor $|\partial X|$ or $|X|$ is unavoidable; `lieb_robinson` and `lieb_robinson_1D` make the interval/surface dependence explicit.)*

---

## 4. Module Map

* `Proofs/LiebRobinson/Imports.lean` — Shared Mathlib imports.
* `Proofs/LiebRobinson/Dynamics.lean` — Unitary $C^*$-dynamics $\tau_t$, norm preservation, and Jacobi interaction-picture identity.
* `Proofs/LiebRobinson/Bound.lean` — Metric triangle estimates, support-intersection counting, and vector Grönwall closure.
* `Proofs/LiebRobinson/Main.lean` — `lieb_robinson_pos` and two-sided time extension `lieb_robinson`.
* `Proofs/LiebRobinson/OneD.lean` — `lieb_robinson_card`, 1D interval surface sum, and `lieb_robinson_1D`.
* `Proofs/LiebRobinson/Check.lean` — `#print axioms` verification.
