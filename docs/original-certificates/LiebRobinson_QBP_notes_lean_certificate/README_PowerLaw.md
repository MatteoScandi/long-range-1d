# Module Guide: `Proofs/PowerLaw/` — General Power-Law Lieb–Robinson Bound (Appendix B.2)

* **Proof Library**: `Proofs/PowerLaw/` (5 modules + check & root modules, building on `Proofs/LiebRobinson/`)
* **Primary Theorem**: `PowerLaw.lieb_robinson_powerLaw` (with explicit constant `PowerLaw.Cpl`)
* **Manuscript Scope**: Appendix B.2 (`LR.tex`, `subsec:PolyDecLR`, Eq. (B16) / `eq:polyLR`)
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/PowerLaw/Check.lean`).

```bash
lake build PowerLaw
```

---

## 1. Mathematical Setting and Certified Bound

This library establishes a self-contained $C^*$-algebraic proof of the one-dimensional power-law Lieb–Robinson bound Eq. (B16) (following the multiscale truncation-and-bootstrap architecture of Else–Machado–Nayak–Yao specialized to $D = 1$):

* **Observable Algebra**: Any unital $C^*$-algebra `𝔄` with a localization map `loc : Set ℤ → Set 𝔄` whose local sets commute on disjoint supports (`hloc`) and are closed under negation (`hneg`, used to handle negative times via $H \mapsto -H$).
* **Hamiltonian**: $H = \sum_{i \in \iota} \Phi_i$ on an arbitrary finite subset of $\mathbb{Z}$, where each $\Phi_i = \Phi_i^*$ is supported on a set $S_i$ of cardinality $|S_i| \le 2$ satisfying:
  1. *Uniform on-site energy bound*: $\sum_{i\,:\, z \in S_i} \|\Phi_i\| \le J_0$ for all $z \in \mathbb{Z}$;
  2. *Power-law tail bound* ($\alpha > 2$): $\sum_{i\,:\, z \in S_i,\, \mathrm{diam}(S_i) > R} \|\Phi_i\| \le J R^{1 - \alpha}$ for all $R \ge 1$.

### Certified Theorem (`PowerLaw.lieb_robinson_powerLaw`)
For every $\alpha > 2$, every $\sigma \in (2/\alpha, 1)$, all distinct sites $x \ne y \in \mathbb{Z}$, all single-site observables $A \in \mathrm{loc}\{x\}$, $B \in \mathrm{loc}\{y\}$, and all $t \in \mathbb{R}$:
$$\|[A, \tau_t^H(B)]\| \le C_{\mathrm{pl}}(\sigma, \alpha, J_0, J)\,\|A\|\|B\|\,\min\!\left\{2,\ e^{v|t| - |x - y|^{1-\sigma}} + \frac{(1 + |t|)^{\frac{2-\sigma}{1-\sigma}}}{|x - y|^{\sigma(\alpha - 1)}}\right\},$$
where $v = 4 e J_0$ and `Cpl σ α J₀ J` depends solely on $(\sigma, \alpha, J_0, J)$ (independent of $t$, $x$, $y$, and system volume).

---

## 2. Supporting Declarations and Proof Strategy

| Lean Declaration | Mathematical Role |
| :--- | :--- |
| `PowerLaw.duhamel` | Time-independent Duhamel commutator comparison between $\tau_t^{H_0 + H_1}(A)$ and $\tau_t^{H_0}(A)$ |
| `PowerLaw.short_range` | Applies `LiebRobinson.lieb_robinson_pos` at decay scale $\mu = 1/R'$ to range-$R'$ truncations $H_{\le R'}$, yielding $4\|O\|\|A\| e^{vt - \rho/R'}$ with uniform velocity $v = 4e J_0$ |
| `PowerLaw.bootstrap_bound` | Strong induction over the number of interaction terms of diameter $\le R$, splitting $H_{\le R} = H_{\le R'} + H_{(R', R]}$ at spatial scale $R' = \rho^\sigma$ |
| `PowerLaw.Cpl` | Explicit closed-form prefactor depending only on $(\sigma, \alpha, J_0, J)$ |
| `PowerLaw.lieb_robinson_powerLaw` | Main theorem Eq. (B16) for all $t \in \mathbb{R}$ |

### Bootstrap Closure Mechanism (`Analysis.lean`, `Induction.lean`)
Fix distance $\rho = |x - y| \ge 1$ and trial ansatz $G(\rho, t) = \min\{2,\, 4 e^{vt - \rho^{1-\sigma}} + T(t)\rho^{-\beta}\}$ with $\beta = \sigma(\alpha - 1)$. Splitting the range-$R$ Hamiltonian at cutoff $R' = \rho^\sigma$:
* Short-range dynamics under $H_{\le R'}$ contribute $4 e^{vt - \rho/R'} = 4 e^{vt - \rho^{1-\sigma}}$ by `short_range`.
* Long-range terms in $H_{(R', R]}$ are estimated via `duhamel` and the strong induction hypothesis at scale $R'$ (which contains strictly fewer interaction terms), producing a spatial convolution bounded by $J (R')^{1-\alpha} \sum_z G(|x - z|, t) = J \rho^{-\beta} \sum_z G(|x - z|, t)$.
* Splitting the lattice sum at the light-cone scale $L(t) \sim (vt)^{1/(1-\sigma)}$ yields $\sum_n G(n, t) \lesssim L(t) + T(t) L(t)^{1-\beta}/(\beta - 1)$. The self-consistency inequality $4 t J \sum_n G(n, t) \le T(t)$ closes precisely when $t L(t)^{1-\beta} = O(1)$, i.e., $\beta - 1 > 1 - \sigma \iff \sigma > 2/\alpha$, giving $T(t) \lesssim t L(t) \lesssim (1 + t)^{(2-\sigma)/(1-\sigma)}$.

---

## 3. Module Map

* `Proofs/PowerLaw/Duhamel.lean` — Unitarity of $e^{\pm itH}$ and Duhamel comparison for commutators.
* `Proofs/PowerLaw/Analysis.lean` — Light-cone scale $L(t)$, polynomial envelope $T(t)$, tail telescoping, and bootstrap closure under $\sigma > 2/\alpha$.
* `Proofs/PowerLaw/Main.lean` — Truncated Hamiltonians $H_{\le R}$, `short_range` interface to `LiebRobinson`, and site-to-distance counting.
* `Proofs/PowerLaw/Induction.lean` — Strong induction proof of `bootstrap_bound`.
* `Proofs/PowerLaw/Final.lean` — Time-reversal extension and `lieb_robinson_powerLaw`.
* `Proofs/PowerLaw/Check.lean` — `#print axioms` verification.
