# Module Guide: `Proofs/LRNotes/` — Lieb–Robinson Bounds for QBP Localization (Appendix B Summary Table)

* **Proof Library**: `Proofs/LRNotes/` (9 modules + root module, ~1,200 lines of Lean 4, building on `Proofs/LiebRobinson/`, `Proofs/PowerLaw/`, and `Proofs/TwoBody/`)
* **Primary Theorems**: `LRNotes.row1_G`, `row1_Gbar`, `row1_gamma`, `row2_G`, `row2_Gbar`, `row2_gamma`, `row3_G`, `row3_Gbar`, `row3_gamma`, `LRNotes.haarDepol`
* **Manuscript Scope**: Appendix B (`LR.tex`, `app:LRbounds`, Eqs. (B1)–(B3) and the three-regime summary table)
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/LRNotes/Check.lean`).

```bash
lake build LRNotes
```

---

## 1. Formalized Quantities (Equations (B1)–(B3))

All definitions and bounds hold on any finite lattice $\Lambda \subset \mathbb{Z}$ with constants completely independent of $\Lambda$:

| Manuscript Symbol (`LR.tex`) | Lean Declaration | Mathematical Definition |
| :--- | :--- | :--- |
| $\mathcal{E}_y[C] = \int_{\mathcal{U}[\mathcal{A}_y]} U C U^\dagger\,\mathrm{d}U$ (Eq. (B5)) | `LRNotes.Depol.E`, `LRNotes.haarDepol` | Single-site contractive depolarizing map built from **any** probability measure (in particular Haar measure) on local unitaries in $\mathcal{A}_y$ |
| $\mathbb{E}_{B_r(\mathrm{supp}(Q))}$ (Eq. (B6)) | `LRNotes.Depol.EB Λ x r` | Iterated composition $\mathcal{E}_{y_k} \circ \cdots \circ \mathcal{E}_{y_1}$ over all sites $y \in \Lambda$ with $|y - x| > r$ |
| $G(r, t)$ (Eq. (B1)) | `LRNotes.Gsup D H Λ r t` | $\sup_{x,\, Q \in \mathcal{A}_x,\, \|Q\|=1} \|\mathbb{E}_{B_r(x)}[\tau_t^H(Q)] - \tau_t^H(Q)\| \in [0, \infty]$ |
| $f_\beta(t)$ (Eq. (115)) | `LRNotes.fβ β t` | $\frac{2}{\beta\pi}\log\!\big(\frac{e^{\pi\|t\|/\beta}+1}{e^{\pi\|t\|/\beta}-1}\big)$ |
| $\overline{G}(r)$ (Eq. (B2)) | `LRNotes.Gbar f G r` | $\int_{-\infty}^\infty f_\beta(t)\int_0^{\|t\|} G(r, u)\,\mathrm{d}u\,\mathrm{d}t$ (evaluated as an `[0, ∞]` Lebesgue integral, avoiding extraneous measurability hypotheses on `Gsup`) |
| $\gamma(a, n)$ (Eq. (B3)) | `LRNotes.gam R Ḡ X W a n` | $\sum_{x \in X}\sum_{w \in W} \mathcal{R}(|a - x|)\,\mathcal{R}(|n - w|)\,\overline{G}(|x - w|)$ for arbitrary finite sets $X, W \subset \mathbb{Z}$ (including $X = W = [1, a]$) |

---

## 2. Certified Bounds for the Appendix B Summary Table

Setting $\psi(r) := \frac{\log^{\alpha - 1}(e + r)}{(1 + r)^{\alpha - 1}}$ ($\alpha > 2$) and $p := \frac{\alpha^2}{\alpha - 2}$:

| Regime | $G(r, t)$ Certificate | $\overline{G}(r)$ Certificate | $\gamma(a, n)$ Certificate |
| :--- | :--- | :--- | :--- |
| **Row 1: Exponential** | `row1_G`: $\min\!\big\{2,\, \frac{4}{1 - e^{-\mu}}(e^{v\|t\|} - 1)e^{-\mu(r+1)}\big\}$ | `row1_Gbar`: $C_\theta e^{-\theta\mu r}$ for every $\theta \in (0, 1]$ with $\theta v < \pi/\beta$ (recovering $\mu_\beta = \frac{\pi\mu}{\pi + \beta v}$) | `row1_gamma`: $C e^{-\nu'\|a - n\|}$ for every $0 \le \nu' < \min(\xi, \theta\mu)$ |
| **Row 2: Algebraic** ($\alpha > 2$) | `row2_G`: $\min\!\big\{2,\, k(1 + \|t\|)^p \psi(r)\big\}$ | `row2_Gbar`: $C\,\psi(r)$ | `row2_gamma`: $C\,\psi(|a - n|)$ |
| **Row 3: Algebraic, two-body** ($\alpha > 2$) | `row3_G`: $\min\!\big\{2,\, k(1 + \|t\|)^p (1 + r)^{1-\alpha}\big\}$ | `row3_Gbar`: $C\,(1 + r)^{1-\alpha}$ | `row3_gamma`: $C\,(1 + |a - n|)^{1-\alpha}$ |

### General Infrastructure Lemmas
* **Bimodule telescoping (`Depol.telescope`, `EB_sub_le`, `Gsup_le`)**: Because each $\mathcal{E}_{y_j}$ ($j \ne n$) is a contractive $\mathcal{A}_{y_n}$-bimodule map, $[U, \mathcal{E}_{y_j}(C)] = \mathcal{E}_{y_j}([U, C])$ for $U \in \mathcal{A}_{y_n}$, yielding $\| [U, Q_n(t)] \| \le \| [U, \tau_t(Q)] \|$ and hence $\|\mathbb{E}_{B_r(x)}[\tau_t(Q)] - \tau_t(Q)\| \le \sum_{|y - x| > r} \sup_{U \in \mathcal{A}_y, \|U\| \le 1} \|[U, \tau_t(Q)]\|$.
* **Thermal-filter moments (`fβ_bound`, `moment_lt_top`, `Gbar_le`)**: Certifies $f_\beta(t) \le \frac{4}{\beta\pi}\frac{e^{-\pi|t|/\beta}}{1 - e^{-\pi|t|/\beta}}$ and finiteness of exponential/polynomial moments $\int_{-\infty}^\infty f_\beta(t)|t|e^{c|t|}\,\mathrm{d}t < \infty$ for all $c < \pi/\beta$. Using geometric interpolation $\min\{2, X\} \le 2^{1-\theta} X^\theta$ yields `row1_Gbar` directly with explicit constants.
* **Discrete lattice convolutions (`gam_exp`, `gam_pl`)**: Proves exponential and power-law convolution stability on $\mathbb{Z}$ (with zero exponent loss in the power-law case $s = \alpha - 1 > 1$).

*(Note on Row 2 in the two-body Hamiltonian setting of Eq. (1): Since $(1 + r)^{1-\alpha} \le \psi(r)$ (`Common.pl_le_psi`), Row 2 follows a fortiori from Row 3 with time exponent $p = \alpha^2/(\alpha - 2)$, while `Proofs/PowerLaw/` independently certifies the general power-law commutator bound Eq. (B16).)*

---

## 3. Module Map

| File | Contents |
| :--- | :--- |
| `Depol.lean` | Axioms for single-site depolarizing families, bimodule commutator preservation, and ball telescoping $\mathbb{E}_{B_r}$ |
| `Haar.lean` | Proof (`haarDepol`) that Bochner averages $\int U C U^\dagger\,\mathrm{d}\mu_y(U)$ over local unitaries form a depolarizing family |
| `GFun.lean` | Definition of $G(r, t)$ and reduction to pointwise Lieb–Robinson commutator bounds |
| `Filter.lean` | Thermal filter $f_\beta(t)$, pointwise upper bound, exponential/polynomial moments, and $\overline{G}(r)$ |
| `Conv.lean` | Convolution functional $\gamma(a, n)$ and exponential/algebraic decay lemmas |
| `Common.lean` | Interpolation inequalities, power-law tail sums, and log-power profile $\psi(r)$ |
| `RowExp.lean` | Row 1 certificates (`row1_G`, `row1_Gbar`, `row1_gamma`) wired to `LiebRobinson.lieb_robinson` |
| `RowPow.lean` | Rows 2 & 3 certificates (`row2_*`, `row3_*`) wired to `TwoBody.Model.lieb_robinson_B40` |
| `Check.lean` | `#print axioms` verification |
