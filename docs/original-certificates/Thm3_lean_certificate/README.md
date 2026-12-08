# Module Guide: `Proofs/Thm3/` — Finite-Time Divergence of Complex Time Evolution (§III.B, Theorem 3)

* **Proof Library**: `Proofs/Thm3/` (2 modules + root module, ~750 lines of Lean 4, building on `Proofs/Thm1/` and `Proofs/Thm2/`)
* **Public Entry Points**: `Publication.main_theorem3` (`Publication.theorem3`) and `Publication.main_theorem1_concrete_spin_chain` (`Publication.theorem1_concrete_spin_chain`) in [`MainResults.lean`](../../../MainResults.lean)
* **Manuscript Scope**: Section III.B (`ComplexTime.tex`, **Theorem 3** / **Result 2**, `thm:nonAnalyticityH`) and concrete spin-chain instantiation of `Thm1.QuasiLocal`
* **Toolchain**: `leanprover/lean4:v4.36.0-rc1`, Mathlib `104616cfc1a7ce83fa467178135d6105ef2a5e54`
* **Verification**: Zero `sorry`, zero custom axioms; `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` (`Proofs/Thm3/Check.lean` and `Paper/AxiomAudit.lean`).

```bash
lake build Thm3
```

---

## 1. Formalized Quantum Spin-Chain Model (`Proofs/Thm3/Main.lean`)

* **Hilbert Space and Computational Basis**: On any finite lattice subset $\Lambda \subset \mathbb{Z}$, a system of $|\Lambda|$ qubits $(\mathbb{C}^2)^{\otimes \Lambda}$ is represented in the computational basis `B Λ = ↥(Λ.powerset)`, indexed by subsets $S \subseteq \Lambda$ denoting the sites in state $|1\rangle$. Operators act on both `Matrix (B Λ) (B Λ) ℝ` and `Matrix (B Λ) (B Λ) ℂ`, equipped with Mathlib's $\ell^2$ operator norm (`Matrix.Norms.L2Operator`).
* **Local Operators and Two-Site Interaction (Eq. (79))**:
  * `Xop Λ x` / `Xopℂ Λ x`: Pauli bit-flip operator $X_x = |1\rangle\langle 0|_x + |0\rangle\langle 1|_x$ flipping membership of $x$ in $S$.
  * `Nop Λ x` / `Nopℂ Λ x`: Occupation projector $|1\rangle\langle 1|_x$.
  * `Vop Λ x y`: Two-site interaction $V_{x,y} = |1\rangle\langle 1|_x \otimes X_y + X_x \otimes |1\rangle\langle 1|_y$.
* **Dyadic Quasi-Exponential Hamiltonian (Eq. (78))**:
  $$H_{\Lambda;\,\xi,\varepsilon} = \sum_{\substack{x, y \in \Lambda \\ y - x = 2^j,\, j \ge 0}} e^{-\xi (2^j)^\varepsilon} V_{x,y} \qquad (\xi > 0,\ 0 < \varepsilon < 1).$$
* **Imaginary-Time Evolution**:
  `tauI Λ ξ ε s Q` (on real matrices) and `tauIℂ Λ ξ ε s Q` (on complex matrices) compute $\tau_{-is}^\Lambda(Q) = e^{s H_\Lambda} Q e^{-s H_\Lambda}$ via `NormedSpace.exp`.

---

## 2. Certified Statements and Manuscript Correspondence

On the sequence of symmetric dyadic intervals $\Lambda_k = [-2^k, 2^k]$ (`Thm3.Lam k`) with $n_k = 2^k - 1$, $Q = X_0$, and $c_\varepsilon = [2(1 - 2^{-(1-\varepsilon)})]^{-1}$ (`Thm2.cε ε`):

| Manuscript Step (`ComplexTime.tex`) | Lean Declaration | Formalized Statement |
| :--- | :--- | :--- |
| Computational-basis action of $V_{x,y}$ (Eqs. (80)–(81)) | `Thm3.Vop_apply`, `Vop_nonneg`, `Ham_pow_nonneg` | $\langle T | V_{a,b} | S \rangle = \mathbf{1}_{T = S \triangle \{b\},\, a \in T} + \mathbf{1}_{T = S \triangle \{a\},\, b \in S} \ge 0$ |
| Vacuum annihilation $H|\emptyset\rangle = 0$ | `Thm3.Ham_emp`, `exp_neg_emp` | $e^{-s H_{\Lambda_k}} |\emptyset\rangle = |\emptyset\rangle$ |
| Matrix-element reduction (Eqs. (82)–(83)) | `Thm3.tauI_entry` | $\langle \{0,\dots,n_k\} | e^{s H} X_0 e^{-s H} | \emptyset \rangle = \langle \{0,\dots,n_k\} | e^{s H} | \{0\} \rangle$ |
| Taylor positivity & tree lower bound (Eqs. (84)–(86)) | `Thm3.Lp_le_entry`, `exp_lower` | Retains the $n = n_k$ Taylor term and bounds $\langle \{0,\dots,n_k\} | H^{n_k} | \{0\} \rangle$ below by the dyadic tree count `Thm2.D_lower_gen` |
| Operator-norm matrix-element bound | `Thm3.entry_le_norm`, `entry_le_norm_complex` | $\|M\|_{\ell^2 \to \ell^2} \ge |\langle v | M | w \rangle|$ for computational basis vectors |
| Explicit finite-volume lower bound (Eq. (87)) | `Thm3.nonAnalyticityH_bound`, `nonAnalyticityH_bound_neg`, `nonAnalyticityH_bound_complex` | $\|\tau_{\mp is}^{\Lambda_k}(X_0)\| \ge (s/2)^{n_k} \exp\!\big(-\xi c_\varepsilon((n_k+1) - (n_k+1)^\varepsilon)\big) 2^k$ for $s \ge 0$ |
| **Theorem 3** (real & complex qubit algebras) | `Thm3.nonAnalyticityH`, `nonAnalyticityH_complex` | For $\|s\| \ge 2 e^{\xi c_\varepsilon}$, $\|\tau_{-is}^{\Lambda_k}(X_0)\| \to \infty$ as $k \to \infty$ |
| **Theorem 3** (unit-norm rescaled interaction) | `Thm3.nonAnalyticityH_unitNorm` | With $\widetilde{V}_{x,y} = V_{x,y}/\sqrt{2}$ ($\|\widetilde{V}_{x,y}\| = 1$), $\|\tau_{-is}^{\Lambda_k}(X_0)\| \to \infty$ for $\|s\| \ge 2\sqrt{2} e^{\xi c_\varepsilon}$ |
| Concrete `Thm1.QuasiLocal` realization | `Thm3.spinChainQuasiLocal`, `Nopℂ_mem_spinChainQuasiLocal` | Instantiates `Thm1.QuasiLocal` on `Matrix (B Λ) (B Λ) ℂ` |

---

## 3. Technical Notes

1. **Both halves of the imaginary axis ($\operatorname{Im} z \le -2e^{\xi c_\varepsilon}$ and $\operatorname{Im} z \ge 2e^{\xi c_\varepsilon}$)**: For $z = -it$ ($t > 0$), the proof evaluates $\langle \{0,\dots,n_k\} | e^{tH} X_0 e^{-tH} | \emptyset \rangle$; for $z = +it$ ($t > 0$), it evaluates $\langle \emptyset | e^{-tH} X_0 e^{tH} | \{0,\dots,n_k\} \rangle = \langle \{0\} | e^{tH} | \{0,\dots,n_k\} \rangle$ and uses real symmetry of $H_{\Lambda_k}$ (`Ham_symm`, `exp_entry_symm`) to recover the identical lower bound.
2. **Quantitative divergence rate at threshold**: At $|s| = 2 e^{\xi c_\varepsilon}$, $(s/2)^{n_k} = e^{\xi c_\varepsilon (2^k - 1)}$, so the certified finite-volume lower bound simplifies to $2^k \exp\!\big(\xi c_\varepsilon (2^{k\varepsilon} - 1)\big) \ge 2^k$ (for all $k \ge 0$), diverging super-exponentially in $k$ (and at least as $2^k$).

---

## 4. Module Map

* `Proofs/Thm3/Main.lean` — Qubit computational-basis operators, dyadic Hamiltonian, Taylor positivity, reduction to `Thm2.D_lower_gen`, complex $\ell^2$ norm lifting, unit-norm rescaling, and `spinChainQuasiLocal`.
* `Proofs/Thm3/Check.lean` — `#print axioms` verification.
