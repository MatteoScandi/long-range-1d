# Manuscript-to-Lean Cross-Reference Map

This document provides a complete cross-reference between the manuscript *"Statistical Mechanics of One-Dimensional Long Range Quantum Systems: Complex Time Evolution and Transfer Operators"* (by Matteo Scandi and Álvaro M. Alhambra) and the Lean 4 formalization.

---

## 1. Overview Results (§I) and Main Theorems (§III–§V)

In Section I (`Intro.tex`), the four headline contributions are stated as **Result 1**–**Result 4**. In Sections III–V, the eight formal theorem statements are numbered **Theorem 1**–**Theorem 8**.

| Manuscript Theorem | Overview Result | LaTeX Label | Manuscript Section | Statement Module | Public Certificate (`Publication`) | Core Proof Declarations |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Theorem 1** | **Result 1** | `thm:timeEvDeco` (`thm:analyticComplexEvEXP`) | §III.A (`ComplexTime.tex`) | `Paper/Statements/Theorem1.lean` | `main_theorem1` (`theorem1`) | `Thm1.B_entire`, `Thm1.Bξℂ_analyticAt`, `Thm1.Bξℂ_zero`, `Thm1.timeEvDeco_tau`, `Thm1.thm1_B_local`, `Thm1.timeEvDeco_Delta`, `Thm1.timeEvDeco_Delta'`, `Thm1.timeEvDeco_Gamma`, `Thm1.timeEvDeco_Gamma'` |
| **Theorem 1 (Spin-Chain Model)** | **Result 1** | `thm:timeEvDeco` | §III.A (`ComplexTime.tex`) | `Paper/Statements/Theorem1.lean` | `main_theorem1_concrete_spin_chain` (`theorem1_concrete_spin_chain`) | `Thm3.spinChainQuasiLocal`, `Thm3.Nopℂ_mem_spinChainQuasiLocal` |
| **Theorem 1 ($\tau_z^\infty$) & Appendix A** | **Result 1** | `app:kBodiesExp` | §III.A & App. A (`kBodiesExp.tex`) | `Paper/Statements/Theorem1.lean` | `main_theorem1_thermodynamic_limit` (`theorem1_thermodynamic_limit`) | `KBody.kbody_thermodynamic_limit`, `KBody.kbody_tau`, `KBody.Tk_le_T`, `KBody.coeff_tendsto` |
| **Theorem 2** | — | `thm:nonAnalyticityT` | §III.B (`ComplexTime.tex`) | `Paper/Statements/Theorem2.lean` | `main_theorem2` (`theorem2`) | `Thm2.nonAnalyticityT_item1`, `Thm2.nonAnalyticityT_Delta`, `Thm2.nonAnalyticityT_Delta_site`, `Thm2.nonAnalyticityT_Gamma`, `Thm2.nonAnalyticityT_eq65`, `Thm2.nonAnalyticityT_item2`, `Thm2.nonAnalyticityT_item2_lower` |
| **Theorem 3** | **Result 2** | `thm:nonAnalyticityH` (`thm:nonanalyticComplexEvPOLY`) | §III.B (`ComplexTime.tex`) | `Paper/Statements/Theorem3.lean` | `main_theorem3` (`theorem3`) | `Thm3.nonAnalyticityH`, `Thm3.nonAnalyticityH_complex`, `Thm3.nonAnalyticityH_bound`, `Thm3.nonAnalyticityH_bound_complex`, `Thm3.nonAnalyticityH_unitNorm` |
| **Theorem 4** | — | `thm:thermodynamic-limit` | §IV.B (`quantumTransfer.tex`) | `Paper/Statements/Theorem4.lean` | `main_theorem4` (`theorem4`) | `QTO.thermodynamic_limit`, `QTO.thermodynamic_limit_Z`, `QTO.eventually_admissible` |
| **Theorem 5** | — | `thm:fixedPoint` | §IV.C (`ThermoLimitSupportingLemmas.tex`) | `Paper/Statements/Theorem5.lean` | `main_theorem5` (`theorem5`) | `QTO.QBPType.hvec_spec`, `QTO.QBPType.rhoH_L`, `QTO.QBPType.rhoH_one`, `QTO.QBPType.rhoH_hN`, `QTO.QBPType.Lit_one_bounds`, `QTO.eventually_admissible` |
| **Theorem 6** | — | `thm:loc3` | §IV.C (`ThermoLimitSupportingLemmas.tex`) | `Paper/Statements/Theorem6.lean` | `main_theorem6` (`theorem6`) | `QTO.QBPType.loc3`, `QTO.Tilt.Pseg_tendsto`, `QTO.eventually_admissible` |
| **Theorem 7** | **Result 4** | `thm:decayCorr` (`thm:clusteringCorrelations`) | §IV.D (`decayOfCorrelations.tex`) | `Paper/Statements/Theorem7.lean` | `main_theorem7` (`theorem7`) | `QTO.decayCorr`, `QTO.QBPType.rhoH_corr`, `QTO.Hastings.corr_fin`, `QTO.Hastings.Δfin_anti`, `QTO.Hastings.Δfin_tendsto`, `QTO.eventually_admissible` |
| **Theorem 7 (Quantitative Rates)** | **Result 4** | `thm:decayCorr` | §IV.D (`decayOfCorrelations.tex`) | `Paper/CorrelationRates.lean` | `theorem7_rate_exponential`, `theorem7_rate_algebraic`, `theorem7_rate_twoBody`, `theorem7_rate_*_unconditional` | `QTO.QBPType.decay_exp`, `QTO.QBPType.decay_algLog_sharp`, `QTO.QBPType.decay_twoBody`, `Publication.eventually_small_exp`, `Publication.eventually_small_alg` |
| **Theorem 8** | **Result 3** | `thm:analyticity` (`thm:analyticFreeEnergy`) | §V (`analytic.tex`) | `Paper/Statements/Theorem8.lean` | `main_theorem8` (`theorem8`), `theorem8_parameter_choice` | `Analytic.Main.analyticity`, `Analytic.Fekete.free_energy_real`, `Analytic.Params.choose` |

---

## 2. Numbered Lemmas (Lemmas 1–13) and Key Equations

### Section III (`ComplexTime.tex`) & Appendix A (`kBodiesExp.tex`)

| Manuscript Item | LaTeX Label / Equation | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Activation/stay domination & half-line recursion | Eqs. (23)–(31) (`eq:20`–`eq:29`) | `Thm1.split_le`, `Thm1.pivot_le`, `Thm1.a_succ_le`, `Thm1.V_le`, `Thm1.T_le_V` | `Proofs/Thm1/Comb.lean`, `Dominate.lean` |
| Majorant ODE recurrence $(j+1)b_{j+1} = \frac{q_\xi^2}{2}\sum_{m \le j} b_{j-m} p_\xi^m \sum_{\ell \le m} b_\ell b_{m-\ell}$ | Eqs. (32)–(34) (`eq:30`, `eq:BdiffEq`) | `Thm1.b_ode`, `Thm1.cc_pξ` | `Proofs/Thm1/Entire.lean`, `Paper.lean` |
| Nonlinear bootstrap & entireness of $\mathcal{B}_\xi$ on $\mathbb{C}$ | Eq. (35) (`eq:33`), §III.A | `Thm1.bootstrap`, `Thm1.b_summable`, `Thm1.B_entire`, `Thm1.Bξℂ_analyticAt` | `Proofs/Thm1/Entire.lean`, `Paper.lean` |
| Multi-site cluster generating-function bound $\mathcal{T}(\|z\|) \le \mathcal{B}_\xi(e^{\|z\| q_\xi}\|z\|)^{2s}$ | Eqs. (36)–(41) (`eq:37`, `eq:41`) | `Thm1.T_egf_le`, `Thm1.T_union_le`, `Thm1.Tegf_le_Bq` | `Proofs/Thm1/Egf.lean`, `Paper.lean` |
| Dyson truncation & spatial localization bounds | Eqs. (16)–(19) (`eq:tauEstimate`, `eq:DeltaBound`, `eq:GammaDecay`) | `Thm1.timeEvDeco_tau`, `Thm1.timeEvDeco_Delta`, `Thm1.timeEvDeco_Delta'`, `Thm1.timeEvDeco_Gamma`, `Thm1.timeEvDeco_Gamma'` | `Proofs/Thm1/Paper.lean` |
| $k$-body to two-body potential domination & thermodynamic limit | App. A, Eqs. (A1)–(A11) (`eq:A4`–`eq:A8`) | `KBody.Dpot`, `KBody.pot_step`, `KBody.Tk_le`, `KBody.Tk_le_T`, `KBody.kbody_tau`, `KBody.kbody_thermodynamic_limit` | `Proofs/KBody/Main.lean`, `Limit.lean` |
| Quasi-exponential sum bound $\sum_{r \ge 1} e^{-\xi r^\varepsilon} \le C_{\xi,\varepsilon}$ | Eq. (66) (`eq:60`) | `Thm2.tsum_le_Cxe`, `Thm2.tsum_tail_le` | `Proofs/Thm2/QuasiExp.lean` |
| Dyadic tree hook-length lower bound for $T_{2^k - 1}(\{0\})$ | Eqs. (74)–(76) (`eq:treeHook`, `eq:65`) | `Thm2.D_lower_gen`, `Thm2.nonAnalyticityT_eq65` | `Proofs/Thm2/Lower.lean`, `Main.lean` |
| Qubit computational-basis positivity & matrix-element lower bound | Eqs. (80)–(87) (`eq:69`–`eq:75b`) | `Thm3.Vop_apply`, `Thm3.Ham_emp`, `Thm3.Lp_le_entry`, `Thm3.exp_lower`, `Thm3.nonAnalyticityH_bound_complex` | `Proofs/Thm3/Main.lean` |

### Section IV (`quantumTransfer.tex`, `QBPtransferOperator.tex`, `ThermoLimitSupportingLemmas.tex`, `decayOfCorrelations.tex`) & Appendix C (`TiltedOperators.tex`)

| Manuscript Item | LaTeX Label / Equation | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Lemma 1** (QBP dressing norm, convergence & localization bounds) | `lemma:QBPprop`, Eqs. (118)–(120) | `QTO.Flow`, `QTO.Flow.dress`, `QTO.Flow.norm_sub_le`, `QTO.Dyn.norm_gen_le`, `QTO.Dyn.norm_gen_sub_E_le`, `QTO.fβ_prob`, `QTO.Dn_le` | `Proofs/QTO/TOE.lean`, `Fbeta.lean`, `QBPLayer.lean` |
| **Lemma 2** (QBP transfer operator bounds, infinite-volume limit & factorization) | `lemma:transferOp`, Eqs. (151)–(154) | `QTO.QBPType.ofFlows`, `QTO.Lmap_close_of_flows` | `Proofs/QTO/QBPLayer.lean` |
| **Lemma 3** (Ruelle operator cone bounds & invariance under $\mathcal{L}_N$) | `lemma:RuelleCone`, Eqs. (181)–(185) | `QTO.Cone`, `QTO.QBPType.cone_invariant` | `Proofs/QTO/Cone.lean`, `Invariance.lean` |
| **Theorem 5** (Constructive Perron–Frobenius fixed point for $\mathcal{L}_N$) | `thm:fixedPoint`, Eqs. (203)–(206) | `QTO.QBPType.gseq_cauchy`, `QTO.QBPType.hvec_spec`, `QTO.QBPType.rhoH_L`, `QTO.QBPType.Lit_one_bounds` | `Proofs/QTO/FixedPoint.lean`, `Loc3.lean` |
| **Lemma 4**, **Lemma 6** & **Lemma 13** (Abstract tilted UCP contraction & local seminorm shift) | `lemma:localization`, `lemma:decCorr`, `lemma:abstract` (App. C) | `QTO.Tilt.contraction`, `QTO.Tilt.tails`, `QTO.Tilt.telescope`, `QTO.Tilt.decouple`, `QTO.Tilt.osc_decay`, `QTO.Tilt.Pseg_tendsto` | `Proofs/QTO/Tilt.lean`, `Contraction.lean`, `Tails.lean`, `Telescope.lean`, `Recursion.lean`, `Limit.lean` |
| **Theorem 6** (Pointwise norm convergence $\widehat{\mathcal{L}}_N^n(Q) \to \rho_H(Q)h_N$) | `thm:loc3`, Eq. (216) | `QTO.QBPType.loc3` | `Proofs/QTO/Loc3.lean` |
| **Lemma 5** (Finite-volume sequential product comparison) | `lemma:finiteVolume`, Eqs. (223)–(226) | `QTO.Hastings.finiteVolume`, `QTO.Hastings.omega_close`, `QTO.Hastings.log_Z_tendsto` | `Proofs/QTO/FiniteVolume.lean`, `ThermoLimit.lean` |
| Uniform finite-volume clustering in $\omega_\beta^{[1,a]}$ | Eq. (293) (`eq:finiteClustering`) | `QTO.Hastings.corr_fin`, `QTO.Hastings.Δfin_anti`, `QTO.Hastings.Δfin_tendsto` | `Proofs/QTO/FiniteCorr.lean` |
| Exponential & dyadic-doubling algebraic forgetting-rate recurrences | Eqs. (276)–(292) | `QTO.rate_recursion`, `QTO.QBPType.forget_exp`, `QTO.QBPType.forget_alg`, `QTO.QBPType.decay_exp`, `QTO.QBPType.decay_twoBody`, `QTO.QBPType.decay_algLog_sharp` | `Proofs/QTO/DecayRates.lean`, `DecayRates2.lean`, `DecayRates3.lean` |
| Automatic admissibility & rate smallness for large $\ell$ and $N \ge 2\ell + 1$ | Eqs. (185), (212)–(213), (278) | `QTO.admissible`, `QTO.eventually_admissible`, `Publication.eventually_small_alg`, `Publication.eventually_small_exp` | `Proofs/QTO/Admissible.lean`, `Paper/CorrelationRates.lean` |

### Section V (`analytic.tex`)

| Manuscript Item | LaTeX Label / Equation | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Lemma 7** (Block-spacer polymer factorization interface) | `lemma:partFDecomp`, Eq. (297) (`eq:partFDecomp`) | `Analytic.Main.BlockRepresentation` | `Proofs/Analytic/Main.lean` |
| **Lemma 8** & **Lemma 9** ($\star$-time-ordered exponential additivity & subset expansion) | `lemma:starComp`, Eqs. (309), (320) (`eq:starComp`, `eq:320`) | `Analytic.StarComp.prod_add_expand`, `Analytic.StarComp.dyson_term_expand`, `Analytic.StarComp.expand_320` | `Proofs/Analytic/StarComp.lean` |
| **Lemma 10** (Kotecký–Preiss theorem, tree-sum induction & parameter selection) | `lemma:KP`, Eqs. (339), (395), (404) (`eq:379`, `eq:381`) | `Analytic.KP.Xi_ne_zero`, `Analytic.KP.exists_log`, `Analytic.Tree.Phi_le`, `Analytic.Polymer.KP_criterion`, `Analytic.Polymer.log_bound`, `Analytic.Params.choose` (`Publication.theorem8_parameter_choice`) | `Proofs/Analytic/KP.lean`, `TreeSum.lean`, `Polymer.lean`, `Params.lean` |
| **Lemma 11** (Complex Gibbs Hölder inequality without Schatten norms) | `lemma:holder`, Eq. (340) (`eq:C`) | `Analytic.Holder.holder_list`, `Analytic.Holder.holder_gibbs`, `Analytic.Holder.holder_strip` | `Proofs/Analytic/Holder.lean` |
| **Lemma 12** (Single-spacer defect decay $\lim_{M \to \infty} d_{L,M}(\beta_0) = 0$) | `lemma:oneSpacer`, Eqs. (351), (370)–(375) (`eq:defectCoeff`) | `Analytic.OneSpacer.three_lines_gauss`, `Analytic.OneSpacer.imag_line_bound`, `Analytic.OneSpacer.term_bound`, `Analytic.OneSpacer.master_bound`, `Analytic.OneSpacer.oneSpacer_limit` | `Proofs/Analytic/OneSpacer.lean` |
| Fekete perturbed subadditivity lemma on the real slice | Eqs. (304)–(305) (`eq:308`) | `Analytic.Fekete.fekete_perturbed`, `Analytic.Fekete.free_energy_real`, `Analytic.Fekete.limit_along_blocks` | `Proofs/Analytic/Fekete.lean` |
| Real-slice branch normalization & Vitali–Porter assembly (**Theorem 8**) | `thm:analyticity`, Eqs. (299)–(307) | `Analytic.Main.const_of_int_valued`, `Analytic.Main.analyticity` (`Publication.theorem8`) | `Proofs/Analytic/Main.lean` |

### Appendix B (`LR.tex`)

| Manuscript Item | LaTeX Label / Equation | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| 1D exponential Lieb–Robinson bound | `subsec:ExpDecLR`, Eq. (B4) (`eq:expLR`) | `LiebRobinson.lieb_robinson`, `LiebRobinson.lieb_robinson_card`, `LiebRobinson.lieb_robinson_1D` | `Proofs/LiebRobinson/Main.lean`, `OneD.lean` |
| General 1D power-law Lieb–Robinson bound ($\alpha > 2$) | `subsec:PolyDecLR`, Eq. (B16) (`eq:polyLR`) | `PowerLaw.lieb_robinson_powerLaw`, `PowerLaw.bootstrap_bound` | `Proofs/PowerLaw/Induction.lean`, `Final.lean` |
| Improved two-body power-law Lieb–Robinson bound ($\alpha > 2$) | `subsec:PolyDecLR2`, Eqs. (B37)–(B40) (`eq:fossLR2`) | `TwoBody.Model.lieb_robinson_B40`, `TwoBody.Model.CB40` | `Proofs/TwoBody/B40.lean` |
| Haar unitary averages & depolarizing telescoping | Eqs. (B5)–(B8) | `LRNotes.Depol`, `LRNotes.Depol.EB_sub_le`, `LRNotes.haarDepol` | `Proofs/LRNotes/Depol.lean`, `Haar.lean` |
| Appendix B summary table of $G(r,t)$, $\overline{G}(r)$, and $\gamma(a,n)$ across all three regimes | `app:LRbounds`, Eqs. (B1)–(B3) (`eq:appGdef`–`eq:appGammadef`) | `LRNotes.row1_G`, `LRNotes.row1_Gbar`, `LRNotes.row1_gamma`, `LRNotes.row2_G`, `LRNotes.row2_Gbar`, `LRNotes.row2_gamma`, `LRNotes.row3_G`, `LRNotes.row3_Gbar`, `LRNotes.row3_gamma` | `Proofs/LRNotes/RowExp.lean`, `RowPow.lean` |
