/-
# Lemma `lemma:KP`: the choice of parameters

The last paragraph of the proof of Lemma KP chooses, in order,
* `L` large, so that the long-range part `D_L(L)` (here `J_W(L)`) is small;
* `M ≥ L` large, so that the defect coefficient `δ_M = d_{L,M}(β₀)` is small (Lemma oneSpacer);
* `r_β` small, so that `η_{L,M}(r_β) = sup_{|z-β₀|≤r_β} |d_{L,M}(z) - d_{L,M}(β₀)|` is small;
* `λ_*` small, for the perturbation.

The per-block sum of Eq. (381) is then at most
`e^{12C} (2K⁶(δ + η) + K¹⁴(e^{(β₀+1)d² J_W(L)} - 1) + K¹⁴(e^{(β₀+1)d² λ_* M C_Ψ} - 1)) ≤ C`.

Two remarks on the notes.
* The notes bound the residual-edge sum by `6K¹⁴(e^{|z|d²J_e}-1)` for a single edge.  The
  correct form sums over the edges at a block, `∑_e (e^{x_e}-1) ≤ e^{∑ x_e}-1`
  (`sum_exp_sub_one_le`), with `∑_{e∋b} J_e ≤ J_W(L)`.
* The factor in front of `D_L(L)` is `|z| ≤ β₀ + r_β`, not `r_β`.  This is harmless, since
  `D_L(L) → 0`.

`K` (`K₀` in the notes) must not depend on `L, M`.  The notes' bounds `|q|^{-1} ≤ 2e^{2β₀F₁}`
and `𝒵(Re z)/|𝒵(z)| ≤ 2` give such a `K`, once `r_β ≤ r₀(L,M)` for a threshold `r₀`
obtained from finite-volume continuity.  The theorem therefore also enforces `r_β ≤ r₀(L, M)`.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Filter Topology Finset

namespace Analytic.Params

/-- `∑ (e^{x_e} - 1) ≤ e^{∑ x_e} - 1` for `x_e ≥ 0`. -/
lemma sum_exp_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ s, (Real.exp (x i) - 1) ≤ Real.exp (∑ i ∈ s, x i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Real.exp_add]
    have h1 : 1 ≤ Real.exp (x a) := Real.one_le_exp (hx a)
    have h2 : 1 ≤ Real.exp (∑ i ∈ s, x i) := Real.one_le_exp (sum_nonneg fun i _ => hx i)
    nlinarith

theorem choose (β₀ C K d2 CΨ : ℝ) (hC : 0 < C) (JW : ℕ → ℝ) (hJW : Tendsto JW atTop (𝓝 0))
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ L, Tendsto (δ L) atTop (𝓝 0))
    (η : ℕ → ℕ → ℝ → ℝ) (hη : ∀ L M, Tendsto (η L M) (𝓝[>] 0) (𝓝 0))
    (r₀ : ℕ → ℕ → ℝ) (hr₀ : ∀ L M, 0 < r₀ L M) :
    ∃ L M : ℕ, ∃ r lamS : ℝ, L ≤ M ∧ 0 < r ∧ r ≤ 1 ∧ r ≤ r₀ L M ∧ 0 < lamS ∧
      Real.exp (12 * C) * (2 * K ^ 6 * (δ L M + η L M r) +
        K ^ 14 * (Real.exp ((β₀ + 1) * d2 * JW L) - 1) +
        K ^ 14 * (Real.exp ((β₀ + 1) * d2 * lamS * M * CΨ) - 1)) ≤ C := by
  set T := C / 4 / Real.exp (12 * C) with hT
  have hTpos : 0 < T := by positivity
  -- `L`
  have hL : Tendsto (fun L => K ^ 14 * (Real.exp ((β₀ + 1) * d2 * JW L) - 1)) atTop
      (𝓝 (K ^ 14 * (Real.exp ((β₀ + 1) * d2 * 0) - 1))) :=
    (((hJW.const_mul ((β₀ + 1) * d2)).rexp).sub_const 1).const_mul _
  simp only [mul_zero, Real.exp_zero, sub_self] at hL
  obtain ⟨L, hL'⟩ := (hL.eventually (gt_mem_nhds hTpos)).exists
  -- `M`
  have hM : Tendsto (fun M => 2 * K ^ 6 * δ L M) atTop (𝓝 (2 * K ^ 6 * 0)) := (hδ L).const_mul _
  rw [mul_zero] at hM
  obtain ⟨M, hM'⟩ := ((hM.eventually (gt_mem_nhds (half_pos hTpos))).and
    (eventually_ge_atTop L)).exists
  -- `r`
  have hr : Tendsto (fun r => 2 * K ^ 6 * η L M r) (𝓝[>] 0) (𝓝 (2 * K ^ 6 * 0)) :=
    (hη L M).const_mul _
  rw [mul_zero] at hr
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min 1 (r₀ L M) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (hr₀ L M)))
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := (((hr.eventually (gt_mem_nhds (half_pos hTpos))).and hsmall).and
    self_mem_nhdsWithin).exists
  -- `λ_*`
  have hl : Tendsto (fun s : ℝ => K ^ 14 * (Real.exp ((β₀ + 1) * d2 * s * M * CΨ) - 1)) (𝓝[>] 0)
      (𝓝 (K ^ 14 * (Real.exp ((β₀ + 1) * d2 * 0 * M * CΨ) - 1))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    have hc : Continuous fun s : ℝ => K ^ 14 * (Real.exp ((β₀ + 1) * d2 * s * M * CΨ) - 1) :=
      continuous_const.mul ((Real.continuous_exp.comp (by continuity)).sub continuous_const)
    exact hc.tendsto 0
  simp only [mul_zero, zero_mul, Real.exp_zero, sub_self] at hl
  obtain ⟨s, hs1, hs2⟩ := ((hl.eventually (gt_mem_nhds hTpos)).and self_mem_nhdsWithin).exists
  refine ⟨L, M, r, s, hM'.2, hr3, (lt_min_iff.1 hr2).1.le, (lt_min_iff.1 hr2).2.le, hs2, ?_⟩
  have hsum : 2 * K ^ 6 * (δ L M + η L M r) +
      K ^ 14 * (Real.exp ((β₀ + 1) * d2 * JW L) - 1) +
      K ^ 14 * (Real.exp ((β₀ + 1) * d2 * s * M * CΨ) - 1) ≤ 3 * T := by
    have := hM'.1; linarith
  have he : 0 < Real.exp (12 * C) := Real.exp_pos _
  calc Real.exp (12 * C) * _ ≤ Real.exp (12 * C) * (3 * T) := mul_le_mul_of_nonneg_left hsum he.le
    _ = 3 * C / 4 := by rw [hT]; field_simp
    _ ≤ C := by linarith

end Analytic.Params
