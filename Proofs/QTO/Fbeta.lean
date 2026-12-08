import QTO.TOE
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The QBP filter function is a probability density

`f_β(t) = (2/(βπ)) log((e^{π|t|/β}+1)/(e^{π|t|/β}−1))` satisfies `∫_ℝ f_β = 1`.

Proof: with `x = π|t|/β` the integrand is `F(x) = log(1+e^{-x}) − log(1−e^{-x}) =
2 Σ_{k≥0} e^{-(2k+1)x}/(2k+1)`, whose integral over `(0,∞)` is `2 Σ_k (2k+1)^{-2} = π²/4`
(Euler: `Σ_{n≥1} n^{-2} = π²/6`, so the odd part is `π²/8`). Termwise integration is justified by
Tonelli, which also gives integrability.
-/

open Set Filter Topology Real MeasureTheory

noncomputable section

namespace QTO

/-- `Σ_{k≥0} (2k+1)^{-2} = π²/8`. -/
lemma hasSum_odd_inv_sq : HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hf
  have hz : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp only at h; omega
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    Summable.comp_injective (f := f) hz.summable hinj
  have heven : HasSum (fun k : ℕ => f (2 * k)) (π ^ 2 / 24) := by
    have h := hz.mul_left (1 / 4)
    have e : (fun k : ℕ => f (2 * k)) = fun k : ℕ => 1 / 4 * f k := by
      funext k
      simp only [hf]
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        push_cast; field_simp; ring
    rw [e, show π ^ 2 / 24 = 1 / 4 * (π ^ 2 / 6) by ring]; exact h
  have hall := HasSum.even_add_odd (f := f) heven hodd.hasSum
  have e := hz.unique hall
  have h8 : ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 8 := by linarith
  have := hodd.hasSum
  rw [h8] at this
  exact this.congr_fun fun k => by simp only [hf]; push_cast; ring

/-- The terms `F_k(x) = 2 e^{-(2k+1)x}/(2k+1)`. -/
def Fk (k : ℕ) (x : ℝ) : ℝ := 2 * exp (-(2 * k + 1) * x) / (2 * k + 1)

/-- `F(x) = log(1+e^{-x}) − log(1−e^{-x})`. -/
def Flog (x : ℝ) : ℝ := log (1 + exp (-x)) - log (1 - exp (-x))

lemma Fk_nonneg (k : ℕ) (x : ℝ) : 0 ≤ Fk k x := by unfold Fk; positivity

lemma hasSum_Fk {x : ℝ} (hx : 0 < x) : HasSum (fun k => Fk k x) (Flog x) := by
  have hu : |exp (-x)| < 1 := by
    rw [abs_of_pos (exp_pos _)]; exact (by have := Real.exp_lt_exp.mpr (show -x < 0 by linarith); rwa [Real.exp_zero] at this)
  have := Real.hasSum_log_sub_log_of_abs_lt_one hu
  unfold Flog
  refine this.congr_fun fun k => ?_
  unfold Fk
  rw [← Real.exp_nat_mul, show ((2 * k + 1 : ℕ) : ℝ) * -x = -(2 * k + 1) * x by push_cast; ring]
  ring

lemma integrableOn_Fk (k : ℕ) : IntegrableOn (Fk k) (Ioi 0) := by
  unfold Fk
  have hk : -(2 * (k : ℝ) + 1) < 0 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have := (integrableOn_exp_mul_Ioi hk 0).const_mul 2
  exact this.div_const _

lemma integral_Fk (k : ℕ) : ∫ x in Ioi 0, Fk k x = 2 / (2 * k + 1 : ℝ) ^ 2 := by
  unfold Fk
  have hk : -(2 * (k : ℝ) + 1) < 0 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  rw [integral_div, integral_const_mul, integral_exp_mul_Ioi hk, mul_zero, exp_zero]
  have : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
  field_simp

lemma measurable_Flog : Measurable Flog := by
  unfold Flog; fun_prop

/-- `F` is integrable on `(0,∞)` with integral `π²/4`. -/
theorem integral_Flog : IntegrableOn Flog (Ioi 0) ∧ ∫ x in Ioi 0, Flog x = π ^ 2 / 4 := by
  have hsum : Summable fun k : ℕ => ∫ x in Ioi 0, ‖Fk k x‖ := by
    have : (fun k : ℕ => ∫ x in Ioi 0, ‖Fk k x‖) = fun k : ℕ => 2 * (1 / (2 * (k : ℝ) + 1) ^ 2) := by
      ext k
      rw [show (fun x => ‖Fk k x‖) = Fk k from funext fun x => Real.norm_of_nonneg (Fk_nonneg k x),
        integral_Fk]; ring
    rw [this]; exact (hasSum_odd_inv_sq.mul_left 2).summable
  have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∑' k, Fk k x = Flog x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (hasSum_Fk hx).tsum_eq
  -- integrability via Tonelli
  have hint : IntegrableOn Flog (Ioi 0) := by
    refine ⟨measurable_Flog.aestronglyMeasurable, ?_⟩
    have h1 : ∫⁻ x in Ioi 0, ‖Flog x‖ₑ = ∑' k, ∫⁻ x in Ioi 0, ENNReal.ofReal (Fk k x) := by
      rw [← lintegral_tsum (fun k => by unfold Fk; fun_prop)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      show ‖Flog x‖ₑ = ∑' i, ENNReal.ofReal (Fk i x)
      rw [← (hasSum_Fk hx).tsum_eq, ← ofReal_norm, Real.norm_of_nonneg
        (tsum_nonneg fun k => Fk_nonneg k x), ENNReal.ofReal_tsum_of_nonneg (fun k => Fk_nonneg k x)
        (hasSum_Fk hx).summable]
    have h2 : ∀ k : ℕ, ∫⁻ x in Ioi 0, ENNReal.ofReal (Fk k x) =
        ENNReal.ofReal (2 * (1 / (2 * (k : ℝ) + 1) ^ 2)) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Fk k)
        (Eventually.of_forall (Fk_nonneg k)), integral_Fk]; congr 1; ring
    rw [HasFiniteIntegral, h1, funext h2, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (hasSum_odd_inv_sq.mul_left 2).summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm integrableOn_Fk hsum]
  simp_rw [integral_Fk]
  rw [show (fun k : ℕ => 2 / (2 * (k : ℝ) + 1) ^ 2) = fun k : ℕ => 2 * (1 / (2 * (k : ℝ) + 1) ^ 2)
    from funext fun k => by ring, (hasSum_odd_inv_sq.mul_left 2).tsum_eq]
  ring

/-- The QBP filter function. -/
def fβ (β t : ℝ) : ℝ := 2 / (β * π) * log ((exp (π * |t| / β) + 1) / (exp (π * |t| / β) - 1))

lemma fβ_eq {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ≠ 0) :
    fβ β t = 2 / (β * π) * Flog (π / β * |t|) := by
  unfold fβ Flog
  have hx : 0 < π / β * |t| := by positivity
  set x := π / β * |t|
  have hx' : π * |t| / β = x := by simp only [x]; ring
  rw [hx']
  have h1 : 0 < exp x - 1 := by linarith [add_one_lt_exp hx.ne']
  have h2 : 0 < 1 - exp (-x) := by linarith [(by have := Real.exp_lt_exp.mpr (show -x < 0 by linarith); rwa [Real.exp_zero] at this)]
  rw [← log_div (by positivity) h2.ne']
  congr 2
  rw [div_eq_div_iff h1.ne' h2.ne', exp_neg]
  field_simp

/-- **`f_β` is a probability density**: integrable, nonnegative, `∫ f_β = 1`. -/
theorem fβ_prob {β : ℝ} (hβ : 0 < β) :
    Integrable (fβ β) ∧ (∀ t, 0 ≤ fβ β t) ∧ ∫ t, fβ β t = 1 := by
  obtain ⟨hI, hval⟩ := integral_Flog
  have hb : 0 < π / β := by positivity
  set g : ℝ → ℝ := fun x => 2 / (β * π) * Flog (π / β * x)
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    have : (volume : Measure ℝ) {0} = 0 := measure_singleton 0
    exact measure_eq_zero_iff_ae_notMem.mp this
  have hae : fβ β =ᵐ[volume] fun t => g |t| := by
    filter_upwards [hne] with t ht
    exact fβ_eq hβ ht
  have hgI : IntegrableOn g (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff Flog 0 hb).mpr (by rwa [mul_zero])
    exact this.const_mul _
  have hFnn : ∀ x, 0 < x → 0 ≤ Flog x := fun x hx =>
    (hasSum_Fk hx).tsum_eq ▸ tsum_nonneg fun k => Fk_nonneg k x
  refine ⟨?_, ?_, ?_⟩
  · -- `g(|t|) = H(t) + H(−t)` a.e., with `H = 𝟙_{(0,∞)} g`
    set H := (Ioi (0 : ℝ)).indicator g
    have hH : Integrable H := (integrable_indicator_iff measurableSet_Ioi).mpr hgI
    refine (hH.add hH.comp_neg).congr ?_
    filter_upwards [hne, hae] with t ht ht'
    rw [ht']
    simp only [H, Pi.add_apply, Set.indicator_apply, mem_Ioi]
    rcases lt_or_gt_of_ne ht with h | h
    · rw [abs_of_neg h]; split_ifs <;> linarith
    · rw [abs_of_pos h]; split_ifs <;> linarith
  · intro t
    by_cases ht : t = 0
    · subst ht; simp [fβ]
    · rw [fβ_eq hβ ht]
      exact mul_nonneg (by positivity) (hFnn _ (by positivity))
  · rw [integral_congr_ae hae, integral_comp_abs]
    simp only [g]
    rw [integral_const_mul, integral_comp_mul_left_Ioi Flog 0 hb, mul_zero, hval, smul_eq_mul]
    field_simp
    ring

end QTO
