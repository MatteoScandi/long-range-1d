import LRNotes.Depol
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The filter function and the time-integrated quantity `Ḡ`

Only the pointwise bound `f(t) ≤ (4/βπ) e^{-π|t|/β}/(1 - e^{-π|t|/β})` is used; we prove it for
`f_β(t) = (2/βπ) log((e^{π|t|/β}+1)/(e^{π|t|/β}-1))`. Integrals are Lebesgue integrals in
`[0,∞]`, so no measurability or integrability of `G` is needed.
-/

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

namespace LRNotes

/-- The filter function of quantum belief propagation. -/
def fβ (β t : ℝ) : ℝ :=
  2 / (β * π) * Real.log ((exp (π * |t| / β) + 1) / (exp (π * |t| / β) - 1))

/-- The pointwise bound on the filter used in the notes. -/
def FilterBound (β : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, t ≠ 0 → f t ≤ 4 / (β * π) * (exp (-(π / β * |t|)) / (1 - exp (-(π / β * |t|))))

lemma exp_ratio (x : ℝ) (hx : 0 < x) : exp (-x) / (1 - exp (-x)) = 1 / (exp x - 1) := by
  have h1 : 1 < exp x := one_lt_exp_iff.mpr hx
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have h3 : 1 - exp (-x) ≠ 0 := by
    have : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp
  nlinarith [h2]

/-- `f_β` satisfies the filter bound. -/
theorem fβ_bound {β : ℝ} (hβ : 0 < β) : FilterBound β (fβ β) := by
  intro t ht
  have hx : 0 < π / β * |t| := by have := abs_pos.mpr ht; positivity
  set x := π / β * |t| with hxdef
  have hx' : π * |t| / β = x := by rw [hxdef]; ring
  rw [exp_ratio x hx]
  unfold fβ
  rw [hx']
  have h1 : 1 < exp x := one_lt_exp_iff.mpr hx
  have hpos : 0 < (exp x + 1) / (exp x - 1) := by apply div_pos <;> linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have heq : (exp x + 1) / (exp x - 1) - 1 = 2 * (1 / (exp x - 1)) := by
    field_simp; ring
  rw [heq] at hlog
  have hc : 0 ≤ 2 / (β * π) := by have := Real.pi_pos; positivity
  calc 2 / (β * π) * Real.log ((exp x + 1) / (exp x - 1))
      ≤ 2 / (β * π) * (2 * (1 / (exp x - 1))) := mul_le_mul_of_nonneg_left hlog hc
    _ = 4 / (β * π) * (1 / (exp x - 1)) := by ring

/-! ### Exponential moments of the filter -/

/-- `∫ f(t) |t| e^{c|t|} dt`, as a Lebesgue integral. -/
def moment (f : ℝ → ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (f t) * ENNReal.ofReal (|t| * exp (c * |t|))

lemma integrable_exp_neg_abs {d : ℝ} (hd : 0 < d) :
    Integrable (fun t : ℝ => exp (-d * |t|)) := by
  have hf : IntegrableOn (fun t : ℝ => exp (-d * |t|)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hd).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.mp ht)]
  have int_Iic : IntegrableOn (fun t : ℝ => exp (-d * |t|)) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hf
  have := int_Iic.union hf
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma pt_bound (a c x : ℝ) (ha : 0 < a) (hc : c < a) (hx : 0 < x) :
    x * exp (c * x) * (1 / (exp (a * x) - 1)) ≤
      (2 / (a - c) + 1 / a) * exp (-((a - c) / 2) * x) := by
  set b := a - c with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hax : 0 < a * x := by positivity
  have hE : 1 < exp (a * x) := one_lt_exp_iff.mpr hax
  -- step 1: x e^{cx}/(e^{ax}-1) ≤ (x + 1/a) e^{-bx}
  have hsplit : exp (a * x) = exp (c * x) * exp (b * x) := by rw [← exp_add]; congr 1; rw [hb]; ring
  have hEb : exp (-(b * x)) * exp (b * x) = 1 := by rw [← exp_add]; simp
  have hstep : x * exp (c * x) * (1 / (exp (a * x) - 1)) ≤ (x + 1 / a) * exp (-(b * x)) := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    have hlin : a * x + 1 ≤ exp (a * x) := by linarith [add_one_le_exp (a * x)]
    -- (x + 1/a) e^{-bx} (e^{ax} - 1) = (x + 1/a)(e^{cx} - e^{-bx})
    have : (x + 1 / a) * exp (-(b * x)) * (exp (a * x) - 1) =
        (x + 1 / a) * exp (c * x) - (x + 1 / a) * exp (-(b * x)) := by
      rw [hsplit]
      have : exp (-(b * x)) * (exp (c * x) * exp (b * x)) = exp (c * x) := by
        rw [mul_comm (exp (c * x)), ← mul_assoc, hEb, one_mul]
      calc (x + 1 / a) * exp (-(b * x)) * (exp (c * x) * exp (b * x) - 1)
          = (x + 1 / a) * (exp (-(b * x)) * (exp (c * x) * exp (b * x))) -
              (x + 1 / a) * exp (-(b * x)) := by ring
        _ = _ := by rw [this]
    rw [this]
    -- need (x + 1/a) e^{-bx} ≤ e^{cx}/a, i.e. (ax+1) e^{-bx} ≤ e^{cx}
    have key : (a * x + 1) * exp (-(b * x)) ≤ exp (c * x) := by
      have : exp (c * x) = exp (a * x) * exp (-(b * x)) := by
        rw [← exp_add]; congr 1; rw [hb]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlin (exp_pos _).le
    have : (x + 1 / a) * exp (-(b * x)) ≤ exp (c * x) / a := by
      rw [le_div_iff₀ ha]
      calc (x + 1 / a) * exp (-(b * x)) * a = (a * x + 1) * exp (-(b * x)) := by
            field_simp
        _ ≤ _ := key
    have hxe : x * exp (c * x) ≤ (x + 1 / a) * exp (c * x) - exp (c * x) / a := by
      have : (x + 1 / a) * exp (c * x) - exp (c * x) / a = x * exp (c * x) := by ring
      linarith
    linarith
  -- step 2: (x + 1/a) e^{-bx} ≤ (2/b + 1/a) e^{-bx/2}
  have hhalf : exp (-(b * x)) = exp (-(b / 2) * x) * exp (-(b / 2) * x) := by
    rw [← exp_add]; congr 1; ring
  have hxle : x * exp (-(b / 2) * x) ≤ 2 / b := by
    have h1 : b / 2 * x ≤ exp (b / 2 * x) := by linarith [add_one_le_exp (b / 2 * x)]
    have h2 : exp (-(b / 2) * x) * exp (b / 2 * x) = 1 := by rw [← exp_add]; simp
    have h3 : 0 < exp (-(b / 2) * x) := exp_pos _
    rw [le_div_iff₀ hb0]
    nlinarith
  have hE2 : exp (-(b / 2) * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hE2' : 0 < exp (-(b / 2) * x) := exp_pos _
  calc x * exp (c * x) * (1 / (exp (a * x) - 1)) ≤ (x + 1 / a) * exp (-(b * x)) := hstep
    _ = (x * exp (-(b / 2) * x) + 1 / a * exp (-(b / 2) * x)) * exp (-(b / 2) * x) := by
        rw [hhalf]; ring
    _ ≤ (2 / b + 1 / a) * exp (-(b / 2) * x) := by
        apply mul_le_mul_of_nonneg_right _ hE2'.le
        have := mul_le_mul_of_nonneg_left hE2 (one_div_nonneg.mpr ha.le)
        linarith

/-- **Exponential moments are finite** below the decay rate `π/β` of the filter. -/
theorem moment_lt_top {β : ℝ} (hβ : 0 < β) {f : ℝ → ℝ} (hf : FilterBound β f) {c : ℝ}
    (hc : c < π / β) : moment f c < ⊤ := by
  set a := π / β with ha
  have ha0 : 0 < a := by rw [ha]; exact div_pos Real.pi_pos hβ
  set K := 4 / (β * π) * (2 / (a - c) + 1 / a)
  have hK : 0 ≤ K := by
    have : 0 < a - c := by linarith
    have := Real.pi_pos
    positivity
  have hint : Integrable (fun t : ℝ => K * exp (-((a - c) / 2) * |t|)) :=
    (integrable_exp_neg_abs (by linarith : 0 < (a - c) / 2)).const_mul K
  refine lt_of_le_of_lt ?_ hint.lintegral_lt_top
  unfold moment
  apply lintegral_mono
  intro t
  dsimp only
  by_cases ht : t = 0
  · subst ht; simp
  · have hx : 0 < |t| := abs_pos.mpr ht
    have hg : 0 ≤ |t| * exp (c * |t|) := by positivity
    rw [← ENNReal.ofReal_mul' hg]
    apply ENNReal.ofReal_le_ofReal
    have hft := hf t ht
    rw [exp_ratio _ (by positivity)] at hft
    have h4 : 0 ≤ 4 / (β * π) := by have := Real.pi_pos; positivity
    calc f t * (|t| * exp (c * |t|)) ≤ 4 / (β * π) * (1 / (exp (π / β * |t|) - 1)) *
          (|t| * exp (c * |t|)) := mul_le_mul_of_nonneg_right hft hg
      _ = 4 / (β * π) * (|t| * exp (c * |t|) * (1 / (exp (a * |t|) - 1))) := by rw [ha]; ring
      _ ≤ 4 / (β * π) * ((2 / (a - c) + 1 / a) * exp (-((a - c) / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left (pt_bound a c |t| ha0 (by linarith) hx) h4
      _ = K * exp (-((a - c) / 2) * |t|) := by ring

/-! ### `Ḡ` -/

/-- `Ḡ(r) = ∫ dt f(t) ∫_0^{|t|} du G(r,u)`. -/
def Gbar (f : ℝ → ℝ) (G : ℕ → ℝ → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (f t) * ∫⁻ u in Ioc 0 |t|, G r u

/-- If `G(r,u) ≤ b e^{c|t|}` for `0 < u ≤ |t|`, then `Ḡ(r) ≤ b · moment f c`. -/
theorem Gbar_le (f : ℝ → ℝ) (G : ℕ → ℝ → ℝ≥0∞) (r : ℕ) (b c : ℝ) (hb : 0 ≤ b)
    (hG : ∀ t u, u ∈ Ioc 0 |t| → G r u ≤ ENNReal.ofReal (b * exp (c * |t|))) :
    Gbar f G r ≤ ENNReal.ofReal b * moment f c := by
  unfold Gbar moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  have hin : ∫⁻ u in Ioc 0 |t|, G r u ≤ ENNReal.ofReal (b * (|t| * exp (c * |t|))) := by
    calc ∫⁻ u in Ioc 0 |t|, G r u ≤ ∫⁻ _u in Ioc 0 |t|, ENNReal.ofReal (b * exp (c * |t|)) :=
          setLIntegral_mono measurable_const (fun u hu => hG t u hu)
      _ = ENNReal.ofReal (b * exp (c * |t|)) * ENNReal.ofReal |t| := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (b * (|t| * exp (c * |t|))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
  calc ENNReal.ofReal (f t) * ∫⁻ u in Ioc 0 |t|, G r u
      ≤ ENNReal.ofReal (f t) * ENNReal.ofReal (b * (|t| * exp (c * |t|))) :=
        by gcongr
    _ = ENNReal.ofReal b * (ENNReal.ofReal (f t) * ENNReal.ofReal (|t| * exp (c * |t|))) := by
        rw [ENNReal.ofReal_mul hb]; ring

/-! ### Polynomials are dominated by exponentials -/

lemma one_add_rpow_le_exp (p c x : ℝ) (hp : 0 ≤ p) (hc : 0 < c) (hx : 0 ≤ x) :
    (1 + x) ^ p ≤ exp (p * Real.log (p / c) + c - p) * exp (c * x) := by
  rw [Real.rpow_def_of_pos (by linarith), ← exp_add]
  apply exp_le_exp.mpr
  rcases hp.eq_or_lt with h0 | hp0
  · subst h0; simp; nlinarith
  · have hpc : 0 < p / c := div_pos hp0 hc
    have h1 : Real.log (1 + x) - Real.log (p / c) ≤ (1 + x) / (p / c) - 1 := by
      rw [← Real.log_div (by linarith) hpc.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hpc)
    have h2 : (1 + x) / (p / c) = c * (1 + x) / p := by field_simp
    rw [h2] at h1
    have h3 : p * (c * (1 + x) / p) = c * (1 + x) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]

end LRNotes
