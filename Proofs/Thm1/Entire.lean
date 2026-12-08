import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Theorem 1, part III: the function `B_ξ` is entire

`B(z) = ∑ b_n z^n` where the coefficients are defined by
`(j+1) b_{j+1} = c ∑_{m ≤ j} b_{j-m} p^m ∑_{ℓ ≤ m} b_ℓ b_{m-ℓ}`, `b_0 = 1`,
i.e. `B' (z) = c B(z) B(pz)^2`, `B(0) = 1` (eq. (35), with `c = q²/2`).
We show `∑ b_n x^n < ∞` for every `x ≥ 0` whenever `p < 1`.
-/

open scoped NNReal BigOperators
open Finset Filter

namespace Thm1

noncomputable section

/-- Taylor coefficients of `B`. -/
def b (c p : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | j + 1 => c * ((j : ℝ≥0) + 1)⁻¹ * ∑ m : Fin (j + 1), b c p (j - m) * p ^ (m : ℕ) *
      ∑ l : Fin ((m : ℕ) + 1), b c p l * b c p ((m : ℕ) - l)
decreasing_by all_goals omega

variable {c p : ℝ≥0}

@[simp] lemma b_zero : b c p 0 = 1 := by rw [b]

/-- The coefficient form of the ODE `B' = c B(z) B(pz)^2`. -/
lemma b_ode (j : ℕ) :
    ((j : ℝ≥0) + 1) * b c p (j + 1) =
      c * ∑ m ∈ range (j + 1), b c p (j - m) * p ^ m *
        ∑ l ∈ range (m + 1), b c p l * b c p (m - l) := by
  rw [b]
  have hj : ((j : ℝ≥0) + 1) ≠ 0 := by positivity
  rw [← Fin.sum_univ_eq_sum_range (fun m => b c p (j - m) * p ^ m *
      ∑ l ∈ range (m + 1), b c p l * b c p (m - l))]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun l => b c p l * b c p (_ - l))]
  field_simp

/-! ### A comparison lemma for linear recursions -/

/-- `ρ_n(K) = K (K+1) ⋯ (K+n-1) / n!`, the coefficients of `(1-z)^{-K}`. -/
def ratSeq (K : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 1
  | n + 1 => ratSeq K n * (K + n) / ((n : ℝ≥0) + 1)

lemma ratSeq_id (K : ℝ≥0) (j : ℕ) :
    ((j : ℝ≥0) + 1) * ratSeq K (j + 1) = K * ∑ i ∈ range (j + 1), ratSeq K i := by
  induction j with
  | zero => simp [ratSeq]
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, ratSeq]
    have : ((j + 1 : ℕ) : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [mul_div_assoc', mul_comm (((j + 1 : ℕ) : ℝ≥0) + 1), mul_div_assoc,
      div_self this, mul_one]
    push_cast; ring

lemma ratSeq_summable (K θ : ℝ≥0) (hθ : θ < 1) : Summable (fun n => ratSeq K n * θ ^ n) := by
  rw [← NNReal.summable_coe]
  set θ' : ℝ := ((θ : ℝ) + 1) / 2 with hθ'
  have hθr : (θ : ℝ) < 1 := by exact_mod_cast hθ
  have hθ'1 : θ' < 1 := by rw [hθ']; linarith
  have hpos : (0 : ℝ) < (θ' - θ) := by rw [hθ']; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((θ : ℝ) * K / (θ' - θ))
  refine summable_of_ratio_norm_eventually_le hθ'1 ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hKn : (θ : ℝ) * (K + n) ≤ θ' * (n + 1) := by
    have := (div_lt_iff₀ hpos).1 hN
    nlinarith [NNReal.coe_nonneg θ]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : (((ratSeq K (n + 1) * θ ^ (n + 1) : ℝ≥0)) : ℝ) =
      ((ratSeq K n * θ ^ n : ℝ≥0) : ℝ) * ((θ * (K + n)) / (n + 1)) := by
    rw [ratSeq]; push_cast; ring
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg (NNReal.coe_nonneg _), e,
    mul_comm θ']
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  rw [div_le_iff₀ hn1]; linarith

lemma summable_of_lin_rec (u : ℕ → ℝ≥0) (κ : ℝ≥0) (h0 : u 0 ≤ 1)
    (h : ∀ j : ℕ, ((j : ℝ≥0) + 1) * u (j + 1) ≤ κ * ∑ i ∈ range (j + 1), u i)
    (θ : ℝ≥0) (hθ : θ < 1) : Summable (fun n => u n * θ ^ n) := by
  have hur : ∀ n, u n ≤ ratSeq (κ + 1) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      cases n with
      | zero => simpa [ratSeq] using h0
      | succ j =>
        have hj : (0 : ℝ≥0) < (j : ℝ≥0) + 1 := by positivity
        refine le_of_mul_le_mul_left ?_ hj
        rw [ratSeq_id]
        refine (h j).trans ?_
        gcongr with i hi
        · exact le_self_add
        · exact ihn _ (Finset.mem_range.1 hi)
  exact NNReal.summable_of_le (fun n => mul_le_mul_left (hur n) _) (ratSeq_summable _ θ hθ)

/-! ### The base case: `b_n ≤ K^n` -/

lemma sum_mul_geom_le (hp : p < 1) (N : ℕ) :
    ∑ m ∈ range N, ((m : ℝ≥0) + 1) * p ^ m ≤ ((1 - p)⁻¹) ^ 2 := by
  have hp' : (p : ℝ) < 1 := by exact_mod_cast hp
  have key : ∀ N : ℕ, (1 - (p : ℝ)) ^ 2 * ∑ m ∈ range N, ((m : ℝ) + 1) * (p : ℝ) ^ m =
      1 - (N + 1) * (p : ℝ) ^ N + N * (p : ℝ) ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [NNReal.coe_sub hp.le, NNReal.coe_one]
  have h1 : 0 < 1 - (p : ℝ) := by linarith
  rw [inv_eq_one_div, div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm, key]
  have : (N : ℝ) * (p : ℝ) ^ (N + 1) ≤ (N + 1) * (p : ℝ) ^ N := by
    rw [pow_succ]
    have : (p : ℝ) ^ N * p ≤ (p : ℝ) ^ N := mul_le_of_le_one_right (by positivity) hp'.le
    nlinarith [pow_nonneg (NNReal.coe_nonneg p) N]
  linarith

lemma b_le_pow (hp : p < 1) : ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ n, b c p n ≤ K ^ n := by
  refine ⟨max 1 (c * ((1 - p)⁻¹) ^ 2), le_max_left _ _, ?_⟩
  set K := max 1 (c * ((1 - p)⁻¹) ^ 2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ j =>
      have hj : (0 : ℝ≥0) < (j : ℝ≥0) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ hj
      rw [b_ode]
      calc c * ∑ m ∈ range (j + 1), b c p (j - m) * p ^ m *
            ∑ l ∈ range (m + 1), b c p l * b c p (m - l)
          ≤ c * ∑ m ∈ range (j + 1), K ^ j * (((m : ℝ≥0) + 1) * p ^ m) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun m hm => ?_) c
            have hm := Finset.mem_range.1 hm
            calc b c p (j - m) * p ^ m * ∑ l ∈ range (m + 1), b c p l * b c p (m - l)
                ≤ K ^ (j - m) * p ^ m * ∑ l ∈ range (m + 1), K ^ l * K ^ (m - l) := by
                  gcongr with l hl
                  · exact ih _ (by omega)
                  · exact ih _ (by have := Finset.mem_range.1 hl; omega)
                  · exact ih _ (by have := Finset.mem_range.1 hl; omega)
              _ = K ^ j * (((m : ℝ≥0) + 1) * p ^ m) := by
                  have : ∀ l ∈ range (m + 1), K ^ l * K ^ (m - l) = K ^ m := by
                    intro l hl; rw [← pow_add]; congr 1; have := Finset.mem_range.1 hl; omega
                  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  have : K ^ j = K ^ (j - m) * K ^ m := by rw [← pow_add]; congr 1; omega
                  rw [this]; push_cast; ring
        _ = c * K ^ j * ∑ m ∈ range (j + 1), ((m : ℝ≥0) + 1) * p ^ m := by
            rw [← Finset.mul_sum, mul_assoc]
        _ ≤ c * K ^ j * ((1 - p)⁻¹) ^ 2 := by gcongr; exact sum_mul_geom_le hp _
        _ = (c * ((1 - p)⁻¹) ^ 2) * K ^ j := by ring
        _ ≤ K * K ^ j := by gcongr; exact le_max_right _ _
        _ ≤ ((j : ℝ≥0) + 1) * K ^ (j + 1) := by
            rw [pow_succ, mul_comm K]
            exact le_mul_of_one_le_left (zero_le) (by simp)

/-! ### Bootstrap: `B` converges on `[0, ρ]` ⇒ on `[0, 2ρ/(1+p)]` -/

lemma bootstrap (hp : p < 1) (ρ : ℝ≥0) (hρ : Summable (fun n => b c p n * ρ ^ n)) :
    Summable (fun n => b c p n * (2 / (1 + p) * ρ) ^ n) := by
  set S := ∑' n, b c p n * ρ ^ n
  set X : ℝ≥0 := 4 / (1 + p) ^ 2 * ρ
  have h1p : (0 : ℝ≥0) < 1 + p := by positivity
  have hpX : p * X ≤ ρ := by
    have : p * (4 / (1 + p) ^ 2) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one (by positivity)]
      rw [← NNReal.coe_le_coe]; push_cast
      nlinarith [sq_nonneg ((p : ℝ) - 1)]
    calc p * X = (p * (4 / (1 + p) ^ 2)) * ρ := by ring
      _ ≤ 1 * ρ := by gcongr
      _ = ρ := one_mul ρ
  -- uniform bound on the coefficients of `B(pz)^2` at radius `X`
  have hΓ : ∀ m, (p * X) ^ m * ∑ l ∈ range (m + 1), b c p l * b c p (m - l) ≤ S * S := by
    intro m
    calc (p * X) ^ m * ∑ l ∈ range (m + 1), b c p l * b c p (m - l)
        ≤ ρ ^ m * ∑ l ∈ range (m + 1), b c p l * b c p (m - l) := by gcongr
      _ = ∑ l ∈ range (m + 1), (b c p l * ρ ^ l) * (b c p (m - l) * ρ ^ (m - l)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          have : ρ ^ m = ρ ^ l * ρ ^ (m - l) := by
            rw [← pow_add]; congr 1; have := Finset.mem_range.1 hl; omega
          rw [this]; ring
      _ ≤ ∑ l ∈ range (m + 1), (b c p l * ρ ^ l) * S := by
          gcongr with l
          exact hρ.le_tsum' _
      _ = (∑ l ∈ range (m + 1), b c p l * ρ ^ l) * S := by rw [Finset.sum_mul]
      _ ≤ S * S := by gcongr; exact hρ.sum_le_tsum _ (fun _ _ => zero_le)
  -- the linear recursion for `u_n = b_n X^n`
  have hrec : ∀ j : ℕ, ((j : ℝ≥0) + 1) * (b c p (j + 1) * X ^ (j + 1)) ≤
      (c * X * (S * S)) * ∑ i ∈ range (j + 1), b c p i * X ^ i := by
    intro j
    rw [← mul_assoc, b_ode]
    calc c * (∑ m ∈ range (j + 1), b c p (j - m) * p ^ m *
          ∑ l ∈ range (m + 1), b c p l * b c p (m - l)) * X ^ (j + 1)
        = c * X * ∑ m ∈ range (j + 1), (b c p (j - m) * X ^ (j - m)) *
            ((p * X) ^ m * ∑ l ∈ range (m + 1), b c p l * b c p (m - l)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have : X ^ (j + 1) = X * (X ^ (j - m) * X ^ m) := by
            rw [← pow_add, ← pow_succ']; congr 1; have := Finset.mem_range.1 hm; omega
          rw [this, mul_pow]; ring
      _ ≤ c * X * ∑ m ∈ range (j + 1), (b c p (j - m) * X ^ (j - m)) * (S * S) :=
          mul_le_mul_right (Finset.sum_le_sum fun m _ => mul_le_mul_right (hΓ m) _) _
      _ = (c * X * (S * S)) * ∑ i ∈ range (j + 1), b c p i * X ^ i := by
          rw [← Finset.sum_mul]
          have hr := Finset.sum_range_reflect (fun i => b c p i * X ^ i) (j + 1)
          simp only [add_tsub_cancel_right] at hr
          rw [hr]; ring
  have hθ : (1 + p) / 2 < 1 := by
    rw [div_lt_one (by norm_num)]
    have : p < 1 := hp
    calc 1 + p < 1 + 1 := by gcongr
      _ = 2 := by norm_num
  have := summable_of_lin_rec (fun n => b c p n * X ^ n) (c * X * (S * S)) (by simp) hrec
    ((1 + p) / 2) hθ
  convert this using 2 with n
  rw [mul_assoc, ← mul_pow]
  congr 2
  simp only [X]
  field_simp
  ring

/-- **`B` is entire**: its Taylor series converges at every `x ≥ 0`. -/
theorem b_summable (hp : p < 1) (x : ℝ≥0) : Summable (fun n => b c p n * x ^ n) := by
  obtain ⟨K, hK1, hK⟩ := b_le_pow (c := c) hp
  set ρ₀ : ℝ≥0 := (2 * K)⁻¹
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have h0 : Summable (fun n => b c p n * ρ₀ ^ n) := by
    refine NNReal.summable_of_le (fun n => ?_) (NNReal.summable_geometric (r := (2 : ℝ≥0)⁻¹)
      (by norm_num))
    calc b c p n * ρ₀ ^ n ≤ K ^ n * ρ₀ ^ n := by gcongr; exact hK n
      _ = (2 : ℝ≥0)⁻¹ ^ n := by
          rw [← mul_pow]; congr 1; simp only [ρ₀]; field_simp
  set lam : ℝ≥0 := 2 / (1 + p)
  have hlam : 1 < lam := by
    simp only [lam]
    rw [one_lt_div (by positivity)]
    calc 1 + p < 1 + 1 := by gcongr
      _ = 2 := by norm_num
  have hk : ∀ k : ℕ, Summable (fun n => b c p n * (lam ^ k * ρ₀) ^ n) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := bootstrap (c := c) hp _ ih
      convert this using 3; simp only [lam]; ring
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (x / ρ₀) hlam
  refine NNReal.summable_of_le (fun n => ?_) (hk k)
  gcongr
  have hρ0 : 0 < ρ₀ := by simp only [ρ₀]; positivity
  calc x = x / ρ₀ * ρ₀ := by field_simp
    _ ≤ lam ^ k * ρ₀ := by gcongr

/-- `B(x) = ∑ b_n x^n`. -/
def Bfun (c p : ℝ≥0) (x : ℝ≥0) : ℝ≥0 := ∑' n, b c p n * x ^ n

/-- `B` is entire as a function of a complex variable. -/
theorem B_entire (hp : p < 1) (z : ℂ) : Summable (fun n => ((b c p n : ℝ) : ℂ) * z ^ n) := by
  refine Summable.of_norm ?_
  have := b_summable (c := c) hp ‖z‖₊
  rw [← NNReal.summable_coe] at this
  convert this using 1
  funext n
  simp [norm_pow]

/-- Complex majorant `B(z) = ∑_{n ≥ 0} b_n z^n` on `ℂ`. -/
def Bfunℂ (c p : ℝ≥0) (z : ℂ) : ℂ := ∑' n, ((b c p n : ℝ) : ℂ) * z ^ n

/-- Formal power series of `Bfunℂ` at the origin. -/
def BSeries (c p : ℝ≥0) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((b c p n : ℝ) : ℂ)

lemma BSeries_norm (n : ℕ) : ‖BSeries c p n‖ = (b c p n : ℝ) := by
  simp only [BSeries, ContinuousMultilinearMap.norm_mkPiRing, Complex.norm_real,
    Real.norm_of_nonneg (NNReal.coe_nonneg _)]

lemma BSeries_radius_eq_top (hp : p < 1) : (BSeries c p).radius = ⊤ := by
  refine (BSeries c p).radius_eq_top_of_summable_norm fun r => ?_
  have hs := b_summable (c := c) hp r
  rw [← NNReal.summable_coe] at hs
  refine hs.congr fun n => ?_
  push_cast
  rw [BSeries_norm]

/-- `Bfunℂ c p` is complex analytic at every `z ∈ ℂ`. -/
theorem Bfunℂ_analyticAt (hp : p < 1) (z : ℂ) : AnalyticAt ℂ (Bfunℂ c p) z := by
  have hrad := BSeries_radius_eq_top (c := c) hp
  have hps := (BSeries c p).hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  rw [hrad] at hps
  have hsum_eq : (BSeries c p).sum = Bfunℂ c p := by
    funext w
    simp only [FormalMultilinearSeries.sum, BSeries, Bfunℂ,
      ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← hsum_eq]
  exact hps.analyticAt_of_mem (by simp [Metric.eball])

/-- `Bfunℂ c p 0 = 1`. -/
@[simp] theorem Bfunℂ_zero : Bfunℂ c p 0 = 1 := by
  unfold Bfunℂ
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

end

end Thm1
