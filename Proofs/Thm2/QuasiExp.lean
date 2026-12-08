import Thm2.Lower
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Elementary estimates for the quasi-exponential profile `F(r) = e^{-ξ r^ε}`

* (`eq:60`) `∑_{r ≥ 1} e^{-ξ r^ε} ≤ ∫_0^∞ e^{-ξ x^ε} dx = Γ(1/ε)/(ε ξ^{1/ε}) =: C_{ξ,ε}`.
* tail: `∑_{r > R} e^{-ξ r^ε} ≤ K_{ξ,ε} R^{1-ε} e^{-ξ R^ε}` for `R ≥ 1`, with the explicit constant
  `K = (2/(ξε)) (1+c)^{1-ε}`, `c = (2/(ξε))^{1/ε}` (telescoping against
  `g(t) = (t+c)^{1-ε} e^{-ξ t^ε}`, whose slope is `≤ -(ξε/2) e^{-ξ t^ε}`).
* the tree weights `w_k = exp(-ξ c_ε (2^k - 2^{kε}))`, `c_ε = (2(1-2^{-(1-ε)}))^{-1}`, satisfy
  `w_0 = 1`, `w_{k+1} = e^{-ξ (2^k)^ε} w_k²`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset Real MeasureTheory Set

namespace Thm2

noncomputable section

variable {ξ ε : ℝ}

/-! ### The constant `C_{ξ,ε}` -/

/-- `C_{ξ,ε} = Γ(1/ε)/(ε ξ^{1/ε})`. -/
def Cxe (ξ ε : ℝ) : ℝ := Real.Gamma (1 / ε) / (ε * ξ ^ (1 / ε))

lemma Cxe_pos (hξ : 0 < ξ) (hε : 0 < ε) : 0 < Cxe ξ ε :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)

lemma integral_eq_Cxe (hξ : 0 < ξ) (hε : 0 < ε) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-ξ * x ^ ε) = Cxe ξ ε := by
  rw [integral_exp_neg_mul_rpow hε hξ, Cxe, Real.Gamma_add_one (one_div_ne_zero hε.ne'),
    neg_div, Real.rpow_neg hξ.le]
  field_simp

lemma integrableOn_exp (hξ : 0 < ξ) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => Real.exp (-ξ * x ^ ε)) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_eq_Cxe hξ hε] at h0
  exact (Cxe_pos hξ hε).ne' h0

/-- **Eq. (`60`)**: `∑_{r=1}^{n} e^{-ξ r^ε} ≤ C_{ξ,ε}`. -/
lemma sum_exp_le (hξ : 0 < ξ) (hε : 0 < ε) (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-ξ * ((i : ℝ) + 1) ^ ε) ≤ Cxe ξ ε := by
  set f : ℝ → ℝ := fun x => Real.exp (-ξ * x ^ ε)
  have hanti : AntitoneOn f (Icc 0 (0 + n)) := by
    intro a ha b hb hab
    simp only [f]
    refine Real.exp_le_exp.2 ?_
    have : a ^ ε ≤ b ^ ε := Real.rpow_le_rpow ha.1 hab hε.le
    nlinarith
  have h1 := hanti.sum_le_integral
  calc ∑ i ∈ range n, Real.exp (-ξ * ((i : ℝ) + 1) ^ ε)
      = ∑ i ∈ range n, f (0 + ((i + 1 : ℕ) : ℝ)) := by simp [f]
    _ ≤ ∫ x in (0 : ℝ)..0 + n, f x := h1
    _ = ∫ x in Ioc (0 : ℝ) n, f x := by
        rw [zero_add, intervalIntegral.integral_of_le (by positivity)]
    _ ≤ ∫ x in Ioi (0 : ℝ), f x :=
        setIntegral_mono_set (integrableOn_exp hξ hε)
          (ae_of_all _ fun x => (Real.exp_pos _).le) Ioc_subset_Ioi_self.eventuallyLE
    _ = Cxe ξ ε := integral_eq_Cxe hξ hε

/-- `∑_{r ≥ 1} F(r) ≤ C_{ξ,ε}` for `F(r) ≤ e^{-ξ r^ε}`. -/
lemma tsum_le_Cxe (hξ : 0 < ξ) (hε : 0 < ε) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) :
    ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ ((Cxe ξ ε).toNNReal : ℝ≥0∞) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe,
    Real.le_toNNReal_iff_coe_le (Cxe_pos hξ hε).le]
  push_cast
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_exp_le hξ hε n)
  have := hF (i + 1) (by omega)
  push_cast at this
  exact this

/-! ### The tail `∑_{r > R} e^{-ξ r^ε}` -/

/-- `c = (2/(ξε))^{1/ε}`, so that `c^{-ε} = ξε/2`. -/
def cT (ξ ε : ℝ) : ℝ := (2 / (ξ * ε)) ^ (1 / ε)

/-- `g(t) = (t+c)^{1-ε} e^{-ξ t^ε}`. -/
def gT (ξ ε : ℝ) (t : ℝ) : ℝ := (t + cT ξ ε) ^ (1 - ε) * Real.exp (-ξ * t ^ ε)

lemma cT_pos (hξ : 0 < ξ) (hε : 0 < ε) : 0 < cT ξ ε := by unfold cT; positivity

lemma cT_rpow (hξ : 0 < ξ) (hε : 0 < ε) : cT ξ ε ^ (-ε) = ξ * ε / 2 := by
  unfold cT
  rw [← Real.rpow_mul (by positivity), show 1 / ε * -ε = -1 by field_simp, Real.rpow_neg_one,
    inv_div]

lemma gT_nonneg (t : ℝ) (ht : 0 ≤ t) (hξ : 0 < ξ) (hε : 0 < ε) : 0 ≤ gT ξ ε t := by
  unfold gT
  have := cT_pos hξ hε
  positivity

/-- One step of the telescoping: `(ξε/2) e^{-ξ(t+1)^ε} ≤ g(t) - g(t+1)` for `t ≥ 1`. -/
lemma gT_step (hξ : 0 < ξ) (hε : 0 < ε) (hε1 : ε < 1) (t : ℝ) (ht : 1 ≤ t) :
    ξ * ε / 2 * Real.exp (-ξ * (t + 1) ^ ε) ≤ gT ξ ε t - gT ξ ε (t + 1) := by
  set c := cT ξ ε
  have hc := cT_pos hξ hε
  set g' : ℝ → ℝ := fun y => (1 * (1 - ε) * (y + c) ^ (1 - ε - 1)) * Real.exp (-ξ * y ^ ε) +
    (y + c) ^ (1 - ε) * (Real.exp (-ξ * y ^ ε) * (-ξ * (ε * y ^ (ε - 1))))
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt (gT ξ ε) (g' y) y := by
    intro y hy
    have hu : HasDerivAt (fun y => (y + c) ^ (1 - ε)) (1 * (1 - ε) * (y + c) ^ (1 - ε - 1)) y :=
      ((hasDerivAt_id' y).add_const c).rpow_const (Or.inl (by positivity))
    have hv : HasDerivAt (fun y => Real.exp (-ξ * y ^ ε))
        (Real.exp (-ξ * y ^ ε) * (-ξ * (ε * y ^ (ε - 1)))) y :=
      ((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul (-ξ)).exp
    exact hu.mul hv
  obtain ⟨y, hy, hslope⟩ := exists_hasDerivAt_eq_slope (gT ξ ε) g' (by linarith : t < t + 1)
    (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hd x (by linarith [hx.1]))
  rw [show t + 1 - t = 1 by ring, div_one] at hslope
  have hy0 : 0 < y := by linarith [hy.1]
  set E := Real.exp (-ξ * y ^ ε)
  have hE : 0 < E := Real.exp_pos _
  -- `(y+c)^{1-ε} y^{ε-1} ≥ 1`
  have hA : 1 ≤ (y + c) ^ (1 - ε) * y ^ (ε - 1) := by
    have h1 : y ^ (1 - ε) ≤ (y + c) ^ (1 - ε) :=
      Real.rpow_le_rpow hy0.le (by linarith) (by linarith)
    have h2 : y ^ (1 - ε) * y ^ (ε - 1) = 1 := by
      rw [← Real.rpow_add hy0, show 1 - ε + (ε - 1) = 0 by ring, Real.rpow_zero]
    have h3 : 0 < y ^ (ε - 1) := Real.rpow_pos_of_pos hy0 _
    nlinarith
  -- `(y+c)^{-ε} ≤ c^{-ε} = ξε/2`
  have hB : (y + c) ^ (1 - ε - 1) ≤ ξ * ε / 2 := by
    rw [show 1 - ε - 1 = -ε by ring, ← cT_rpow hξ hε]
    exact Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
  have hB0 : 0 ≤ (y + c) ^ (1 - ε - 1) := by positivity
  have hg' : g' y = E * ((1 - ε) * (y + c) ^ (1 - ε - 1) -
      ξ * ε * ((y + c) ^ (1 - ε) * y ^ (ε - 1))) := by simp only [g', E]; ring
  have hbr : (1 - ε) * (y + c) ^ (1 - ε - 1) - ξ * ε * ((y + c) ^ (1 - ε) * y ^ (ε - 1)) ≤
      -(ξ * ε / 2) := by
    have h1 : (1 - ε) * (y + c) ^ (1 - ε - 1) ≤ ξ * ε / 2 := by
      have : (1 - ε) * (y + c) ^ (1 - ε - 1) ≤ 1 * (y + c) ^ (1 - ε - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hB0
      linarith
    have h2 : ξ * ε ≤ ξ * ε * ((y + c) ^ (1 - ε) * y ^ (ε - 1)) := by
      have : 0 < ξ * ε := by positivity
      nlinarith
    linarith
  have hEt : Real.exp (-ξ * (t + 1) ^ ε) ≤ E := by
    refine Real.exp_le_exp.2 ?_
    have : y ^ ε ≤ (t + 1) ^ ε := Real.rpow_le_rpow hy0.le hy.2.le hε.le
    nlinarith
  have hξε : 0 < ξ * ε / 2 := by positivity
  calc ξ * ε / 2 * Real.exp (-ξ * (t + 1) ^ ε) ≤ ξ * ε / 2 * E := by gcongr
    _ ≤ -(E * ((1 - ε) * (y + c) ^ (1 - ε - 1) - ξ * ε * ((y + c) ^ (1 - ε) * y ^ (ε - 1)))) := by
        nlinarith
    _ = gT ξ ε t - gT ξ ε (t + 1) := by rw [← hg', hslope]; ring

/-- `K_{ξ,ε} = (2/(ξε)) (1+c)^{1-ε}`. -/
def Kxe (ξ ε : ℝ) : ℝ := 2 / (ξ * ε) * (1 + cT ξ ε) ^ (1 - ε)

lemma tail_partial (hξ : 0 < ξ) (hε : 0 < ε) (hε1 : ε < 1) (R : ℕ) (hR : 1 ≤ R) (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-ξ * (((i + R + 1 : ℕ) : ℝ)) ^ ε) ≤
      2 / (ξ * ε) * (gT ξ ε R - gT ξ ε (R + n)) := by
  have hξε : 0 < ξ * ε := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep := gT_step hξ hε hε1 ((R : ℝ) + n) (by
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have : (0 : ℝ) ≤ n := by positivity
      linarith)
    have he : (((n + R + 1 : ℕ) : ℝ)) = (R : ℝ) + n + 1 := by push_cast; ring
    rw [he]
    have : Real.exp (-ξ * ((R : ℝ) + n + 1) ^ ε) ≤
        2 / (ξ * ε) * (gT ξ ε (R + n) - gT ξ ε (R + n + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hξε]
      nlinarith
    calc _ ≤ 2 / (ξ * ε) * (gT ξ ε R - gT ξ ε (R + n)) +
          2 / (ξ * ε) * (gT ξ ε (R + n) - gT ξ ε (R + n + 1)) := add_le_add ih this
      _ = _ := by push_cast; ring_nf

/-- **Tail bound**: `∑_{r > R} e^{-ξ r^ε} ≤ K_{ξ,ε} R^{1-ε} e^{-ξ R^ε}` for `R ≥ 1`. -/
lemma tail_sum_exp_le (hξ : 0 < ξ) (hε : 0 < ε) (hε1 : ε < 1) (R : ℕ) (hR : 1 ≤ R) (n : ℕ) :
    ∑ i ∈ range n, Real.exp (-ξ * (((i + R + 1 : ℕ) : ℝ)) ^ ε) ≤
      Kxe ξ ε * (R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε) := by
  have hξε : 0 < ξ * ε := by positivity
  have hc := cT_pos hξ hε
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine (tail_partial hξ hε hε1 R hR n).trans ?_
  have hg0 : 0 ≤ gT ξ ε (R + n) := gT_nonneg _ (by positivity) hξ hε
  have hgR : gT ξ ε R ≤ (1 + cT ξ ε) ^ (1 - ε) * (R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε) := by
    unfold gT
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
    nlinarith
  calc 2 / (ξ * ε) * (gT ξ ε R - gT ξ ε (R + n)) ≤ 2 / (ξ * ε) * gT ξ ε R := by
        gcongr; linarith
    _ ≤ 2 / (ξ * ε) * ((1 + cT ξ ε) ^ (1 - ε) * (R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε)) := by
        gcongr
    _ = _ := by unfold Kxe; ring

lemma Kxe_pos (hξ : 0 < ξ) (hε : 0 < ε) : 0 < Kxe ξ ε := by
  have := cT_pos hξ hε; unfold Kxe; positivity

/-- `∑_{r > R} F(r) ≤ K R^{1-ε} e^{-ξ R^ε}` for `F(r) ≤ e^{-ξ r^ε}`. -/
lemma tsum_tail_le (hξ : 0 < ξ) (hε : 0 < ε) (hε1 : ε < 1) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) (R : ℕ) (hR : 1 ≤ R) :
    ∑' r, ((F (r + R + 1) : ℝ≥0) : ℝ≥0∞) ≤
      ((Kxe ξ ε * (R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε)).toNNReal : ℝ≥0∞) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe,
    Real.le_toNNReal_iff_coe_le (by have := Kxe_pos hξ hε; positivity)]
  push_cast
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (tail_sum_exp_le hξ hε hε1 R hR n)
  exact hF (i + R + 1) (by omega)

/-! ### The tree weights `w_k` -/

/-- `c_ε = (2(1-2^{-(1-ε)}))^{-1}`. -/
def cε (ε : ℝ) : ℝ := 1 / (2 * (1 - (2 : ℝ) ^ (-(1 - ε))))

lemma cε_eq (ε : ℝ) : cε ε = 1 / (2 - (2 : ℝ) ^ ε) := by
  unfold cε
  rw [show -(1 - ε) = ε - 1 by ring, Real.rpow_sub_one two_ne_zero]
  congr 1; ring

lemma two_rpow_lt (hε1 : ε < 1) : (2 : ℝ) ^ ε < 2 := by
  have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hε1
  simpa using this

lemma cε_pos (hε1 : ε < 1) : 0 < cε ε := by
  rw [cε_eq]; have := two_rpow_lt hε1; exact one_div_pos.2 (by linarith)

/-- `w_k = exp(-ξ c_ε (2^k - 2^{kε}))`. -/
def wq (ξ ε : ℝ) (k : ℕ) : ℝ := Real.exp (-ξ * cε ε * ((2 : ℝ) ^ k - (2 : ℝ) ^ ((k : ℝ) * ε)))

lemma wq_zero : wq ξ ε 0 = 1 := by simp [wq]

lemma two_pow_rpow (k : ℕ) (ε : ℝ) : (((2 ^ k : ℕ) : ℝ)) ^ ε = (2 : ℝ) ^ ((k : ℝ) * ε) := by
  rw [show (((2 ^ k : ℕ) : ℝ)) = (2 : ℝ) ^ (k : ℝ) by push_cast; rw [Real.rpow_natCast],
    ← Real.rpow_mul (by norm_num)]

/-- The recursion `w_{k+1} = e^{-ξ (2^k)^ε} w_k²`. -/
lemma wq_succ (hε1 : ε < 1) (k : ℕ) :
    wq ξ ε (k + 1) = Real.exp (-ξ * (((2 ^ k : ℕ) : ℝ)) ^ ε) * (wq ξ ε k * wq ξ ε k) := by
  unfold wq
  rw [two_pow_rpow, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hc : cε ε * (2 - (2 : ℝ) ^ ε) = 1 := by
    rw [cε_eq]; have := two_rpow_lt hε1; field_simp
  have h1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ε) = (2 : ℝ) ^ ((k : ℝ) * ε) * (2 : ℝ) ^ ε := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  rw [h1, pow_succ]
  linear_combination (-(ξ * (2 : ℝ) ^ ((k : ℝ) * ε))) * hc

lemma wq_nonneg (k : ℕ) : 0 ≤ wq ξ ε k := (Real.exp_pos _).le

/-- `w_k = exp(-ξ c_ε ((n_k+1) - (n_k+1)^ε))` with `n_k = 2^k - 1`. -/
lemma wq_eq_nk (k : ℕ) : wq ξ ε k =
    Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) := by
  have hN1 : (((2 ^ k - 1 : ℕ) : ℝ) + 1) = (((2 ^ k : ℕ) : ℝ)) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [hN1, two_pow_rpow, wq, Nat.cast_pow, Nat.cast_ofNat]

/-- The arithmetic behind the divergence: for `u ≥ 2 e^{ξ c_ε}`,
`(u/2)^{n_k} w_k 2^k ≥ 2^k e^{-ξ c_ε}`. -/
lemma tree_lower (hξ : 0 < ξ) (hε1 : ε < 1) (u : ℝ) (hu : 2 * Real.exp (ξ * cε ε) ≤ u) (k : ℕ) :
    (2 : ℝ) ^ k * Real.exp (-(ξ * cε ε)) ≤ (u / 2) ^ (2 ^ k - 1) * wq ξ ε k * 2 ^ k := by
  set a : ℝ := ξ * cε ε
  have ha : 0 ≤ a := (mul_pos hξ (cε_pos hε1)).le
  set N := 2 ^ k - 1 with hN
  have hN1 : ((N : ℝ) + 1) = (2 : ℝ) ^ k := by
    rw [hN, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have hw : Real.exp (-(a * (N + 1))) ≤ wq ξ ε k := by
    unfold wq
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by positivity
    rw [hN1]
    simp only [a] at *
    nlinarith
  have hxN : Real.exp (a * N) ≤ (u / 2) ^ N := by
    rw [show a * N = N * a by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ N
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hu2 : 0 ≤ (u / 2) ^ N := pow_nonneg (by linarith [Real.exp_pos a]) _
  calc (2 : ℝ) ^ k * Real.exp (-a) = Real.exp (a * N) * Real.exp (-(a * (N + 1))) * 2 ^ k := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ (u / 2) ^ N * wq ξ ε k * 2 ^ k := by gcongr

end

end Thm2
