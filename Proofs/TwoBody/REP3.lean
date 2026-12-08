import TwoBody.REP2

/-!
# The full reproducibility estimate and the exponential–polynomial sums
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale) (y : ℤ)

namespace Scale

/-- `∑_{m<N} cw_m (1+m)^{α+3}`. -/
def Ssum (N : ℕ) : ℝ := ∑ m ∈ Finset.range N, P.cw m * (1 + m) ^ (P.α + 3)

lemma Ssum_nonneg (N : ℕ) : 0 ≤ P.Ssum N := by
  unfold Ssum
  exact Finset.sum_nonneg (fun m _ => mul_nonneg (P.cw_nonneg m) (by positivity))

/-- `e^{-m} (1+m)^a ≤ 2^N N! e^{1/2} e^{-m/2}` with `N = ⌈a⌉`. -/
lemma exp_poly_le (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    Real.exp (-(m : ℝ)) * (1 + m) ^ a ≤
      2 ^ ⌈a⌉₊ * (⌈a⌉₊.factorial : ℝ) * Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2) := by
  set N := ⌈a⌉₊
  have hm1 : (1 : ℝ) ≤ 1 + m := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h1 : (1 + (m : ℝ)) ^ a ≤ (1 + m) ^ (N : ℝ) := rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil a)
  have h2 : (1 + (m : ℝ)) ^ (N : ℝ) ≤ 2 ^ N * N.factorial * Real.exp ((1 + m) / 2) := by
    rw [rpow_natCast]
    have := pow_div_factorial_le_exp (x := (1 + (m : ℝ)) / 2) (by positivity) N
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : Real.exp (-(m : ℝ)) * Real.exp ((1 + m) / 2) = Real.exp (1 / 2) * Real.exp (-(m : ℝ) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc Real.exp (-(m : ℝ)) * (1 + m) ^ a
      ≤ Real.exp (-(m : ℝ)) * (2 ^ N * N.factorial * Real.exp ((1 + m) / 2)) := by
        gcongr; exact le_trans h1 h2
    _ = 2 ^ N * N.factorial * (Real.exp (-(m : ℝ)) * Real.exp ((1 + m) / 2)) := by ring
    _ = _ := by rw [h3]; ring

/-- `∑_{m<N} e^{-m}(1+m)^a ≤ Ce a`. -/
def Ce (a : ℝ) : ℝ := 2 ^ ⌈a⌉₊ * (⌈a⌉₊.factorial : ℝ) * Real.exp (1 / 2) / (1 - Real.exp (-1 / 2))

lemma sum_exp_poly_le (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.exp (-(m : ℝ)) * (1 + m) ^ a ≤ Ce a := by
  have hr0 : 0 ≤ Real.exp (-1 / 2) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / 2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  set C := 2 ^ ⌈a⌉₊ * (⌈a⌉₊.factorial : ℝ) * Real.exp (1 / 2)
  have hC : 0 ≤ C := by positivity
  calc ∑ m ∈ Finset.range N, Real.exp (-(m : ℝ)) * (1 + m) ^ a
      ≤ ∑ m ∈ Finset.range N, C * Real.exp (-1 / 2) ^ m := by
        apply Finset.sum_le_sum
        intro m _
        have := exp_poly_le a ha m
        rw [← Real.exp_nat_mul]
        convert this using 2; ring_nf
    _ = C * ∑ m ∈ Finset.range N, Real.exp (-1 / 2) ^ m := by rw [Finset.mul_sum]
    _ ≤ C * (1 - Real.exp (-1 / 2))⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
    _ = Ce a := by unfold Ce; ring

/-- Uniform bound on `Ssum`. -/
def Scw : ℝ := 1 + 2 * P.Cd * Ce (P.α + 3)

lemma Ssum_le (N : ℕ) : P.Ssum N ≤ P.Scw := by
  have ha : 0 ≤ P.α + 3 := by linarith [P.hα]
  unfold Ssum Scw
  cases N with
  | zero => simp; have := P.Cd_nonneg; have : 0 ≤ Ce (P.α + 3) := by
              unfold Ce
              have : Real.exp (-1 / 2) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
              have : 0 < 1 - Real.exp (-1 / 2) := by linarith
              positivity
            positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    have h0 : P.cw 0 * (1 + ((0 : ℕ) : ℝ)) ^ (P.α + 3) = 1 := by simp [cw]
    rw [h0, add_comm]
    gcongr
    calc ∑ m ∈ Finset.range N, P.cw (m + 1) * (1 + ((m + 1 : ℕ) : ℝ)) ^ (P.α + 3)
        ≤ ∑ m ∈ Finset.range (N + 1), 2 * P.Cd * (Real.exp (-(m : ℝ)) * (1 + m) ^ (P.α + 3)) := by
          rw [Finset.sum_range_succ']
          have : 0 ≤ 2 * P.Cd * (Real.exp (-((0 : ℕ) : ℝ)) * (1 + ((0 : ℕ) : ℝ)) ^ (P.α + 3)) := by
            have := P.Cd_nonneg; positivity
          refine le_trans ?_ (le_add_of_nonneg_right this)
          apply Finset.sum_le_sum
          intro m _
          simp only [cw, Nat.add_one_ne_zero, ↓reduceIte]
          rw [mul_assoc]
      _ = 2 * P.Cd * ∑ m ∈ Finset.range (N + 1), Real.exp (-(m : ℝ)) * (1 + m) ^ (P.α + 3) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * P.Cd * Ce (P.α + 3) := by
          have := P.Cd_nonneg
          gcongr
          exact sum_exp_poly_le _ ha _

/-- The effective long-range velocity (half of it). -/
def κh (N : ℕ) : ℝ := 10 * P.L0 * P.Λ0 * P.Qc * P.Ssum N

end Scale

namespace Model

/-- **Reproducibility.** -/
theorem rep (hJ : M.PairBound P.α P.J) (N : ℕ) (a b : ℤ) (mX : ℕ) :
    ∑ i, ∑ m ∈ Finset.range N,
      (if M.long P i ∧ ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) (Λ2 a b (P.n mX))
        then ‖M.Φ i‖ * P.cw m * P.ω y (M.p i) (M.q i) m else 0) ≤
      P.κh N * P.ω y a b mX := by
  have hL := P.L0_pos
  have hΛ := P.Λ0_nonneg
  have hQc : 0 ≤ P.Qc := by
    unfold Scale.Qc
    have : 0 < P.α - 1 := by linarith [P.hα]
    positivity
  have hFX := P.Fd_nonneg (P.δ y a b mX)
  rw [Finset.sum_comm]
  unfold Scale.κh Scale.Ssum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  have hlev := M.rep_level P y hJ a b m mX
  have hcw := P.cw_nonneg m
  -- pull cw_m out
  have hpull : ∑ i, (if M.long P i ∧ ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) (Λ2 a b (P.n mX))
      then ‖M.Φ i‖ * P.cw m * P.ω y (M.p i) (M.q i) m else 0) =
      P.cw m * ∑ i, (if M.long P i ∧ ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) (Λ2 a b (P.n mX))
        then ‖M.Φ i‖ * P.ω y (M.p i) (M.q i) m else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
  rw [hpull]
  -- arithmetic of the counting factor
  have hR : (2 * ((P.n m + P.n mX : ℕ) : ℝ) + 1) ≤ 5 * P.L0 * (1 + m) * (1 + mX) := by
    have h1 := P.rho_le m
    have h2 := P.rho_le mX
    have e1 : (P.n m : ℝ) = P.rho m * P.L0 := by unfold Scale.rho; field_simp
    have e2 : (P.n mX : ℝ) = P.rho mX * P.L0 := by unfold Scale.rho; field_simp
    push_cast
    rw [e1, e2]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmX : (0 : ℝ) ≤ mX := Nat.cast_nonneg mX
    have h1L := P.one_le_L0
    have a1 : P.rho m * P.L0 ≤ (1 + 2 * m) * P.L0 := mul_le_mul_of_nonneg_right h1 hL.le
    have a2 : P.rho mX * P.L0 ≤ (1 + 2 * mX) * P.L0 := mul_le_mul_of_nonneg_right h2 hL.le
    have a3 : 2 * (P.rho m * P.L0 + P.rho mX * P.L0) + 1 ≤ P.L0 * (5 + 4 * m + 4 * mX) := by
      nlinarith
    have a4 : P.L0 * (5 + 4 * m + 4 * mX) ≤ 5 * P.L0 * (1 + m) * (1 + mX) := by
      have : 0 ≤ P.L0 * (m + mX + 5 * (m * mX)) := by positivity
      nlinarith
    linarith
  have hQ := P.Qρ_le m
  have hQ0 : 0 ≤ P.Qρ (P.rho m) := by
    unfold Scale.Qρ
    have := P.rho_nonneg m
    have : 0 < P.α - 1 := by linarith [P.hα]
    positivity
  have hpow : (1 + (m : ℝ)) ^ (P.α + 3) = (1 + m) * (1 + m) * (1 + m) ^ (P.α + 1) := by
    rw [show P.α + 3 = (P.α + 1) + 1 + 1 by ring, rpow_add (by positivity),
      rpow_add (by positivity), rpow_one]; ring
  calc P.cw m * ∑ i, _ ≤ P.cw m * ((1 + m) * (2 * (2 * (P.n m + P.n mX : ℕ) + 1) *
        (P.Λ0 * P.Qρ (P.rho m) * P.Fd (P.δ y a b mX)))) := by gcongr
    _ ≤ P.cw m * ((1 + m) * (2 * (5 * P.L0 * (1 + m) * (1 + mX)) *
        (P.Λ0 * (P.Qc * (1 + m) ^ (P.α + 1)) * P.Fd (P.δ y a b mX)))) := by
        gcongr
    _ = 10 * P.L0 * P.Λ0 * P.Qc * (P.cw m * (1 + m) ^ (P.α + 3)) *
        P.ω y a b mX := by rw [hpow]; unfold Scale.ω; ring

/-- The sum over the pieces of `A`. -/
lemma A_sum (x : ℤ) (N : ℕ) :
    ∑ m ∈ Finset.range N, P.cw m * P.ω y x x m ≤
      4 ^ P.α * P.Ssum N * P.Fd |(x : ℝ) - y| := by
  have hα0 : 0 ≤ P.α := by linarith [P.hα]
  unfold Scale.Ssum
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m _
  have hcw := P.cw_nonneg m
  have hω : P.ω y x x m ≤ (1 + m) * ((4 * (1 + m)) ^ P.α * P.Fd |(x : ℝ) - y|) := by
    unfold Scale.ω Scale.δ
    rw [min_self]
    gcongr
    calc P.Fd (|(x : ℝ) - y| - P.n m) ≤ (1 + 2 * P.n m / P.L0) ^ P.α * P.Fd |(x : ℝ) - y| :=
          P.Fd_shift _ (Nat.cast_nonneg _)
      _ ≤ (4 * (1 + m)) ^ P.α * P.Fd |(x : ℝ) - y| := by
          have := P.Fd_nonneg |(x : ℝ) - y|
          have hρ := P.rho_le m
          have : 1 + 2 * (P.n m : ℝ) / P.L0 = 1 + 2 * P.rho m := by unfold Scale.rho; ring
          rw [this]
          gcongr
          · have := P.rho_nonneg m; positivity
          · linarith
  have hpow : (1 + (m : ℝ)) * (4 * (1 + m)) ^ P.α ≤ 4 ^ P.α * (1 + m) ^ (P.α + 3) := by
    rw [mul_rpow (by norm_num) (by positivity)]
    have hm1 : (1 : ℝ) ≤ 1 + m := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have : (1 + (m : ℝ)) ^ (P.α + 1) ≤ (1 + m) ^ (P.α + 3) :=
      rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have e : (1 + (m : ℝ)) * (1 + m) ^ P.α = (1 + m) ^ (P.α + 1) := by
      rw [rpow_add (by positivity), rpow_one]; ring
    have h4 : (0 : ℝ) ≤ 4 ^ P.α := by positivity
    nlinarith
  have hF := P.Fd_nonneg |(x : ℝ) - y|
  calc P.cw m * P.ω y x x m ≤ P.cw m * ((1 + m) * ((4 * (1 + m)) ^ P.α * P.Fd |(x : ℝ) - y|)) := by
        gcongr
    _ = P.cw m * ((1 + m) * (4 * (1 + m)) ^ P.α) * P.Fd |(x : ℝ) - y| := by ring
    _ ≤ P.cw m * (4 ^ P.α * (1 + m) ^ (P.α + 3)) * P.Fd |(x : ℝ) - y| := by gcongr
    _ = 4 ^ P.α * (P.cw m * (1 + m) ^ (P.α + 3)) * P.Fd |(x : ℝ) - y| := by ring

end Model

end TwoBody
