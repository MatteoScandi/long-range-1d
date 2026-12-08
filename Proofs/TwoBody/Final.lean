import TwoBody.Chain
import Mathlib.Topology.Algebra.Order.Floor

/-!
# (B37)–(B40): the Lieb–Robinson bound for two-body power-law interactions

For a two-body model on `ℤ` with `‖h_{xy}‖ ≤ J |x-y|^{-α}` (`α > 2`) and
`∑_{terms ∋ z} ‖Φ‖ ≤ J₀`, and single-site `A`, `B` at distance `r = |x - y| ≥ 1`:
`‖[A, τ_t(B)]‖ ≤ C ‖A‖ ‖B‖ min{2, (1+|t|)^p / r^α}`, `p = α²/(α-2)`,
with `C` depending only on `α, J, J₀`.
-/

open NormedSpace Complex Metric Finset Real Filter Topology
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

namespace Model

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale)
  (hJ : M.PairBound P.α P.J)
  (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ P.J₀)

include hJ hsite in
/-- The chain bound in the limit. -/
theorem chain_limit (x y : ℤ) (B : 𝔄) (hB : B ∈ M.loc (({y} : Finset ℤ) : Set ℤ))
    (a b : ℤ) (mX : ℕ) (O : 𝔄) (hO : O ∈ M.loc ((Λ2 a b (P.n mX) : Finset ℤ) : Set ℤ))
    (s : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ P.t) :
    ‖LiebRobinson.comm O (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B s)‖ ≤
      ‖O‖ * ‖B‖ * (P.ω y a b mX * (2 * Real.exp (2 * P.κh (M.Nb x) * s))) := by
  have hκ : 0 ≤ 2 * P.κh (M.Nb x) * s := by
    unfold Scale.κh
    have := P.L0_pos; have := P.Λ0_nonneg; have := P.Ssum_nonneg (M.Nb x)
    have : 0 ≤ P.Qc := by
      unfold Scale.Qc
      have : 0 < P.α - 1 := by linarith [P.hα]
      positivity
    positivity
  have hω := P.ω_nonneg y a b mX
  have hOB : 0 ≤ ‖O‖ * ‖B‖ := by positivity
  have hlim : Tendsto (fun n : ℕ => ‖O‖ * ‖B‖ * (P.ω y a b mX *
      (2 * Real.exp (2 * P.κh (M.Nb x) * s)) +
        2 * ((2 * M.Tot P x * s) ^ n / (n.factorial : ℝ)))) atTop
      (𝓝 (‖O‖ * ‖B‖ * (P.ω y a b mX * (2 * Real.exp (2 * P.κh (M.Nb x) * s)) + 2 * 0))) := by
    apply Tendsto.const_mul
    apply Tendsto.const_add
    apply Tendsto.const_mul
    exact FloorSemiring.tendsto_pow_div_factorial_atTop _
  rw [mul_zero, add_zero] at hlim
  apply ge_of_tendsto' hlim
  intro n
  have h := M.chain P hJ hsite x y B hB n a b mX O hO s hs0 hst
  refine le_trans h ?_
  gcongr
  exact Ek_le_exp n hκ

/-- `‖[A, τ_t B]‖ = ‖[τ_{-t} A, B]‖`. -/
lemma comm_swap {H : 𝔄} (hH : IsSelfAdjoint H) (A B : 𝔄) (t : ℝ) :
    ‖LiebRobinson.comm A (τ H t B)‖ = ‖LiebRobinson.comm (τ H (-t) A) B‖ := by
  have e : LiebRobinson.comm (τ H (-t) A) B =
      U H (-t) * LiebRobinson.comm A (τ H t B) * U H (-(-t)) := by
    simp only [LiebRobinson.comm, τ, neg_neg]
    calc U H (-t) * A * U H t * B - B * (U H (-t) * A * U H t)
        = U H (-t) * A * U H t * B * (U H (-t) * U H t) -
            (U H (-t) * U H t) * B * (U H (-t) * A * U H t) := by
          rw [U_neg_mul_U hH]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [e, norm_conj_unitary (U_mem_unitary hH (-t)) (U_mem_unitary hH (-(-t)))]

include hJ hsite in
/-- **The bound at the time `P.t`.** -/
theorem fixed_time (x y : ℤ) (A B : 𝔄) (hA : A ∈ M.loc (({x} : Finset ℤ) : Set ℤ))
    (hB : B ∈ M.loc (({y} : Finset ℤ) : Set ℤ)) :
    ‖LiebRobinson.comm (τ (∑ i, M.Φ i) P.t A) B‖ ≤
      ‖A‖ * ‖B‖ * (2 * Real.exp (2 * P.κh (M.Nb x) * P.t) *
        (4 ^ P.α * P.Ssum (M.Nb x) * P.Fd |(x : ℝ) - y|)) := by
  have h0 : IsSelfAdjoint (M.H0 P.χ) := M.Hpart_sa _
  have h1 : IsSelfAdjoint (M.H1 P) := M.Hpart_sa _
  rw [← M.H0_add_H1 P, comm_Bev h0 (h0.add h1)]
  have hA' : A ∈ M.loc (({x, x} : Finset ℤ) : Set ℤ) := by simpa using hA
  rw [← M.W_full P x x x A (by unfold Dsz; omega) (by unfold Dsz; omega) P.t, comm_sum_left]
  set E := 2 * Real.exp (2 * P.κh (M.Nb x) * P.t)
  have hE : 0 ≤ E := by positivity
  calc ‖∑ m ∈ Finset.range (M.Nb x), LiebRobinson.comm (M.W P x x A m P.t)
        (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B P.t)‖
      ≤ ∑ m ∈ Finset.range (M.Nb x), ‖LiebRobinson.comm (M.W P x x A m P.t)
          (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B P.t)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (M.Nb x), ‖A‖ * P.cw m * ‖B‖ * (P.ω y x x m * E) := by
        apply Finset.sum_le_sum
        intro m _
        have hW := M.W_mem P hA' m P.t
        have hc := M.chain_limit P hJ hsite x y B hB x x m _ hW P.t P.ht le_rfl
        have hWn := M.W_norm P hA' hJ hsite m P.ht le_rfl
        have : 0 ≤ ‖B‖ * (P.ω y x x m * E) := by
          have := P.ω_nonneg y x x m; positivity
        calc _ ≤ _ := hc
          _ = ‖M.W P x x A m P.t‖ * (‖B‖ * (P.ω y x x m * E)) := by ring
          _ ≤ ‖A‖ * P.cw m * (‖B‖ * (P.ω y x x m * E)) := by gcongr
          _ = _ := by ring
    _ = ‖A‖ * ‖B‖ * (E * ∑ m ∈ Finset.range (M.Nb x), P.cw m * P.ω y x x m) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
    _ ≤ ‖A‖ * ‖B‖ * (E * (4 ^ P.α * P.Ssum (M.Nb x) * P.Fd |(x : ℝ) - y|)) := by
        gcongr
        exact Model.A_sum P y x (M.Nb x)

end Model

/-! ### Time dependence of the constants -/

namespace Scale

variable (P : Scale)

lemma k0_ge : P.χ / 2 ≤ P.k0 := by
  unfold k0
  have h1 : (1 : ℝ) ≤ ⌊P.χ⌋₊ := by exact_mod_cast P.one_le_k0
  have h2 := Nat.lt_floor_add_one P.χ
  by_cases h : P.χ ≤ 2
  · linarith
  · push Not at h; linarith

lemma χ_pow : P.χ ^ (2 - P.α) = (1 + P.t) ^ (-2 : ℝ) := by
  unfold χ
  rw [← rpow_mul (by linarith [P.ht])]
  congr 1
  have : P.α - 2 ≠ 0 := by linarith [P.hα]
  field_simp; ring

lemma L0_le : P.L0 ≤ P.χ * (P.v * P.t + 2) := by
  unfold L0 N0
  have h := Nat.ceil_lt_add_one (show 0 ≤ P.χ * (P.v * P.t + 1) by
    have := P.v_pos; have := P.ht; have := P.χ_pos; positivity)
  have := P.one_le_χ
  nlinarith

lemma L0_le' : P.L0 ≤ (P.v + 2) * (1 + P.t) ^ (P.α / (P.α - 2)) := by
  have h := P.L0_le
  have hv := P.v_pos; have ht := P.ht; have hχ := P.χ_pos
  have e : (1 + P.t) ^ (P.α / (P.α - 2)) = P.χ * (1 + P.t) := by
    unfold χ
    rw [← rpow_add_one (by linarith)]
    congr 1
    have : P.α - 2 ≠ 0 := by linarith [P.hα]
    field_simp; ring
  rw [e]
  calc P.L0 ≤ P.χ * (P.v * P.t + 2) := h
    _ ≤ (P.v + 2) * (P.χ * (1 + P.t)) := by nlinarith

lemma L0Λ0t_le : P.L0 * P.Λ0 * P.t ≤ P.J * 2 ^ (P.α - 1) * (P.v + 2) := by
  have hv := P.v_pos; have ht := P.ht; have hχ := P.χ_pos; have hJ := P.hJ
  have hΛ : P.Λ0 ≤ P.J * (2 ^ (P.α - 1) * P.χ ^ (1 - P.α)) := by
    unfold Λ0
    apply mul_le_mul_of_nonneg_left _ hJ
    have : (P.k0 : ℝ) ^ (1 - P.α) ≤ (P.χ / 2) ^ (1 - P.α) :=
      rpow_le_rpow_of_nonpos (by positivity) P.k0_ge (by linarith [P.hα])
    rw [div_rpow hχ.le (by norm_num)] at this
    have e : P.χ ^ (1 - P.α) / 2 ^ (1 - P.α) = 2 ^ (P.α - 1) * P.χ ^ (1 - P.α) := by
      rw [div_eq_mul_inv, ← rpow_neg (by norm_num), neg_sub]; ring
    linarith
  have hχ2 : P.χ * P.χ ^ (1 - P.α) = (1 + P.t) ^ (-2 : ℝ) := by
    rw [← P.χ_pow, mul_comm, ← rpow_add_one hχ.ne']; ring_nf
  have h1t : (1 + P.t) ^ (-2 : ℝ) * (1 + P.t) ^ 2 = 1 := by
    rw [rpow_neg (by linarith), rpow_two]; field_simp
  have hpos : 0 ≤ P.J * 2 ^ (P.α - 1) := by positivity
  have hL := P.L0_le
  have hΛ0 := P.Λ0_nonneg
  calc P.L0 * P.Λ0 * P.t
      ≤ (P.χ * (P.v * P.t + 2)) * (P.J * (2 ^ (P.α - 1) * P.χ ^ (1 - P.α))) * P.t := by
        gcongr
    _ = P.J * 2 ^ (P.α - 1) * ((P.χ * P.χ ^ (1 - P.α)) * ((P.v * P.t + 2) * P.t)) := by ring
    _ ≤ P.J * 2 ^ (P.α - 1) * ((1 + P.t) ^ (-2 : ℝ) * ((P.v + 2) * (1 + P.t) ^ 2)) := by
        rw [hχ2]
        apply mul_le_mul_of_nonneg_left _ hpos
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = P.J * 2 ^ (P.α - 1) * (P.v + 2) := by
        rw [show (1 + P.t) ^ (-2 : ℝ) * ((P.v + 2) * (1 + P.t) ^ 2) =
          (P.v + 2) * ((1 + P.t) ^ (-2 : ℝ) * (1 + P.t) ^ 2) by ring, h1t, mul_one]

lemma κt_le (N : ℕ) : 2 * P.κh N * P.t ≤ 20 * (P.J * 2 ^ (P.α - 1) * (P.v + 2)) * P.Qc * P.Scw := by
  have hQc : 0 ≤ P.Qc := by
    unfold Qc
    have : 0 < P.α - 1 := by linarith [P.hα]
    positivity
  have hS := P.Ssum_le N
  have hS0 := P.Ssum_nonneg N
  have hL := P.L0Λ0t_le
  have hpos : 0 ≤ P.L0 * P.Λ0 * P.t := by
    have := P.L0_pos; have := P.Λ0_nonneg; have := P.ht; positivity
  have hc : 0 ≤ 20 * (P.J * 2 ^ (P.α - 1) * (P.v + 2)) * P.Qc := by
    have := P.hJ; have := P.v_pos; positivity
  unfold κh
  calc 2 * (10 * P.L0 * P.Λ0 * P.Qc * P.Ssum N) * P.t
      = 20 * (P.L0 * P.Λ0 * P.t) * P.Qc * P.Ssum N := by ring
    _ ≤ 20 * (P.J * 2 ^ (P.α - 1) * (P.v + 2)) * P.Qc * P.Scw := by gcongr

lemma Fd_le (r : ℝ) (hr : 0 < r) :
    P.Fd r ≤ min 1 ((P.v + 2) ^ P.α * (1 + P.t) ^ (P.α ^ 2 / (P.α - 2)) / r ^ P.α) := by
  apply le_min (P.Fd_le_one r)
  have hα0 : 0 ≤ P.α := by linarith [P.hα]
  have hL := P.L0_pos
  have hpow : ((P.v + 2) * (1 + P.t) ^ (P.α / (P.α - 2))) ^ P.α =
      (P.v + 2) ^ P.α * (1 + P.t) ^ (P.α ^ 2 / (P.α - 2)) := by
    have := P.v_pos; have := P.ht
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by linarith)]
    congr 2; ring
  rw [← hpow, ← div_rpow (by have := P.v_pos; have := P.ht; positivity) hr.le]
  unfold Fd
  split_ifs with h
  · apply Real.one_le_rpow _ hα0
    rw [le_div_iff₀ hr, one_mul]
    linarith [P.L0_le']
  · apply rpow_le_rpow (by positivity) _ hα0
    exact div_le_div_of_nonneg_right P.L0_le' hr.le

end Scale

end TwoBody
