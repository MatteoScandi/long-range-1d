import LiebRobinson.Imports

/-!
# Heisenberg dynamics in a C*-algebra

`U H t = exp (t • (I • H)) = e^{itH}` and `τ H t B = e^{itH} B e^{-itH}`.
For self-adjoint `H` these are unitaries, so `τ` is isometric. We also record the
derivatives of the exponentials and some commutator algebra.
-/

open NormedSpace Complex

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The commutator `[a, b] = ab - ba`. -/
def comm (a b : 𝔄) : 𝔄 := a * b - b * a

lemma norm_comm_le (a b : 𝔄) : ‖comm a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  unfold comm
  calc ‖a * b - b * a‖ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖a‖ * ‖b‖ := by ring

lemma comm_eq_zero_of_commute {a b : 𝔄} (h : Commute a b) : comm a b = 0 := by
  simp [comm, h.eq]

@[simp] lemma comm_zero_left (b : 𝔄) : comm 0 b = 0 := by simp [comm]

lemma comm_smul_left (c : ℂ) (a b : 𝔄) : comm (c • a) b = c • comm a b := by
  simp [comm, smul_sub]

lemma comm_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝔄) (b : 𝔄) :
    comm (∑ i ∈ s, f i) b = ∑ i ∈ s, comm (f i) b := by
  simp [comm, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- `U H t = e^{itH}`. -/
def U (H : 𝔄) (t : ℝ) : 𝔄 := exp (t • (I • H))

/-- Heisenberg dynamics `τ_t(B) = e^{itH} B e^{-itH}`. -/
def τ (H : 𝔄) (t : ℝ) (B : 𝔄) : 𝔄 := U H t * B * U H (-t)

@[simp] lemma U_zero (H : 𝔄) : U H 0 = 1 := by simp [U]

@[simp] lemma τ_zero (H : 𝔄) (B : 𝔄) : τ H 0 B = B := by simp [τ]

lemma U_neg_eq (H : 𝔄) (t : ℝ) : U H (-t) = exp (t • (-(I • H))) := by
  simp [U, neg_smul, smul_neg]

lemma U_neg_H (H : 𝔄) (t : ℝ) : U (-H) t = U H (-t) := by
  simp [U, neg_smul, smul_neg]

lemma τ_neg_H (H : 𝔄) (t : ℝ) (B : 𝔄) : τ (-H) (-t) B = τ H t B := by
  simp [τ, U_neg_H]

lemma U_mem_unitary {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) : U H t ∈ unitary 𝔄 := by
  have hsa : IsSelfAdjoint ((t : ℂ) • H) := by
    refine IsSelfAdjoint.smul ?_ hH
    show star (t : ℂ) = t
    exact Complex.conj_ofReal t
  have h : U H t = (selfAdjoint.expUnitary ⟨(t : ℂ) • H, hsa⟩ : 𝔄) := by
    rw [selfAdjoint.expUnitary_coe, U]
    congr 1
    rw [smul_comm I (t : ℂ) H, Complex.coe_smul]
  rw [h]
  exact (selfAdjoint.expUnitary _).prop

/-- `τ` is isometric. -/
lemma norm_conj_unitary {P Q : 𝔄} (hP : P ∈ unitary 𝔄) (hQ : Q ∈ unitary 𝔄) (C : 𝔄) :
    ‖P * C * Q‖ = ‖C‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hQ, CStarRing.norm_mem_unitary_mul _ hP]

lemma norm_τ {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) (B : 𝔄) : ‖τ H t B‖ = ‖B‖ :=
  norm_conj_unitary (U_mem_unitary hH t) (U_mem_unitary hH (-t)) B

/-- The trivial bound `‖[A, τ_t B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
lemma norm_comm_τ_le_two {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) (A B : 𝔄) :
    ‖comm A (τ H t B)‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  simpa [norm_τ hH] using norm_comm_le A (τ H t B)

lemma hasDerivAt_exp_smul (z : 𝔄) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • z)) (exp (t • z) * z) t :=
  hasDerivAt_exp_smul_const z t

lemma hasDerivAt_exp_smul' (z : 𝔄) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • z)) (z * exp (t • z)) t :=
  hasDerivAt_exp_smul_const' z t

/-- The algebraic identity behind the interaction picture. Write `Q = E B Ē` for the evolved
`B`, `C = [A, Q]` and `x = x₁ + x_v` (`x = iH`, `x₁ = iH₁`), and assume `[x₁, A] = 0`. The
product-rule derivative of `t ↦ P C P̄` (with `P' = -P x₁`, `P̄' = x₁ P̄`,
`Q' = x Q - Q x`) equals `P [A, [x_v, Q]] P̄`. Only `[x₁, A] = 0` is used; the rest is ring
arithmetic. -/
lemma interaction_identity (P Pb E Eb A B x1 xv : 𝔄) (hc : x1 * A = A * x1) :
    (P * -x1 * (A * (E * B * Eb) - E * B * Eb * A)
        + P * (0 * (E * B * Eb) + A * ((x1 + xv) * E * B * Eb + E * B * (Eb * -(x1 + xv)))
          - (((x1 + xv) * E * B * Eb + E * B * (Eb * -(x1 + xv))) * A
            + E * B * Eb * 0))) * Pb
      + P * (A * (E * B * Eb) - E * B * Eb * A) * (x1 * Pb)
    = P * comm A (comm xv (E * B * Eb)) * Pb := by
  have hc' : x1 * A - A * x1 = 0 := sub_eq_zero.mpr hc
  calc _ = P * comm A (comm xv (E * B * Eb)) * Pb
        + P * (-(x1 * A - A * x1) * (E * B * Eb) + (E * B * Eb) * (x1 * A - A * x1)) * Pb := by
          simp only [comm]; noncomm_ring
    _ = _ := by rw [hc']; simp

end LiebRobinson
