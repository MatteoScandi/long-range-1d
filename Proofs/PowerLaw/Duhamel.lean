import LiebRobinson.OneD

/-!
# Duhamel comparison of two Heisenberg dynamics

For self-adjoint `H₀, H₁` and `H = H₀ + H₁`:
`‖[O, τ^H_t A]‖ ≤ ‖[O, τ^{H₀}_t A]‖ + 2 ‖O‖ · t · sup_{s ∈ [0,t]} ‖[H₁, τ^{H₀}_s A]‖`.
-/

open NormedSpace Complex

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

lemma star_U {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) : star (U H t) = U H (-t) := by
  rw [U, star_exp, U_neg_eq]
  congr 1
  rw [star_smul, star_trivial, star_smul, hH.star_eq]
  simp [Complex.conj_I, neg_smul, smul_neg]

lemma U_mul_U_neg {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) : U H t * U H (-t) = 1 := by
  rw [← star_U hH]; exact Unitary.mul_star_self_of_mem (U_mem_unitary hH t)

lemma U_neg_mul_U {H : 𝔄} (hH : IsSelfAdjoint H) (t : ℝ) : U H (-t) * U H t = 1 := by
  have := U_mul_U_neg hH (-t); rwa [neg_neg] at this

lemma comm_sub_right (O a b : 𝔄) : comm O (a - b) = comm O a - comm O b := by
  simp only [comm]; noncomm_ring

/-- **Duhamel comparison.** -/
lemma duhamel {H0 H1 : 𝔄} (h0 : IsSelfAdjoint H0) (h1 : IsSelfAdjoint H1) (O A : 𝔄)
    (t M : ℝ) (ht : 0 ≤ t) (hM : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖comm H1 (τ H0 s A)‖ ≤ M) :
    ‖comm O (τ (H0 + H1) t A)‖ ≤ ‖comm O (τ H0 t A)‖ + 2 * ‖O‖ * (M * t) := by
  have hH : IsSelfAdjoint (H0 + H1) := h0.add h1
  set H := H0 + H1 with hHdef
  -- g s = U_H(-s) τ⁰_s(A) U_H(s)
  set g : ℝ → 𝔄 := fun s => U H (-s) * τ H0 s A * U H s with hg
  set x0 : 𝔄 := I • H0 with hx0
  set x1 : 𝔄 := I • H1 with hx1
  have hx : I • H = x0 + x1 := by rw [hHdef, smul_add]
  set g' : ℝ → 𝔄 := fun s => U H (-s) * -(comm x1 (τ H0 s A)) * U H s with hg'
  have hderiv : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have hfun : g = fun s => NormedSpace.exp (s • -(x0 + x1)) *
        (NormedSpace.exp (s • x0) * A * NormedSpace.exp (s • -x0)) *
          NormedSpace.exp (s • (x0 + x1)) := by
      funext s
      simp only [hg, τ, U, hx, ← hx0, neg_smul, smul_neg]
    rw [hfun]
    have hQ := ((hasDerivAt_exp_smul' x0 s).mul_const A).mul (hasDerivAt_exp_smul (-x0) s)
    have hF := ((hasDerivAt_exp_smul (-(x0 + x1)) s).mul hQ).mul
      (hasDerivAt_exp_smul' (x0 + x1) s)
    convert hF using 1
    simp only [Pi.mul_apply, hg', comm, τ, U, hx, ← hx0, neg_smul, smul_neg]
    noncomm_ring
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖g' s‖ ≤ M := by
    intro s hs
    rw [hg', norm_conj_unitary (U_mem_unitary hH (-s)) (U_mem_unitary hH s), norm_neg, hx1,
      comm_smul_left, norm_smul, Complex.norm_I, one_mul]
    exact hM s ⟨hs.1, hs.2.le⟩
  have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ => (hderiv s).hasDerivWithinAt) hbound t ⟨ht, le_rfl⟩
  have hg0 : g 0 = A := by simp [hg]
  rw [hg0, sub_zero] at hseg
  -- τ^H_t A - τ⁰_t A = τ^H_t (A - g t)
  have hdiff : τ H t A - τ H0 t A = U H t * (A - g t) * U H (-t) := by
    have e1 : U H t * g t * U H (-t) = τ H0 t A := by
      simp only [hg]
      calc U H t * (U H (-t) * τ H0 t A * U H t) * U H (-t)
          = (U H t * U H (-t)) * τ H0 t A * (U H t * U H (-t)) := by noncomm_ring
        _ = τ H0 t A := by rw [U_mul_U_neg hH]; simp
    rw [← e1, τ]; noncomm_ring
  have hnd : ‖τ H t A - τ H0 t A‖ ≤ M * t := by
    rw [hdiff, norm_conj_unitary (U_mem_unitary hH t) (U_mem_unitary hH (-t)), norm_sub_rev]
    exact hseg
  have hsplit : comm O (τ H t A) = comm O (τ H0 t A) + comm O (τ H t A - τ H0 t A) := by
    rw [comm_sub_right]; abel
  rw [hsplit]
  calc ‖comm O (τ H0 t A) + comm O (τ H t A - τ H0 t A)‖
      ≤ ‖comm O (τ H0 t A)‖ + ‖comm O (τ H t A - τ H0 t A)‖ := norm_add_le _ _
    _ ≤ ‖comm O (τ H0 t A)‖ + 2 * ‖O‖ * ‖τ H t A - τ H0 t A‖ := by
        gcongr; exact norm_comm_le _ _
    _ ≤ _ := by gcongr

end LiebRobinson
