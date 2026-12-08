import TwoBody.Decomp

/-!
# Interaction picture with respect to the short-range dynamics

For `H = H₀ + H₁`, set `𝓑(s) = τ⁰_s(τ_{-s} B)`. Then:
* `Bev_deriv`: `𝓑'(s) = -i [τ⁰_s(H₁), 𝓑(s)]`;
* `comm_Bev`: `‖[τ_t A, B]‖ = ‖[τ⁰_t A, 𝓑(t)]‖`;
* `ns_bound` (Nachtergaele–Sims step): if `τ⁰_s(H₁) = ∑_k w_k(s)` with self-adjoint pieces, and
  `O` commutes with the pieces outside a set `meets`, then `‖[O, 𝓑(t)]‖` is controlled by
  `‖[O, B]‖ + ∫ 2‖O‖ ∑_{k ∈ meets} ‖[w_k(s), 𝓑(s)]‖`.
-/

open NormedSpace Complex Metric Finset Real Set
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The interaction-picture evolution of `B`. -/
def Bev (H0 H B : 𝔄) (s : ℝ) : 𝔄 := τ H0 s (τ H (-s) B)

lemma norm_Bev {H0 H : 𝔄} (h0 : IsSelfAdjoint H0) (hH : IsSelfAdjoint H) (B : 𝔄) (s : ℝ) :
    ‖Bev H0 H B s‖ = ‖B‖ := by
  unfold Bev; rw [norm_τ h0, norm_τ hH]

lemma U_eq_exp (H : 𝔄) (s : ℝ) : U H s = NormedSpace.exp (s • (I • H)) := rfl

lemma U_neg_eq_exp (H : 𝔄) (s : ℝ) : U H (-s) = NormedSpace.exp (s • -(I • H)) := U_neg_eq H s

/-- **Derivative of the interaction-picture evolution.** -/
lemma Bev_deriv {H0 H1 : 𝔄} (h0 : IsSelfAdjoint H0) (h1 : IsSelfAdjoint H1) (B : 𝔄)
    (s : ℝ) :
    HasDerivAt (Bev H0 (H0 + H1) B)
      (-(I • (τ H0 s H1 * Bev H0 (H0 + H1) B s - Bev H0 (H0 + H1) B s * τ H0 s H1))) s := by
  set x0 : 𝔄 := I • H0 with hx0
  set x1 : 𝔄 := I • H1 with hx1
  have hx : I • (H0 + H1) = x0 + x1 := by rw [smul_add]
  have hfun : Bev H0 (H0 + H1) B = fun s => NormedSpace.exp (s • x0) *
      (NormedSpace.exp (s • -(x0 + x1)) * B * NormedSpace.exp (s • (x0 + x1))) *
        NormedSpace.exp (s • -x0) := by
    funext s
    simp only [Bev, τ, U, hx, ← hx0, neg_neg, neg_smul, smul_neg]
  have hP := hasDerivAt_exp_smul x0 s
  have hE := hasDerivAt_exp_smul' (-(x0 + x1)) s
  have hEi := hasDerivAt_exp_smul (x0 + x1) s
  have hPi := hasDerivAt_exp_smul' (-x0) s
  have hF := ((hP.mul ((hE.mul_const B).mul hEi)).mul hPi)
  -- inverse relation
  have hinv : NormedSpace.exp (s • -x0) * NormedSpace.exp (s • x0) = 1 := by
    have := U_neg_mul_U h0 s
    simpa only [U, ← hx0, neg_smul, smul_neg] using this
  rw [hfun]
  convert hF using 1
  simp only [Pi.mul_apply]
  set P := NormedSpace.exp (s • x0)
  set Pi := NormedSpace.exp (s • -x0)
  set E := NormedSpace.exp (s • -(x0 + x1))
  set Ei := NormedSpace.exp (s • (x0 + x1))
  have hY : τ H0 s H1 = P * H1 * Pi := by
    simp only [τ, U, P, Pi, ← hx0, neg_smul, smul_neg]
  rw [hY]
  have hx1' : I • (P * H1 * Pi) = P * x1 * Pi := by
    simp only [hx1, mul_smul_comm, smul_mul_assoc]
  calc -(I • (P * H1 * Pi * (P * (E * B * Ei) * Pi) - P * (E * B * Ei) * Pi * (P * H1 * Pi)))
      = -(I • (P * H1 * Pi) * (P * (E * B * Ei) * Pi) -
          P * (E * B * Ei) * Pi * (I • (P * H1 * Pi))) := by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm]
    _ = -(P * x1 * Pi * (P * (E * B * Ei) * Pi) - P * (E * B * Ei) * Pi * (P * x1 * Pi)) := by
        rw [hx1']
    _ = -(P * x1 * (Pi * P) * (E * B * Ei) * Pi - P * (E * B * Ei) * (Pi * P) * x1 * Pi) := by
        noncomm_ring
    _ = -(P * x1 * (E * B * Ei) * Pi - P * (E * B * Ei) * x1 * Pi) := by
        rw [hinv]; noncomm_ring
    _ = _ := by noncomm_ring

/-- **The interaction-picture identity.** -/
lemma comm_Bev {H0 H : 𝔄} (h0 : IsSelfAdjoint H0) (hH : IsSelfAdjoint H) (A B : 𝔄) (t : ℝ) :
    ‖comm (τ H t A) B‖ = ‖comm (τ H0 t A) (Bev H0 H B t)‖ := by
  set C := U H (-t) * B * U H t
  have e1 : comm (τ H t A) B = U H t * comm A C * U H (-t) := by
    simp only [LiebRobinson.comm, τ, C]
    calc U H t * A * U H (-t) * B - B * (U H t * A * U H (-t))
        = U H t * A * U H (-t) * B * (U H t * U H (-t)) -
            (U H t * U H (-t)) * B * (U H t * A * U H (-t)) := by
          rw [U_mul_U_neg hH]; noncomm_ring
      _ = _ := by noncomm_ring
  have e2 : comm (τ H0 t A) (Bev H0 H B t) = U H0 t * comm A C * U H0 (-t) := by
    simp only [LiebRobinson.comm, τ, Bev, C]
    calc U H0 t * A * U H0 (-t) * (U H0 t * (U H (-t) * B * U H (-(-t))) * U H0 (-t)) -
          U H0 t * (U H (-t) * B * U H (-(-t))) * U H0 (-t) * (U H0 t * A * U H0 (-t))
        = U H0 t * A * (U H0 (-t) * U H0 t) * (U H (-t) * B * U H t) * U H0 (-t) -
            U H0 t * (U H (-t) * B * U H t) * (U H0 (-t) * U H0 t) * A * U H0 (-t) := by
          rw [neg_neg]; noncomm_ring
      _ = _ := by rw [U_neg_mul_U h0]; noncomm_ring
  rw [e1, e2, norm_conj_unitary (U_mem_unitary hH t) (U_mem_unitary hH (-t)),
    norm_conj_unitary (U_mem_unitary h0 t) (U_mem_unitary h0 (-t))]

/-- The Jacobi-type identity used in the Nachtergaele–Sims step. -/
lemma ns_identity (O K L Bv : 𝔄) (hOK : O * K = K * O) :
    -(I • (O * ((K + L) * Bv - Bv * (K + L)) - ((K + L) * Bv - Bv * (K + L)) * O)) =
      -(I • (K * (O * Bv - Bv * O) - (O * Bv - Bv * O) * K)) +
        -(I • (O * (L * Bv - Bv * L) - (L * Bv - Bv * L) * O)) := by
  rw [← neg_add, ← smul_add]
  congr 2
  have h : O * K - K * O = 0 := sub_eq_zero.mpr hOK
  calc O * ((K + L) * Bv - Bv * (K + L)) - ((K + L) * Bv - Bv * (K + L)) * O
      = (K * (O * Bv - Bv * O) - (O * Bv - Bv * O) * K +
          (O * (L * Bv - Bv * L) - (L * Bv - Bv * L) * O)) +
          ((O * K - K * O) * Bv - Bv * (O * K - K * O)) := by noncomm_ring
    _ = _ := by rw [h]; simp

/-- **Nachtergaele–Sims step** in the interaction picture. -/
theorem ns_bound {H0 H1 : 𝔄} (h0 : IsSelfAdjoint H0) (h1 : IsSelfAdjoint H1) (B O : 𝔄)
    {κ : Type*} [Fintype κ] (w : κ → ℝ → 𝔄) (hwsa : ∀ k s, IsSelfAdjoint (w k s))
    (hsum : ∀ s, τ H0 s H1 = ∑ k, w k s) (meets : κ → Prop)
    (hcomm : ∀ k s, ¬ meets k → Commute O (w k s))
    (Bf B' : ℝ → ℝ) (hB : ∀ s, HasDerivAt Bf (B' s) s) (t : ℝ) (ht : 0 ≤ t)
    (h0B : ‖comm O B‖ ≤ Bf 0)
    (hg : ∀ s ∈ Ico (0 : ℝ) t,
      2 * ‖O‖ * ∑ k ∈ univ.filter meets, ‖comm (w k s) (Bev H0 (H0 + H1) B s)‖ ≤ B' s) :
    ‖comm O (Bev H0 (H0 + H1) B t)‖ ≤ Bf t := by
  set Bv := Bev H0 (H0 + H1) B
  set K : ℝ → 𝔄 := fun s => ∑ k ∈ univ.filter (fun k => ¬ meets k), w k s
  set L : ℝ → 𝔄 := fun s => ∑ k ∈ univ.filter meets, w k s
  have hYKL : ∀ s, τ H0 s H1 = K s + L s := by
    intro s; rw [hsum s]
    simp only [K, L]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hKsa : ∀ s, IsSelfAdjoint (K s) := fun s => isSelfAdjoint_sum _ (fun k _ => hwsa k s)
  have hOK : ∀ s, O * K s = K s * O := by
    intro s
    exact (Commute.sum_right _ _ _ (fun k hk => hcomm k s (Finset.mem_filter.mp hk).2)).eq
  set g : ℝ → 𝔄 := fun s => -(I • (O * (L s * Bv s - Bv s * L s) - (L s * Bv s - Bv s * L s) * O))
  have hf : ∀ s, HasDerivAt (fun s => comm O (Bv s))
      (-(I • (K s * comm O (Bv s) - comm O (Bv s) * K s)) + g s) s := by
    intro s
    have hd := Bev_deriv h0 h1 B s
    have h := (hd.const_mul O).sub (hd.mul_const O)
    convert h using 1
    · funext y; simp only [LiebRobinson.comm, Pi.sub_apply, Bv]
    rw [hYKL s]
    show _ = O * -(I • ((K s + L s) * Bv s - Bv s * (K s + L s))) -
      -(I • ((K s + L s) * Bv s - Bv s * (K s + L s))) * O
    simp only [LiebRobinson.comm, g]
    rw [← ns_identity O (K s) (L s) (Bv s) (hOK s)]
    simp only [smul_sub, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    abel
  have hf' : ∀ s, HasDerivAt (fun s => comm O (Bv s))
      (-(I • (K s * comm O (Bv s) - comm O (Bv s) * K s)) + g s) s := hf
  refine norm_le_of_commutator_ode (fun s => comm O (Bv s)) g K hKsa hf' Bf B' hB t ht ?_ ?_
  · simp only [Bv, Bev, τ_zero, neg_zero]; exact h0B
  · intro s hs
    refine le_trans ?_ (hg s hs)
    simp only [g]
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    have h1 : ‖O * (L s * Bv s - Bv s * L s) - (L s * Bv s - Bv s * L s) * O‖ ≤
        2 * ‖O‖ * ‖comm (L s) (Bv s)‖ := norm_comm_le O (comm (L s) (Bv s))
    refine le_trans h1 ?_
    gcongr
    simp only [L]
    rw [comm_sum_left]
    exact norm_sum_le _ _

end TwoBody
