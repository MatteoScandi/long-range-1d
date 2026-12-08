import QTO.Admissible
import Mathlib.Analysis.ODE.Gronwall

/-!
# Time-ordered exponentials (QBPprop, item 1 and the Duhamel estimates)

A *flow* with generator `g : ℝ → 𝔄` is a pair `(Φ, Φ̃)` with

  `Φ(0) = Φ̃(0) = 𝟙`,   `Φ' = g Φ`,   `Φ̃' = −Φ̃ g`,

i.e. `Φ(τ) = 𝒯 exp ∫_0^τ g` and `Φ̃(τ)` its inverse. (The QBP operator is the flow with
`g = −(β/2) φ_{(n,a)}`; existence of the flows is classical linear ODE theory and is part of the
external QBP input.) If `‖g‖ ≤ G`:

* `‖Φ(τ)‖, ‖Φ̃(τ)‖ ≤ e^{Gτ}` (Grönwall), `Φ̃(τ) Φ(τ) = 𝟙`, hence `Φ(1)` is a dressing operator with
  `K = e^G` (QBPprop, item 1);
* two flows with `‖g₁ − g₂‖ ≤ δ` satisfy `‖Φ₁(1) − Φ₂(1)‖ ≤ δ e^{2G}` (Duhamel; items 2–3).
-/

open Set Filter Topology Real

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- A flow with generator `g` and its inverse flow. -/
structure Flow (g : ℝ → 𝔄) where
  Φ : ℝ → 𝔄
  Φi : ℝ → 𝔄
  Φ_zero : Φ 0 = 1
  Φi_zero : Φi 0 = 1
  dΦ : ∀ t, HasDerivAt Φ (g t * Φ t) t
  dΦi : ∀ t, HasDerivAt Φi (-(Φi t * g t)) t

lemma exp_sub_one_le_mul_exp (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := add_one_le_exp (-x)
  have h2 : (1 - x) * exp x ≤ 1 := by
    calc (1 - x) * exp x = (-x + 1) * exp x := by ring
      _ ≤ exp (-x) * exp x := mul_le_mul_of_nonneg_right h (exp_pos x).le
      _ = 1 := by rw [← exp_add]; simp
  nlinarith

lemma gronwallBound_zero_le {G ε t : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε) (_ht : 0 ≤ t) :
    gronwallBound 0 G ε t ≤ ε * t * exp (G * t) := by
  rcases eq_or_lt_of_le hG with h | h
  · subst h; rw [gronwallBound_K0]; simp
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    have := exp_sub_one_le_mul_exp (G * t)
    rw [div_mul_eq_mul_div, div_le_iff₀ h]
    nlinarith [exp_pos (G * t)]

namespace Flow

variable {g : ℝ → 𝔄} (F : Flow g) {G : ℝ}

lemma cont : Continuous F.Φ := continuous_iff_continuousAt.mpr fun t => (F.dΦ t).continuousAt
lemma conti : Continuous F.Φi := continuous_iff_continuousAt.mpr fun t => (F.dΦi t).continuousAt

/-- Grönwall bound for the flow. -/
lemma norm_le (hg : ∀ t, ‖g t‖ ≤ G) {t : ℝ} (ht : 0 ≤ t) : ‖F.Φ t‖ ≤ exp (G * t) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := F.Φ) (f' := fun s => g s * F.Φ s)
    (δ := 1) (K := G) (ε := 0) (a := 0) (b := t) F.cont.continuousOn
    (fun s _ => (F.dΦ s).hasDerivWithinAt) (by rw [F.Φ_zero, norm_one])
    (fun s _ => by rw [add_zero]; exact le_trans (norm_mul_le _ _) (by gcongr; exact hg s))
    t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, one_mul, sub_zero] at this

lemma norm_le_inv (hg : ∀ t, ‖g t‖ ≤ G) {t : ℝ} (ht : 0 ≤ t) : ‖F.Φi t‖ ≤ exp (G * t) := by
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := F.Φi) (f' := fun s => -(F.Φi s * g s))
    (δ := 1) (K := G) (ε := 0) (a := 0) (b := t) F.conti.continuousOn
    (fun s _ => (F.dΦi s).hasDerivWithinAt) (by rw [F.Φi_zero, norm_one])
    (fun s _ => by
      rw [add_zero, norm_neg, mul_comm G]
      exact le_trans (norm_mul_le _ _) (by gcongr; exact hg s))
    t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, one_mul, sub_zero] at this

/-- `Φ̃(t) Φ(t) = 𝟙`. -/
lemma inv_mul (t : ℝ) : F.Φi t * F.Φ t = 1 := by
  have hd : ∀ s, HasDerivAt (fun s => F.Φi s * F.Φ s) 0 s := by
    intro s
    have := (F.dΦi s).mul (F.dΦ s)
    convert this using 1
    noncomm_ring
  have hc : ∀ s, F.Φi s * F.Φ s = F.Φi 0 * F.Φ 0 := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  rw [hc t, F.Φi_zero, F.Φ_zero, one_mul]

/-- **QBPprop, item 1.** `Φ(1)` is a dressing operator with `K = e^G`. -/
theorem dress (hg : ∀ t, ‖g t‖ ≤ G) : Dress (exp G) (F.Φ 1) := by
  have h1 := F.norm_le hg zero_le_one
  have h2 := F.norm_le_inv hg zero_le_one
  rw [mul_one] at h1 h2
  refine ⟨h1, ?_⟩
  -- `𝟙 = Φ^⋆ (Φ̃^⋆ Φ̃) Φ ≤ ‖Φ̃‖² Φ^⋆ Φ`
  set Φ := F.Φ 1
  set Ψ := F.Φi 1
  have e : star Φ * (star Ψ * Ψ) * Φ = 1 := by
    have := F.inv_mul 1
    calc star Φ * (star Ψ * Ψ) * Φ = star (Ψ * Φ) * (Ψ * Φ) := by rw [star_mul]; noncomm_ring
      _ = 1 := by rw [this, star_one, one_mul]
  have hle : star Ψ * Ψ ≤ sc (‖Ψ‖ ^ 2) := by
    have := CStarAlgebra.star_mul_le_algebraMap_norm_sq Ψ
    exact this
  have h3 := conj_le hle Φ
  rw [e, conj_sc_eq] at h3
  have hpos : 0 < exp G := exp_pos G
  have hΨ : ‖Ψ‖ ^ 2 ≤ exp G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (1 : 𝔄) ≤ exp G ^ 2 • (star Φ * Φ) :=
    le_trans h3 (smul_le_smul_of_nonneg_right hΨ (star_mul_self_nonneg Φ))
  have h5 := smul_mono h4 (inv_nonneg.mpr (pow_pos hpos 2).le)
  rwa [smul_smul, inv_mul_cancel₀ (pow_pos hpos 2).ne', one_smul, ← sc_one, smul_sc, mul_one]
    at h5

/-- **Duhamel estimate.** Two flows whose generators differ by at most `δ` (both bounded by `G`)
satisfy `‖Φ₁(1) − Φ₂(1)‖ ≤ δ e^{2G}`. -/
theorem norm_sub_le {g₂ : ℝ → 𝔄} (F₂ : Flow g₂) (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G)
    (hg₂ : ∀ t, ‖g₂ t‖ ≤ G) {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ t, ‖g t - g₂ t‖ ≤ δ) :
    ‖F.Φ 1 - F₂.Φ 1‖ ≤ δ * exp (2 * G) := by
  have hlip : ∀ t, LipschitzWith ⟨G, hG⟩ (fun X : 𝔄 => g t * X) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun X Y => ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact le_trans (norm_mul_le _ _) (by gcongr; exact hg t)
  have h := dist_le_of_approx_trajectories_ODE (v := fun t X => g t * X) (K := ⟨G, hG⟩)
    (f := F.Φ) (f' := fun t => g t * F.Φ t) (g := F₂.Φ) (g' := fun t => g₂ t * F₂.Φ t)
    (a := 0) (b := 1) (εf := 0) (εg := δ * exp G) (δ := 0) hlip F.cont.continuousOn
    (fun t _ => (F.dΦ t).hasDerivWithinAt) (fun t _ => by simp)
    F₂.cont.continuousOn (fun t _ => (F₂.dΦ t).hasDerivWithinAt)
    (fun t ht => by
      rw [dist_eq_norm, ← sub_mul]
      refine le_trans (norm_mul_le _ _) ?_
      have h1 := F₂.norm_le hg₂ ht.1
      have h2 : exp (G * t) ≤ exp G := exp_le_exp.mpr (by nlinarith [ht.2.le])
      rw [norm_sub_rev]
      exact mul_le_mul (hd t) (le_trans h1 h2) (norm_nonneg _) hδ)
    (by rw [F.Φ_zero, F₂.Φ_zero, dist_self]) 1 ⟨zero_le_one, le_rfl⟩
  rw [dist_eq_norm, zero_add, sub_zero] at h
  refine le_trans h (le_trans (gronwallBound_zero_le hG (by positivity) zero_le_one) ?_)
  show δ * exp G * 1 * exp (G * 1) ≤ δ * exp (2 * G)
  rw [mul_one, mul_one, mul_assoc, ← exp_add, two_mul]

end Flow

end QTO
