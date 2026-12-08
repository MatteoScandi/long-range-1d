import PowerLaw.Final

/-!
# Norm control for time-dependent commutator equations

If `f' = -i[K(s), f] + g(s)` with every `K(s)` self-adjoint, then `‖f‖` grows at most like
`∫ ‖g‖`. No regularity in `s` is needed for `K`, and no propagator is constructed. At each time
we compare `f` with its conjugation by the frozen unitary `e^{-iδK(s)}`.
-/

open NormedSpace Complex Filter Topology Set

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- Conjugation by the frozen unitary: `c(δ) = e^{-iδK} f e^{iδK}`. -/
lemma hasDerivAt_conj (K F : 𝔄) (x : ℝ) :
    HasDerivAt (fun z : ℝ => U (-K) (z - x) * F * U (-K) (-(z - x)))
      (-(I • (K * F - F * K))) x := by
  have h1 : HasDerivAt (fun z : ℝ => NormedSpace.exp ((z - x) • (I • -K)))
      (NormedSpace.exp ((x - x) • (I • -K)) * (I • -K) * 1) x := by
    have := HasDerivAt.comp_sub_const x x (hasDerivAt_exp_smul (I • -K) (x - x))
    simpa using this
  have h2 : HasDerivAt (fun z : ℝ => NormedSpace.exp ((z - x) • -(I • -K)))
      ((-(I • -K)) * NormedSpace.exp ((x - x) • -(I • -K)) * 1) x := by
    have := HasDerivAt.comp_sub_const x x (hasDerivAt_exp_smul' (-(I • -K)) (x - x))
    simpa using this
  have h := (h1.mul_const F).mul h2
  have e : (fun z : ℝ => U (-K) (z - x) * F * U (-K) (-(z - x))) =
      fun z => NormedSpace.exp ((z - x) • (I • -K)) * F *
        NormedSpace.exp ((z - x) • -(I • -K)) := by
    funext z; simp only [U, neg_smul, smul_neg]
  rw [e]
  convert h using 1
  simp only [sub_self, zero_smul]
  rw [NormedSpace.exp_zero]
  simp only [mul_one, one_mul, smul_neg, neg_neg, mul_neg, neg_mul, smul_mul_assoc,
    mul_smul_comm, smul_sub, neg_sub]
  abel

/-- **Time-dependent norm control.** -/
theorem norm_le_of_commutator_ode (f g K : ℝ → 𝔄) (hK : ∀ s, IsSelfAdjoint (K s))
    (hf : ∀ s, HasDerivAt f (-(I • (K s * f s - f s * K s)) + g s) s)
    (Bf B' : ℝ → ℝ) (hB : ∀ s, HasDerivAt Bf (B' s) s) (t : ℝ) (ht : 0 ≤ t)
    (h0 : ‖f 0‖ ≤ Bf 0) (hg : ∀ s ∈ Ico (0 : ℝ) t, ‖g s‖ ≤ B' s) :
    ‖f t‖ ≤ Bf t := by
  have hcont : ContinuousOn (fun s => ‖f s‖) (Icc 0 t) :=
    fun s _ => (hf s).continuousAt.norm.continuousWithinAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary hcont h0
    (fun s _ => (hB s).continuousAt.continuousWithinAt) (fun s _ => (hB s).hasDerivWithinAt)
    ?_ ⟨ht, le_rfl⟩
  intro x hx r hr
  -- comparison curve c(z) = e^{-i(z-x)K} f(x) e^{i(z-x)K} + (z - x) g(x)
  set c : ℝ → 𝔄 := fun z => U (-(K x)) (z - x) * f x * U (-(K x)) (-(z - x)) + (z - x) • g x
  have hc : HasDerivAt c (-(I • (K x * f x - f x * K x)) + g x) x := by
    have := (hasDerivAt_conj (K x) (f x) x).add
      (((hasDerivAt_id' x).sub_const x).smul_const (g x))
    simp only [one_smul] at this
    exact this
  have hcx : c x = f x := by simp [c]
  -- f - c has derivative zero at x
  have hd : HasDerivAt (fun z => f z - c z) 0 x := by
    have := (hf x).sub hc
    rw [sub_self] at this
    exact this
  have hsa : IsSelfAdjoint (-(K x)) := (hK x).neg
  -- ‖c z‖ ≤ ‖f x‖ + (z - x) ‖g x‖ for z ≥ x
  have hcz : ∀ z, x ≤ z → ‖c z‖ ≤ ‖f x‖ + (z - x) * ‖g x‖ := by
    intro z hz
    calc ‖c z‖ ≤ ‖U (-(K x)) (z - x) * f x * U (-(K x)) (-(z - x))‖ + ‖(z - x) • g x‖ :=
          norm_add_le _ _
      _ = ‖f x‖ + (z - x) * ‖g x‖ := by
          rw [norm_conj_unitary (U_mem_unitary hsa _) (U_mem_unitary hsa _), norm_smul,
            Real.norm_of_nonneg (by linarith)]
  -- slope of ‖f - c‖ tends to 0
  have hε : 0 < r - B' x := by linarith
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ z in 𝓝[>] x, ‖slope (fun z => f z - c z) x z‖ < (r - B' x) / 2 := by
    have h1 : Tendsto (slope (fun z => f z - c z) x) (𝓝[>] x) (𝓝 0) :=
      hslope.mono_left (nhdsWithin_mono _ (fun z hz => ne_of_gt hz))
    have := h1.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have hgx : ‖g x‖ ≤ B' x := hg x hx
  apply Eventually.frequently
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hzx
  have hzx' : 0 < z - x := sub_pos.mpr hzx
  rw [slope_def_field]
  rw [slope_def_module, hcx, sub_self, sub_zero, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr hzx'.le)] at hz
  have hfz : ‖f z - c z‖ < (r - B' x) / 2 * (z - x) := by
    rw [inv_mul_lt_iff₀ hzx'] at hz; linarith
  have : ‖f z‖ - ‖f x‖ < (‖g x‖ + (r - B' x) / 2) * (z - x) := by
    have h1 : ‖f z‖ ≤ ‖c z‖ + ‖f z - c z‖ := by
      have := norm_add_le (c z) (f z - c z); simpa using this
    have h2 := hcz z hzx.le
    nlinarith
  rw [div_lt_iff₀ hzx']
  nlinarith

end LiebRobinson
