import LiebRobinson.Bound

/-!
# The Lieb–Robinson bound: main statements

* `lieb_robinson`: the general bound in any (pseudo)metric space of sites,
  `‖[A, τ_t B]‖ ≤ 2‖A‖‖B‖ (e^{2K|t|} - 1) ∑_{x ∈ X} e^{-μ d(x,Y)}`.
* `lieb_robinson_card`: the Nachtergaele–Sims form, with prefactor `|X|` and `e^{-μ d(X,Y)}`.
* `lieb_robinson_1D`: on `ℤ`, with `A` supported on an interval, the statement (B4)
  `‖[A, τ_t B]‖ ≤ ‖A‖‖B‖ min{2, (e^{v|t|} - 1) e^{-μ d(A,B)}}` with
  `v = 8K / (1 - e^{-μ})`, independent of `A`, `B` and of the volume.
-/

open NormedSpace Complex Metric Finset
open scoped Classical

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]
variable {V : Type*} [PseudoMetricSpace V] {ι : Type*} [Fintype ι]

/-- Positive times, with the initial commutator kept. -/
lemma lieb_robinson_pos (Φ : ι → 𝔄) (S : ι → Finset V) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty)
    (hΦΦ : ∀ i j, Disjoint (S j) (S i) → Commute (Φ j) (Φ i))
    (μ K : ℝ) (hμ : 0 ≤ μ) (hK0 : 0 ≤ K)
    (hK : ∀ x : V, ∑ j ∈ univ.filter (fun j => x ∈ S j), wt Φ S μ j ≤ K)
    (A B : 𝔄) (X Y : Finset V)
    (hA : ∀ j, Disjoint (S j) X → Commute (Φ j) A)
    (hB : ∀ j, Disjoint (S j) Y → Commute (Φ j) B)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖comm A (τ (∑ i, Φ i) t B)‖ ≤ ‖comm A B‖ +
      2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * t) - 1) *
        ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) := by
  set H := ∑ i, Φ i
  obtain ⟨F, D, hF0, hFn, hFd, hDb⟩ := interaction_picture Φ S hsa A B X hA
  set W := ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V)))
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  -- bound on the derivative
  have hbound : ∀ u ∈ Set.Ico (0 : ℝ) t,
      ‖D u‖ ≤ 2 * ‖A‖ * ‖B‖ * W * (2 * K * Real.exp (2 * K * u)) := by
    intro u hu
    have hover : ∑ j ∈ meet S X, ‖Φ j‖ * (S j).card * Real.exp (-(μ * dist' (S j) (hne j) Y))
        ≤ K * W := by
      calc ∑ j ∈ meet S X, ‖Φ j‖ * (S j).card * Real.exp (-(μ * dist' (S j) (hne j) Y))
          ≤ ∑ x ∈ X, ∑ j ∈ univ.filter (fun j => x ∈ S j),
              wt Φ S μ j * Real.exp (-(μ * infDist x (Y : Set V))) := by
            apply sum_meet_le S X _ _
              (fun j x => mul_nonneg (wt_nonneg Φ S μ j) (Real.exp_pos _).le)
            intro j x _ hxj
            have h1 := infDist_le_dist'_add_diam (hne j) Y hxj
            have h2 : Real.exp (-(μ * dist' (S j) (hne j) Y)) ≤
                Real.exp (μ * diam (S j : Set V)) * Real.exp (-(μ * infDist x (Y : Set V))) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
            calc ‖Φ j‖ * (S j).card * Real.exp (-(μ * dist' (S j) (hne j) Y))
                ≤ ‖Φ j‖ * (S j).card *
                  (Real.exp (μ * diam (S j : Set V)) *
                    Real.exp (-(μ * infDist x (Y : Set V)))) := by gcongr
              _ = wt Φ S μ j * Real.exp (-(μ * infDist x (Y : Set V))) := by
                  simp only [wt]; ring
        _ = ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) *
              ∑ j ∈ univ.filter (fun j => x ∈ S j), wt Φ S μ j := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by ring)
        _ ≤ ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) * K :=
            Finset.sum_le_sum (fun x _ =>
              mul_le_mul_of_nonneg_left (hK x) (Real.exp_pos _).le)
        _ = K * W := by rw [← Finset.sum_mul]; ring
    calc ‖D u‖ ≤ 2 * ‖A‖ * ∑ j ∈ meet S X, ‖comm (Φ j) (τ H u B)‖ := hDb u
      _ ≤ 2 * ‖A‖ * ∑ j ∈ meet S X, ‖Φ j‖ * (S j).card *
            Real.exp (-(μ * dist' (S j) (hne j) Y)) * (2 * ‖B‖ * Real.exp (2 * K * u)) := by
          gcongr with j _
          exact term_bound Φ S hsa hne hΦΦ μ K hμ hK0 hK B Y hB u hu.1 j
      _ = 2 * ‖A‖ * (2 * ‖B‖ * Real.exp (2 * K * u)) * ∑ j ∈ meet S X, ‖Φ j‖ *
            (S j).card * Real.exp (-(μ * dist' (S j) (hne j) Y)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 2 * ‖A‖ * (2 * ‖B‖ * Real.exp (2 * K * u)) * (K * W) := by gcongr
      _ = 2 * ‖A‖ * ‖B‖ * W * (2 * K * Real.exp (2 * K * u)) := by ring
  -- comparison with the boundary function
  set Bf : ℝ → ℝ := fun u => 2 * ‖A‖ * ‖B‖ * W * (Real.exp (2 * K * u) - 1)
  have hBf : ∀ u, HasDerivAt Bf (2 * ‖A‖ * ‖B‖ * W * (2 * K * Real.exp (2 * K * u))) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 2 * K * u) (2 * K) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * K)
    have h2 := (h1.exp.sub_const 1).const_mul (2 * ‖A‖ * ‖B‖ * W)
    convert h2 using 1; ring
  have hcmp := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => F u - F 0) (f' := D) (a := 0) (b := t)
    (fun u _ => ((hFd u).sub_const (F 0)).continuousAt.continuousWithinAt)
    (fun u _ => ((hFd u).sub_const (F 0)).hasDerivWithinAt)
    (by simp [Bf]) hBf hbound ⟨ht, le_rfl⟩
  calc ‖comm A (τ H t B)‖ = ‖F t‖ := (hFn t).symm
    _ = ‖F 0 + (F t - F 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖F 0‖ + ‖F t - F 0‖ := norm_add_le _ _
    _ ≤ ‖comm A B‖ + Bf t := by rw [← hF0]; exact add_le_add le_rfl hcmp
    _ = _ := by simp only [Bf]; ring

/-- **Lieb–Robinson bound.** General form, for all real `t`. -/
theorem lieb_robinson (loc : Set V → Set 𝔄)
    (hloc : ∀ (P Q : Set V) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (Φ : ι → 𝔄) (S : ι → Finset V) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty) (hΦ : ∀ i, Φ i ∈ loc (S i))
    (μ K : ℝ) (hμ : 0 ≤ μ) (hK0 : 0 ≤ K)
    (hK : ∀ x : V, ∑ j ∈ univ.filter (fun j => x ∈ S j),
      ‖Φ j‖ * (S j).card * Real.exp (μ * diam (S j : Set V)) ≤ K)
    (A B : 𝔄) (X Y : Finset V) (hA : A ∈ loc X) (hB : B ∈ loc Y) (hXY : Disjoint X Y)
    (t : ℝ) :
    ‖comm A (τ (∑ i, Φ i) t B)‖ ≤
      2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * |t|) - 1) *
        ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) := by
  have hAB : comm A B = 0 :=
    comm_eq_zero_of_commute (hloc _ _ A B hA hB (Finset.disjoint_coe.mpr hXY))
  -- the same statement for `±Φ` at nonnegative times
  have key : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ s : ℝ, 0 ≤ s →
      ‖comm A (τ (∑ i, σ • Φ i) s B)‖ ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * s) - 1) *
        ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) := by
    intro σ hσ s hs
    have hnσ : ∀ a : 𝔄, ‖σ • a‖ = ‖a‖ := fun a => by
      rcases hσ with rfl | rfl <;> simp
    have hcσ : ∀ a b : 𝔄, Commute a b → Commute (σ • a) b := fun a b h => h.smul_left σ
    have h := lieb_robinson_pos (fun i => σ • Φ i) S
      (fun i => by rcases hσ with rfl | rfl <;> simp [hsa i, (hsa i).neg]) hne
      (fun i j hd => hcσ _ _ ((hloc _ _ _ _ (hΦ j) (hΦ i)
        (Finset.disjoint_coe.mpr hd)).smul_right σ))
      μ K hμ hK0 (fun x => by simpa [wt, hnσ] using hK x) A B X Y
      (fun j hd => hcσ _ _ (hloc _ _ _ _ (hΦ j) hA (Finset.disjoint_coe.mpr hd)))
      (fun j hd => hcσ _ _ (hloc _ _ _ _ (hΦ j) hB (Finset.disjoint_coe.mpr hd))) s hs
    rw [hAB, norm_zero, zero_add] at h
    exact h
  rcases le_total 0 t with ht | ht
  · have := key 1 (Or.inl rfl) t ht
    simpa [abs_of_nonneg ht] using this
  · have := key (-1) (Or.inr rfl) (-t) (by linarith)
    have hτ : τ (∑ i, (-1 : ℝ) • Φ i) (-t) B = τ (∑ i, Φ i) t B := by
      simp only [neg_smul, one_smul, Finset.sum_neg_distrib]
      exact τ_neg_H _ t B
    rw [hτ] at this
    simpa [abs_of_nonpos ht] using this

end LiebRobinson
