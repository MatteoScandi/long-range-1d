import TwoBody.Final

/-!
# (B40)

`‖[A, τ_t(B)]‖ ≤ C ‖A‖ ‖B‖ min{2, (1+|t|)^{α²/(α-2)} / |x-y|^α}` for two-body interactions with
`‖h_{xy}‖ ≤ J |x-y|^{-α}`, `α > 2`, and single-site `A`, `B` at sites `x ≠ y`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

/-- The constant in (B40). It depends only on `α`, `J`, `J₀`. -/
def vB (J₀ : ℝ) : ℝ := Model.vel J₀

def QcB (α : ℝ) : ℝ :=
  12 ^ α * ((2 + 2 ^ α) * (2 / (α - 1)) + 2 * 2 ^ α * (3 + 1 / (α - 1)))

def ScwB (α J J₀ : ℝ) : ℝ :=
  1 + 2 * (4 * Real.exp 1 * Model.Ccross α J J₀ / Model.vel J₀) * Scale.Ce (α + 3)

def CB40 (α J J₀ : ℝ) : ℝ :=
  2 * Real.exp (20 * (J * 2 ^ (α - 1) * (vB J₀ + 2)) * QcB α * ScwB α J J₀) *
    (4 ^ α * ScwB α J J₀) * max 1 ((vB J₀ + 2) ^ α)

namespace Model

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- The model with `Φ ↦ -Φ` (time reversal). -/
def neg (M : Model 𝔄) : Model 𝔄 where
  ι := M.ι
  fin := M.fin
  Φ := fun i => -M.Φ i
  p := M.p
  q := M.q
  loc := M.loc
  closed := M.closed
  mono := M.mono
  comm := M.comm
  sa := fun i => (M.sa i).neg
  mem := fun i => Subalgebra.neg_mem _ (M.mem i)

lemma min_le_max_mul (K X : ℝ) (hX : 0 ≤ X) : min 1 (K * X) ≤ max 1 K * min 2 X := by
  rcases le_total X 2 with h | h
  · rw [min_eq_right h]
    calc min 1 (K * X) ≤ K * X := min_le_right _ _
      _ ≤ max 1 K * X := mul_le_mul_of_nonneg_right (le_max_right _ _) hX
  · rw [min_eq_left h]
    calc min 1 (K * X) ≤ 1 := min_le_left _ _
      _ ≤ max 1 K * 2 := by nlinarith [le_max_left 1 K]

/-- The bound for an evolving `A`, at nonnegative times, in the stated form. -/
theorem bound_pos (M : Model 𝔄) (α J J₀ : ℝ) (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 < J₀)
    (hJ : M.PairBound α J)
    (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)
    (x y : ℤ) (hxy : x ≠ y) (A B : 𝔄) (hA : A ∈ M.loc (({x} : Finset ℤ) : Set ℤ))
    (hB : B ∈ M.loc (({y} : Finset ℤ) : Set ℤ)) (s : ℝ) (hs : 0 ≤ s) :
    ‖LiebRobinson.comm (τ (∑ i, M.Φ i) s A) B‖ ≤
      CB40 α J J₀ * ‖A‖ * ‖B‖ * min 2 ((1 + s) ^ (α ^ 2 / (α - 2)) / |(x : ℝ) - y| ^ α) := by
  set P : Scale := ⟨α, J, J₀, s, hα, hJ0, hJ₀, hs⟩
  have h := M.fixed_time P hJ hsite x y A B hA hB
  have hr : 0 < |(x : ℝ) - y| := by
    rw [abs_pos, sub_ne_zero]; exact_mod_cast hxy
  have hκ := P.κt_le (M.Nb x)
  have hS := P.Ssum_le (M.Nb x)
  have hF := P.Fd_le |(x : ℝ) - y| hr
  have hQ : P.Qc = QcB α := rfl
  have hSc : P.Scw = ScwB α J J₀ := rfl
  have hv : P.v = vB J₀ := rfl
  rw [hQ, hSc, hv] at hκ
  rw [hSc] at hS
  rw [hv] at hF
  have hS0 := P.Ssum_nonneg (M.Nb x)
  have hFd0 := P.Fd_nonneg |(x : ℝ) - y|
  have hAB : 0 ≤ ‖A‖ * ‖B‖ := by positivity
  set X := (1 + s) ^ (α ^ 2 / (α - 2)) / |(x : ℝ) - y| ^ α
  have hX : 0 ≤ X := by positivity
  have hm := min_le_max_mul ((vB J₀ + 2) ^ α) X hX
  have hFX : P.Fd |(x : ℝ) - y| ≤ max 1 ((vB J₀ + 2) ^ α) * min 2 X := by
    refine le_trans hF (le_trans (le_of_eq ?_) hm)
    simp only [X]; congr 1; ring
  have h4 : (0 : ℝ) ≤ 4 ^ α := by positivity
  have hSc0 : 0 ≤ ScwB α J J₀ := le_trans hS0 hS
  calc ‖LiebRobinson.comm (τ (∑ i, M.Φ i) s A) B‖
      ≤ ‖A‖ * ‖B‖ * (2 * Real.exp (2 * P.κh (M.Nb x) * s) *
          (4 ^ α * P.Ssum (M.Nb x) * P.Fd |(x : ℝ) - y|)) := h
    _ ≤ ‖A‖ * ‖B‖ * (2 * Real.exp (20 * (J * 2 ^ (α - 1) * (vB J₀ + 2)) * QcB α *
          ScwB α J J₀) * (4 ^ α * ScwB α J J₀ *
            (max 1 ((vB J₀ + 2) ^ α) * min 2 X))) := by
        gcongr
    _ = _ := by unfold CB40; ring

/-- **(B40).** Lieb–Robinson bound for two-body power-law interactions in one dimension. -/
theorem lieb_robinson_B40 (M : Model 𝔄) (α J J₀ : ℝ) (hα : 2 < α) (hJ0 : 0 ≤ J)
    (hJ₀ : 0 < J₀) (hJ : M.PairBound α J)
    (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)
    (x y : ℤ) (hxy : x ≠ y) (A B : 𝔄) (hA : A ∈ M.loc (({x} : Finset ℤ) : Set ℤ))
    (hB : B ∈ M.loc (({y} : Finset ℤ) : Set ℤ)) (t : ℝ) :
    ‖LiebRobinson.comm A (τ (∑ i, M.Φ i) t B)‖ ≤
      CB40 α J J₀ * ‖A‖ * ‖B‖ *
        min 2 ((1 + |t|) ^ (α ^ 2 / (α - 2)) / |(x : ℝ) - y| ^ α) := by
  have hH : IsSelfAdjoint (∑ i, M.Φ i) := isSelfAdjoint_sum _ (fun i _ => M.sa i)
  rw [comm_swap hH A B t]
  rcases le_or_gt t 0 with ht | ht
  · rw [abs_of_nonpos ht]
    exact M.bound_pos α J J₀ hα hJ0 hJ₀ hJ hsite x y hxy A B hA hB (-t) (by linarith)
  · rw [abs_of_pos ht]
    have hneg : τ (∑ i, M.Φ i) (-t) A = τ (∑ i, (M.neg).Φ i) t A := by
      have : (∑ i, (M.neg).Φ i) = -(∑ i, M.Φ i) := by
        show ∑ i, -M.Φ i = _
        rw [Finset.sum_neg_distrib]
      rw [this]
      have := τ_neg_H (∑ i, M.Φ i) (-t) A
      rw [neg_neg] at this
      exact this.symm
    rw [hneg]
    have hJn : (M.neg).PairBound α J := by
      intro u w huw
      refine le_trans (le_of_eq ?_) (hJ u w huw)
      show ∑ i ∈ univ.filter (fun i => M.S i = {u, w}), ‖-M.Φ i‖ = _
      simp only [norm_neg]
    have hsiten : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ (M.neg).S i), ‖(M.neg).Φ i‖ ≤ J₀ := by
      intro z
      refine le_trans (le_of_eq ?_) (hsite z)
      show ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖-M.Φ i‖ = _
      simp only [norm_neg]
    exact (M.neg).bound_pos α J J₀ hα hJ0 hJ₀ hJn hsiten x y hxy A B hA hB t ht.le

end Model

end TwoBody
