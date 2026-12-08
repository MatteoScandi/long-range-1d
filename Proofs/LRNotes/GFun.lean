import LRNotes.Conv

/-!
# `G(r,t)` from a pointwise Lieb–Robinson bound

`G(r,t) = sup_{x, Q ∈ 𝒜_x, ‖Q‖ = 1} ‖τ_t(Q) − 𝔼_{B_r(x)}[τ_t(Q)]‖`, in a finite volume `Λ`.
-/

open LiebRobinson
open scoped ENNReal

noncomputable section

namespace LRNotes

open Depol (nd nd_symm)

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {L : ℤ → Set 𝔄}

/-- `G(r,t)` in the finite volume `Λ`, valued in `[0, ∞]`. -/
def Gsup (D : Depol L) (H : 𝔄) (Λ : Finset ℤ) (r : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (x : ℤ) (Q : 𝔄) (_ : Q ∈ L x) (_ : ‖Q‖ = 1),
    ENNReal.ofReal ‖D.EB Λ x r (τ H t Q) - τ H t Q‖

/-- **From Lieb–Robinson to `G`.** If `‖[u, τ_t Q]‖ ≤ ‖u‖‖Q‖ Λ(d(x,y))` for single-site `u` at
`y ≠ x`, and `Σ_{n > r} Λ(n) ≤ B` over every finite set of distances, then
`G(r,t) ≤ min{2, 2B}` (the factor 2 counts the two sites at each distance). -/
theorem Gsup_le (D : Depol L) {H : 𝔄} (hH : IsSelfAdjoint H) (Λ : Finset ℤ) (r : ℕ) (t : ℝ)
    (Λf : ℕ → ℝ) (hΛ0 : ∀ n, 0 ≤ Λf n) (B : ℝ)
    (hLR : ∀ x Q, Q ∈ L x → ∀ y, x ≠ y → ∀ u ∈ L y,
      ‖comm u (τ H t Q)‖ ≤ ‖u‖ * ‖Q‖ * Λf (nd x y))
    (hB : ∀ s : Finset ℕ, ∑ n ∈ s, (if r < n then Λf n else 0) ≤ B) :
    Gsup D H Λ r t ≤ ENNReal.ofReal (min 2 (2 * B)) := by
  unfold Gsup
  refine iSup_le fun x => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hQ1 => ?_
  apply ENNReal.ofReal_le_ofReal
  apply le_min
  · have := D.seq_sub_le_two (Λ.filter (fun y => r < nd x y)).toList (τ H t Q)
    rw [norm_τ hH, hQ1] at this
    simpa [Depol.EB] using this
  · have h := D.EB_sub_le Λ x r (τ H t Q) (fun y => Λf (nd x y)) (fun y => hΛ0 _) (by
      intro y hy u hu
      have hxy : x ≠ y := by
        intro h; subst h; simp [nd] at hy
      have := hLR x Q hQ y hxy u hu
      rw [hQ1, mul_one] at this
      linarith [mul_comm (Λf (nd x y)) ‖u‖])
    refine le_trans h ?_
    rw [Finset.sum_filter]
    exact sites_le (fun n => if r < n then Λf n else 0) B hB x Λ

end LRNotes
