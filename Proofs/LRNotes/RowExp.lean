import LRNotes.Common

/-!
# Row 1 of the table: exponentially decaying interactions

The input is the certified (B4) bound `LiebRobinson.lieb_robinson`.
-/

open LiebRobinson Real Set Finset Metric
open scoped ENNReal

noncomputable section

namespace LRNotes

open Depol (nd nd_symm nd_cast)

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {ι : Type*} [Fintype ι]
  (loc : Set ℤ → Set 𝔄)
  (hloc : ∀ (P Q : Set ℤ) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
  (Φ : ι → 𝔄) (S : ι → Finset ℤ) (hsa : ∀ i, IsSelfAdjoint (Φ i))
  (hne : ∀ i, (S i).Nonempty) (hΦ : ∀ i, Φ i ∈ loc (S i))
  (μ K : ℝ) (hμ : 0 < μ) (hK0 : 0 ≤ K)
  (hK : ∀ x : ℤ, ∑ j ∈ univ.filter (fun j => x ∈ S j),
      ‖Φ j‖ * (S j).card * Real.exp (μ * diam (S j : Set ℤ)) ≤ K)

/-- Single-site algebras. -/
def site (loc : Set ℤ → Set 𝔄) (y : ℤ) : Set 𝔄 := loc ((({y} : Finset ℤ)) : Set ℤ)

/-- The constant `c = 4/(1-e^{-μ})` of row 1. -/
def cExp (μ : ℝ) : ℝ := 4 * (1 - exp (-μ))⁻¹

lemma cExp_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ cExp μ := by
  unfold cExp
  have : exp (-μ) < 1 := exp_lt_one_iff.mpr (by linarith)
  have : 0 < 1 - exp (-μ) := by linarith
  positivity

include hloc hsa hne hΦ hμ hK0 hK in
/-- **Row 1, `G(r,t)`.** `G(r,t) ≤ min{2, c (e^{2K|t|} - 1) e^{-μ(r+1)}}`, `c = 4/(1-e^{-μ})`,
uniformly in the finite volume `Λ`. -/
theorem row1_G (D : Depol (site loc)) (Λ : Finset ℤ) (r : ℕ) (t : ℝ) :
    Gsup D (∑ i, Φ i) Λ r t ≤
      ENNReal.ofReal (min 2 (cExp μ * (exp (2 * K * |t|) - 1) * exp (-(μ * (r + 1))))) := by
  have hH : IsSelfAdjoint (∑ i, Φ i) := isSelfAdjoint_sum _ (fun j _ => hsa j)
  have he : 0 ≤ exp (2 * K * |t|) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * K * |t|); linarith
  set Λf : ℕ → ℝ := fun n => 2 * (exp (2 * K * |t|) - 1) * exp (-(μ * n))
  have h := Gsup_le D hH Λ r t Λf (fun n => by positivity)
    (2 * (exp (2 * K * |t|) - 1) * (exp (-(μ * (r + 1))) * (1 - exp (-μ))⁻¹)) ?_ ?_
  · refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold cExp; ring_nf
  · intro x Q hQ y hxy u hu
    have hd : Disjoint ({y} : Finset ℤ) {x} := Finset.disjoint_singleton.mpr (Ne.symm hxy)
    have h := lieb_robinson loc hloc Φ S hsa hne hΦ μ K hμ.le hK0 (fun z => by convert hK z) u Q {y} {x} hu hQ hd t
    rw [Finset.sum_singleton, Finset.coe_singleton, Metric.infDist_singleton, Int.dist_eq,
      ← nd_cast x y] at h
    calc ‖comm u (τ (∑ i, Φ i) t Q)‖ ≤ _ := h
      _ = ‖u‖ * ‖Q‖ * Λf (nd x y) := by simp only [Λf]; ring
  · intro s
    have := exp_tail_sum hμ r s
    calc ∑ n ∈ s, (if r < n then Λf n else 0)
        = 2 * (exp (2 * K * |t|) - 1) * ∑ n ∈ s, (if r < n then exp (-(μ * n)) else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
          split_ifs <;> simp [Λf]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

include hloc hsa hne hΦ hμ hK0 hK in
/-- **Row 1, `Ḡ(r)`.** For any `θ ∈ (0,1]`, `Ḡ(r) ≤ C_θ e^{-θμ r}` with
`C_θ = 2^{1-θ} c^θ e^{-θμ} · ∫ f(t)|t|e^{2Kθ|t|} dt`; this moment is finite when `2Kθ < π/β`.
The notes' rate `μ_β = μπ/(π+βv)` is the choice `θ = π/(π+βv)`, `v = 2K`. -/
theorem row1_Gbar (D : Depol (site loc)) (Λ : Finset ℤ) (f : ℝ → ℝ) (θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (r : ℕ) :
    Gbar f (Gsup D (∑ i, Φ i) Λ) r ≤
      ENNReal.ofReal (2 ^ (1 - θ) * cExp μ ^ θ * exp (-(θ * μ)) * exp (-(θ * μ * r))) *
        moment f (2 * K * θ) := by
  have hc := cExp_nonneg hμ
  have hb : 0 ≤ 2 ^ (1 - θ) * cExp μ ^ θ * exp (-(θ * μ)) * exp (-(θ * μ * r)) := by positivity
  apply Gbar_le _ _ _ _ _ hb
  intro t u hu
  have hu0 : 0 < u := hu.1
  refine le_trans (row1_G loc hloc Φ S hsa hne hΦ μ K hμ hK0 hK D Λ r u) ?_
  apply ENNReal.ofReal_le_ofReal
  set X := cExp μ * (exp (2 * K * |u|) - 1) * exp (-(μ * (r + 1)))
  have he : 0 ≤ exp (2 * K * |u|) - 1 := by
    have := Real.one_le_exp (by positivity : 0 ≤ 2 * K * |u|); linarith
  have hX : 0 ≤ X := by positivity
  have hmin := min_le_rpow 2 X θ (by norm_num) hX hθ0.le hθ1
  have hX' : X ≤ cExp μ * exp (2 * K * |t|) * exp (-(μ * (r + 1))) := by
    simp only [X]
    gcongr
    have h1 : |u| ≤ |t| := by rw [abs_of_pos hu0]; exact hu.2
    have h2 : exp (2 * K * |u|) ≤ exp (2 * K * |t|) := by gcongr
    linarith
  calc min 2 X ≤ 2 ^ (1 - θ) * X ^ θ := hmin
    _ ≤ 2 ^ (1 - θ) * (cExp μ * exp (2 * K * |t|) * exp (-(μ * (r + 1)))) ^ θ := by
        gcongr
    _ = 2 ^ (1 - θ) * cExp μ ^ θ * exp (-(θ * μ)) * exp (-(θ * μ * r)) *
          exp (2 * K * θ * |t|) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
          (by positivity), ← Real.exp_mul, ← Real.exp_mul]
        rw [show 2 * K * θ * |t| = 2 * K * |t| * θ by ring]
        rw [show -(μ * (r + 1)) * θ = -(θ * μ) + -(θ * μ * r) by ring, exp_add]
        ring

include hloc hsa hne hΦ hμ hK0 hK in
/-- **Row 1, `γ(a,n)`.** With `𝓡(ℓ) ≤ c_𝓡 e^{-ξℓ}`: for every `0 ≤ ν' < min(ξ, θμ)`,
`γ(a,n) ≤ C e^{-ν'|a−n|}`, uniformly in `Λ` and in the finite summation sets `X, W`. -/
theorem row1_gamma (D : Depol (site loc)) (Λ : Finset ℤ) (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ)
    (hf : FilterBound β f) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθv : 2 * K * θ < π / β)
    (R : ℕ → ℝ) (cR ξ ν' : ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hR : ∀ ℓ : ℕ, R ℓ ≤ cR * exp (-(ξ * ℓ)))
    (hν' : 0 ≤ ν') (hlt : ν' < min ξ (θ * μ)) (X W : Finset ℤ) (a n : ℤ) :
    gam R (fun ℓ => (Gbar f (Gsup D (∑ i, Φ i) Λ) ℓ).toReal) X W a n ≤
      cR ^ 2 * (2 ^ (1 - θ) * cExp μ ^ θ * exp (-(θ * μ)) * (moment f (2 * K * θ)).toReal) *
        (2 * (1 - exp (-(min ξ (θ * μ) - ν')))⁻¹) ^ 2 * exp (-(ν' * nd a n)) := by
  have hM := moment_lt_top hβ hf hθv
  have hc := cExp_nonneg hμ
  apply gam_exp R _ cR _ ξ (θ * μ) ν' hR0 (fun ℓ => ENNReal.toReal_nonneg) hR _ hν' hlt X W a n
  intro ℓ
  have h := row1_Gbar loc hloc Φ S hsa hne hΦ μ K hμ hK0 hK D Λ f θ hθ0 hθ1 ℓ
  have := toReal_le_of_le (by positivity) hM h
  refine le_trans this (le_of_eq ?_)
  ring

end LRNotes
