import LRNotes.Common
import TwoBody

/-!
# Rows 3 and 2 of the table: power-law two-body interactions

The input is the certified (B40) bound `TwoBody.Model.lieb_robinson_B40`. Row 2 (the
`log^{α-1}(e+r)/(1+r)^{α-1}` profile) follows from row 3, since `(1+r)^{1-α} ≤ ψ(r)`.
-/

open LiebRobinson Real Set Finset
open scoped ENNReal

noncomputable section

namespace LRNotes

open Depol (nd nd_symm nd_cast)
open TwoBody

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

lemma CB40_nonneg {α J J₀ : ℝ} (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 < J₀) :
    0 ≤ CB40 α J J₀ := by
  set P : Scale := ⟨α, J, J₀, 0, hα, hJ0, hJ₀, le_rfl⟩
  have hS : 0 ≤ ScwB α J J₀ := le_trans (P.Ssum_nonneg 0) (P.Ssum_le 0)
  unfold CB40
  positivity

/-- Single-site algebras of a two-body model. -/
def msite (M : TwoBody.Model 𝔄) (y : ℤ) : Set 𝔄 := (M.loc ((({y} : Finset ℤ)) : Set ℤ) : Set 𝔄)

/-- The time exponent `p = α²/(α-2)`. -/
def pexp (α : ℝ) : ℝ := α ^ 2 / (α - 2)

/-- The constant `k = 2 C_{B40} 2^α/(α-1)` of row 3. -/
def kPow (α J J₀ : ℝ) : ℝ := 2 * CB40 α J J₀ * 2 ^ α / (α - 1)

variable (M : TwoBody.Model 𝔄) (α J J₀ : ℝ) (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 < J₀)
  (hJ : M.PairBound α J)
  (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 3, `G(r,t)`.** `G(r,t) ≤ min{2, k (1+|t|)^{α²/(α-2)} (1+r)^{1-α}}`, uniformly in `Λ`. -/
theorem row3_G (D : Depol (msite M)) (Λ : Finset ℤ) (r : ℕ) (t : ℝ) :
    Gsup D (∑ i, M.Φ i) Λ r t ≤
      ENNReal.ofReal (min 2 (kPow α J J₀ * (1 + |t|) ^ pexp α * pl (α - 1) r)) := by
  have hH : IsSelfAdjoint (∑ i, M.Φ i) := isSelfAdjoint_sum _ (fun i _ => M.sa i)
  have hC := CB40_nonneg hα hJ0 hJ₀
  set Λf : ℕ → ℝ := fun n => CB40 α J J₀ * (1 + |t|) ^ pexp α * (n : ℝ) ^ (-α)
  have h := Gsup_le D hH Λ r t Λf (fun n => by positivity)
    (CB40 α J J₀ * (1 + |t|) ^ pexp α * (2 ^ α * (pl (α - 1) r / (α - 1)))) ?_ ?_
  · refine le_trans h (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    unfold kPow; congr 1; field_simp
  · intro x Q hQ y hxy u hu
    have h := M.lieb_robinson_B40 α J J₀ hα hJ0 hJ₀ hJ hsite y x (Ne.symm hxy) u Q hu hQ t
    have hr : 0 < |(y : ℝ) - x| := by
      rw [abs_pos, sub_ne_zero]; exact_mod_cast (Ne.symm hxy)
    have hm : min 2 ((1 + |t|) ^ (α ^ 2 / (α - 2)) / |(y : ℝ) - x| ^ α) ≤
        (1 + |t|) ^ pexp α * (nd x y : ℝ) ^ (-α) := by
      rw [nd_cast, Real.rpow_neg hr.le, ← div_eq_mul_inv]
      exact min_le_right _ _
    calc ‖comm u (τ (∑ i, M.Φ i) t Q)‖
        ≤ CB40 α J J₀ * ‖u‖ * ‖Q‖ * min 2 ((1 + |t|) ^ (α ^ 2 / (α - 2)) / |(y : ℝ) - x| ^ α) := h
      _ ≤ CB40 α J J₀ * ‖u‖ * ‖Q‖ * ((1 + |t|) ^ pexp α * (nd x y : ℝ) ^ (-α)) := by
          gcongr
      _ = ‖u‖ * ‖Q‖ * Λf (nd x y) := by simp only [Λf]; ring
  · intro s
    have := pow_tail_sum (by linarith : 1 < α) r s
    calc ∑ n ∈ s, (if r < n then Λf n else 0)
        = CB40 α J J₀ * (1 + |t|) ^ pexp α *
            ∑ n ∈ s, (if r < n then (n : ℝ) ^ (-α) else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
          split_ifs <;> simp [Λf]
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- The constant `K_p` with `(1+x)^p ≤ K_p e^{cx}`. -/
def Kp (p c : ℝ) : ℝ := exp (p * Real.log (p / c) + c - p)

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 3, `Ḡ(r)`.** `Ḡ(r) ≤ k K_p (1+r)^{1-α} · ∫ f(t)|t|e^{c|t|} dt`, for any `c > 0`
(finite for `c < π/β`, e.g. `c = π/(2β)`). The time integral only produces a constant. -/
theorem row3_Gbar (D : Depol (msite M)) (Λ : Finset ℤ) (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (r : ℕ) :
    Gbar f (Gsup D (∑ i, M.Φ i) Λ) r ≤
      ENNReal.ofReal (kPow α J J₀ * Kp (pexp α) c * pl (α - 1) r) * moment f c := by
  have hC := CB40_nonneg hα hJ0 hJ₀
  have hk : 0 ≤ kPow α J J₀ := by
    unfold kPow; have : 0 < α - 1 := by linarith
    positivity
  have hp : 0 ≤ pexp α := by unfold pexp; have : 0 < α - 2 := by linarith
                             positivity
  have hb : 0 ≤ kPow α J J₀ * Kp (pexp α) c * pl (α - 1) r := by
    unfold Kp; have := pl_nonneg (α - 1) r; positivity
  apply Gbar_le _ _ _ _ _ hb
  intro t u hu
  have hu0 : 0 < u := hu.1
  refine le_trans (row3_G M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ r u) ?_
  apply ENNReal.ofReal_le_ofReal
  have hpl := pl_nonneg (α - 1) r
  calc min 2 (kPow α J J₀ * (1 + |u|) ^ pexp α * pl (α - 1) r)
      ≤ kPow α J J₀ * (1 + |u|) ^ pexp α * pl (α - 1) r := min_le_right _ _
    _ ≤ kPow α J J₀ * (1 + |t|) ^ pexp α * pl (α - 1) r := by
        have h1 : 1 + |u| ≤ 1 + |t| := by rw [abs_of_pos hu0]; linarith [hu.2]
        have h2 : (1 + |u|) ^ pexp α ≤ (1 + |t|) ^ pexp α :=
          Real.rpow_le_rpow (by positivity) h1 hp
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hk) hpl
    _ ≤ kPow α J J₀ * (Kp (pexp α) c * exp (c * |t|)) * pl (α - 1) r := by
        gcongr; exact one_add_rpow_le_exp _ _ _ hp hc (abs_nonneg t)
    _ = _ := by ring

/-- The constant `C_Ḡ = k K_p · moment` of row 3. -/
def cGbar (f : ℝ → ℝ) (α J J₀ c : ℝ) : ℝ := kPow α J J₀ * Kp (pexp α) c * (moment f c).toReal

include hα hJ0 hJ₀ hJ hsite in
lemma row3_Gbar_real (D : Depol (msite M)) (Λ : Finset ℤ) (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ)
    (hf : FilterBound β f) (c : ℝ) (hc : 0 < c) (hcβ : c < π / β) (ℓ : ℕ) :
    (Gbar f (Gsup D (∑ i, M.Φ i) Λ) ℓ).toReal ≤ cGbar f α J J₀ c * pl (α - 1) ℓ := by
  have hC := CB40_nonneg hα hJ0 hJ₀
  have hb : 0 ≤ kPow α J J₀ * Kp (pexp α) c * pl (α - 1) ℓ := by
    unfold kPow Kp; have := pl_nonneg (α - 1) ℓ; have : 0 < α - 1 := by linarith
    positivity
  have := toReal_le_of_le hb (moment_lt_top hβ hf hcβ)
    (row3_Gbar M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ f c hc ℓ)
  refine le_trans this (le_of_eq ?_)
  unfold cGbar; ring

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 3, `γ(a,n)`.** With `𝓡(ℓ) ≤ c_𝓡 (1+ℓ)^{1-α}`:
`γ(a,n) ≤ C (1+|a−n|)^{1-α}`, uniformly in `Λ` and in the finite summation sets `X, W`. -/
theorem row3_gamma (D : Depol (msite M)) (Λ : Finset ℤ) (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ)
    (hf : FilterBound β f) (c : ℝ) (hc : 0 < c) (hcβ : c < π / β)
    (R : ℕ → ℝ) (cR : ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hR : ∀ ℓ, R ℓ ≤ cR * pl (α - 1) ℓ)
    (X W : Finset ℤ) (a n : ℤ) :
    gam R (fun ℓ => (Gbar f (Gsup D (∑ i, M.Φ i) Λ) ℓ).toReal) X W a n ≤
      cR ^ 2 * cGbar f α J J₀ c * 3 ^ (α - 1) * (3 * (2 * (1 + 1 / (α - 1 - 1))) ^ 2) *
        pl (α - 1) (nd a n) :=
  gam_pl R _ (α - 1) cR _ (by linarith) hR0 (fun ℓ => ENNReal.toReal_nonneg) hR
    (row3_Gbar_real M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ β hβ f hf c hc hcβ) X W a n

/-! ### Row 2: the logarithmic profile -/

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 2, `G(r,t)`.** -/
theorem row2_G (D : Depol (msite M)) (Λ : Finset ℤ) (r : ℕ) (t : ℝ) :
    Gsup D (∑ i, M.Φ i) Λ r t ≤
      ENNReal.ofReal (min 2 (kPow α J J₀ * (1 + |t|) ^ pexp α * psi α r)) := by
  refine le_trans (row3_G M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ r t) (ENNReal.ofReal_le_ofReal ?_)
  have hC := CB40_nonneg hα hJ0 hJ₀
  have hk : 0 ≤ kPow α J J₀ := by
    unfold kPow; have : 0 < α - 1 := by linarith
    positivity
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (pl_le_psi (α := α) (by linarith) r)
    (by positivity))

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 2, `Ḡ(r)`.** -/
theorem row2_Gbar (D : Depol (msite M)) (Λ : Finset ℤ) (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (r : ℕ) :
    Gbar f (Gsup D (∑ i, M.Φ i) Λ) r ≤
      ENNReal.ofReal (kPow α J J₀ * Kp (pexp α) c * psi α r) * moment f c := by
  refine le_trans (row3_Gbar M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ f c hc r) ?_
  have hC := CB40_nonneg hα hJ0 hJ₀
  have hk : 0 ≤ kPow α J J₀ := by
    unfold kPow; have : 0 < α - 1 := by linarith
    positivity
  have : 0 ≤ Kp (pexp α) c := by unfold Kp; positivity
  gcongr
  exact pl_le_psi (α := α) (by linarith) r

include hα hJ0 hJ₀ hJ hsite in
/-- **Row 2, `γ(a,n)`.** -/
theorem row2_gamma (D : Depol (msite M)) (Λ : Finset ℤ) (β : ℝ) (hβ : 0 < β) (f : ℝ → ℝ)
    (hf : FilterBound β f) (c : ℝ) (hc : 0 < c) (hcβ : c < π / β)
    (R : ℕ → ℝ) (cR : ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hR : ∀ ℓ, R ℓ ≤ cR * pl (α - 1) ℓ)
    (X W : Finset ℤ) (a n : ℤ) :
    gam R (fun ℓ => (Gbar f (Gsup D (∑ i, M.Φ i) Λ) ℓ).toReal) X W a n ≤
      cR ^ 2 * cGbar f α J J₀ c * 3 ^ (α - 1) * (3 * (2 * (1 + 1 / (α - 1 - 1))) ^ 2) *
        psi α (nd a n) := by
  refine le_trans (row3_gamma M α J J₀ hα hJ0 hJ₀ hJ hsite D Λ β hβ f hf c hc hcβ R cR hR0 hR
    X W a n) ?_
  have hC := CB40_nonneg hα hJ0 hJ₀
  have hK : 0 ≤ cR ^ 2 * cGbar f α J J₀ c * 3 ^ (α - 1) * (3 * (2 * (1 + 1 / (α - 1 - 1))) ^ 2) := by
    have : 0 ≤ cGbar f α J J₀ c := by
      unfold cGbar kPow Kp; have : 0 < α - 1 := by linarith
      positivity
    have : 0 < α - 1 - 1 := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (pl_le_psi (α := α) (by linarith) _) hK

end LRNotes
