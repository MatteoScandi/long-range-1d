import QTO.Sqrt

/-!
# Positive `⋆`-preserving linear maps

`PMap 𝔄` collects the maps used throughout: conditional expectations, slice maps, conjugations
`X ↦ c^⋆ X c`, and their composites. For self-adjoint `Q`, `‖f Q‖ ≤ ‖f 𝟙‖ ‖Q‖` (an order-theoretic
form of the Russo–Dye bound); for general `Q` we get the factor `2`.
-/

open CFC

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-- Positive, `⋆`-preserving, `ℂ`-linear self-maps. -/
structure PMap (𝔄 : Type*) [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] where
  toLin : 𝔄 →ₗ[ℂ] 𝔄
  map_star' : ∀ X, toLin (star X) = star (toLin X)
  map_nonneg' : ∀ X, 0 ≤ X → 0 ≤ toLin X

namespace PMap

instance : CoeFun (PMap 𝔄) (fun _ => 𝔄 → 𝔄) := ⟨fun f => f.toLin⟩

variable (f g : PMap 𝔄)

@[simp] lemma map_add (X Y : 𝔄) : f (X + Y) = f X + f Y := f.toLin.map_add X Y
@[simp] lemma map_sub (X Y : 𝔄) : f (X - Y) = f X - f Y := f.toLin.map_sub X Y
@[simp] lemma map_neg (X : 𝔄) : f (-X) = - f X := f.toLin.map_neg X
@[simp] lemma map_zero : f 0 = 0 := f.toLin.map_zero
lemma map_smul (c : ℂ) (X : 𝔄) : f (c • X) = c • f X := f.toLin.map_smul c X
lemma map_smul_real (r : ℝ) (X : 𝔄) : f (r • X) = r • f X := f.toLin.map_smul_of_tower r X
lemma map_star (X : 𝔄) : f (star X) = star (f X) := f.map_star' X
lemma map_nonneg {X : 𝔄} (h : 0 ≤ X) : 0 ≤ f X := f.map_nonneg' X h

lemma map_sum {ι : Type*} (s : Finset ι) (X : ι → 𝔄) : f (∑ i ∈ s, X i) = ∑ i ∈ s, f (X i) :=
  _root_.map_sum f.toLin X s

lemma mono {X Y : 𝔄} (h : X ≤ Y) : f X ≤ f Y := by
  rw [← sub_nonneg] at h ⊢; rw [← map_sub]; exact f.map_nonneg h

lemma sa {X : 𝔄} (h : IsSelfAdjoint X) : IsSelfAdjoint (f X) := by
  rw [IsSelfAdjoint, ← map_star, h.star_eq]

lemma map_sc (r : ℝ) : f (sc r) = r • f 1 := by
  rw [sc_eq_smul, map_smul_real]

/-- `a ≤ Q ≤ b` gives `a f(𝟙) ≤ f(Q) ≤ b f(𝟙)`. -/
lemma le_of_le_sc {Q : 𝔄} {b : ℝ} (h : Q ≤ sc b) : f Q ≤ b • f 1 := by
  rw [← map_sc]; exact f.mono h

lemma ge_of_sc_le {Q : 𝔄} {a : ℝ} (h : sc a ≤ Q) : a • f 1 ≤ f Q := by
  rw [← map_sc]; exact f.mono h

lemma one_nonneg : 0 ≤ f 1 := f.map_nonneg zero_le_one

/-- Norm bound on self-adjoint elements. -/
lemma norm_le_sa {Q : 𝔄} (hQ : IsSelfAdjoint Q) : ‖f Q‖ ≤ ‖f 1‖ * ‖Q‖ := by
  have h1 := f.le_of_le_sc (le_sc_norm hQ)
  have h2 := f.ge_of_sc_le (sc_neg_norm_le hQ)
  have hf1 := le_sc_norm f.one_nonneg.isSelfAdjoint
  apply norm_le_of_abs_le (f.sa hQ) (by positivity)
  · calc sc (-(‖f 1‖ * ‖Q‖)) = (-‖Q‖) • sc ‖f 1‖ := by
          rw [sc_eq_smul, sc_eq_smul, smul_smul]; ring_nf
      _ ≤ (-‖Q‖) • f 1 := by
          rw [← sub_nonneg, ← smul_sub, show -‖Q‖ • (f 1 - sc ‖f 1‖) = ‖Q‖ • (sc ‖f 1‖ - f 1) by
            rw [smul_sub, smul_sub, neg_smul, neg_smul]; abel]
          exact smul_nonneg (norm_nonneg _) (sub_nonneg.mpr hf1)
      _ ≤ f Q := h2
  · calc f Q ≤ ‖Q‖ • f 1 := h1
      _ ≤ ‖Q‖ • sc ‖f 1‖ := by
          rw [← sub_nonneg, ← smul_sub]; exact smul_nonneg (norm_nonneg _) (sub_nonneg.mpr hf1)
      _ = sc (‖f 1‖ * ‖Q‖) := by rw [sc_eq_smul, sc_eq_smul, smul_smul, mul_comm]

/-- Real and imaginary parts. -/
lemma re_im (Q : 𝔄) : ∃ a b : 𝔄, IsSelfAdjoint a ∧ IsSelfAdjoint b ∧ ‖a‖ ≤ ‖Q‖ ∧ ‖b‖ ≤ ‖Q‖ ∧
    Q = a + Complex.I • b := by
  refine ⟨(2⁻¹ : ℂ) • (Q + star Q), (-(Complex.I / 2)) • (Q - star Q), ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    rw [show star (-(Complex.I / 2)) = Complex.I / 2 by simp [Complex.conj_I, star_div₀]; ring]
    rw [neg_smul, ← smul_neg, neg_sub]
  · rw [norm_smul]
    calc ‖(2⁻¹ : ℂ)‖ * ‖Q + star Q‖ ≤ 2⁻¹ * (‖Q‖ + ‖Q‖) := by
          gcongr
          · simp
          · exact le_trans (norm_add_le _ _) (by rw [norm_star])
      _ = ‖Q‖ := by ring
  · rw [norm_smul]
    calc ‖-(Complex.I / 2)‖ * ‖Q - star Q‖ ≤ 2⁻¹ * (‖Q‖ + ‖Q‖) := by
          gcongr
          · simp
          · exact le_trans (norm_sub_le _ _) (by rw [norm_star])
      _ = ‖Q‖ := by ring
  · rw [smul_smul, smul_add, smul_sub]
    rw [show Complex.I * -(Complex.I / 2) = (2⁻¹ : ℂ) by
      rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring]
    module

/-- Norm bound on all elements (factor `2`). -/
lemma norm_le (Q : 𝔄) : ‖f Q‖ ≤ 2 * ‖f 1‖ * ‖Q‖ := by
  obtain ⟨a, b, ha, hb, hna, hnb, rfl⟩ := re_im Q
  rw [map_add, map_smul]
  calc ‖f a + Complex.I • f b‖ ≤ ‖f a‖ + ‖f b‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_smul]; simp
    _ ≤ ‖f 1‖ * ‖a + Complex.I • b‖ + ‖f 1‖ * ‖a + Complex.I • b‖ := by
        gcongr
        · exact le_trans (f.norm_le_sa ha) (by gcongr)
        · exact le_trans (f.norm_le_sa hb) (by gcongr)
    _ = 2 * ‖f 1‖ * ‖a + Complex.I • b‖ := by ring

/-! ### Constructions -/

/-- Composition. -/
def comp : PMap 𝔄 where
  toLin := f.toLin ∘ₗ g.toLin
  map_star' X := by simp only [LinearMap.coe_comp, Function.comp_apply]; rw [g.map_star', f.map_star']
  map_nonneg' X h := f.map_nonneg' _ (g.map_nonneg' X h)

@[simp] lemma comp_apply (X : 𝔄) : f.comp g X = f (g X) := rfl

/-- Conjugation `X ↦ c^⋆ X c`. -/
def conj (c : 𝔄) : PMap 𝔄 where
  toLin := (LinearMap.mulRight ℂ c) ∘ₗ (LinearMap.mulLeft ℂ (star c))
  map_star' X := by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, star_mul, star_star, mul_assoc]
  map_nonneg' X h := by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    exact conj_nonneg h c

@[simp] lemma conj_apply (c X : 𝔄) : conj c X = star c * X * c := rfl

/-- Nonnegative real multiple. -/
def smul (r : ℝ) (hr : 0 ≤ r) : PMap 𝔄 where
  toLin := r • f.toLin
  map_star' X := by simp [f.map_star', star_smul]
  map_nonneg' X h := by simp only [LinearMap.smul_apply]; exact smul_nonneg hr (f.map_nonneg h)

@[simp] lemma smul_apply (r : ℝ) (hr : 0 ≤ r) (X : 𝔄) : f.smul r hr X = r • f X := rfl

/-- The identity. -/
def id : PMap 𝔄 where
  toLin := LinearMap.id
  map_star' _ := rfl
  map_nonneg' _ h := h

@[simp] lemma id_apply (X : 𝔄) : (id : PMap 𝔄) X = X := rfl

/-- `n`-fold iterate. -/
def pow : ℕ → PMap 𝔄
  | 0 => id
  | n + 1 => f.comp (pow n)

end PMap

/-! ### Oscillation calculus -/

variable [Nontrivial 𝔄]

lemma osc_add_le {X Y : 𝔄} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    osc (X + Y) ≤ osc X + osc Y := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a, h1, h2⟩ := exists_osc_lt hX (by linarith : 0 < ε / 3)
  obtain ⟨b, h3, h4⟩ := exists_osc_lt hY (by linarith : 0 < ε / 3)
  have := osc_le (Q := X + Y) (a := a + b) (b := (a + osc X + ε / 3) + (b + osc Y + ε / 3))
    (by rw [sc_add]; exact add_le_add h1 h3) (by rw [sc_add]; exact add_le_add h2 h4)
  linarith

lemma osc_le_of_norm {X : 𝔄} (hX : IsSelfAdjoint X) : osc X ≤ 2 * ‖X‖ := osc_le_two_norm hX

lemma osc_sub_le {X Y : 𝔄} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    osc X ≤ osc Y + 2 * ‖X - Y‖ := by
  have := osc_add_le hY (hX.sub hY)
  rw [add_sub_cancel] at this
  linarith [osc_le_two_norm (hX.sub hY)]

namespace PMap

variable (f : PMap 𝔄)

/-- Unital positive maps contract the oscillation. -/
lemma osc_le_of_unital (h1 : f 1 = 1) {Q : 𝔄} (hQ : IsSelfAdjoint Q) : osc (f Q) ≤ osc Q := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨a, ha1, ha2⟩ := exists_osc_lt hQ (half_pos hε)
  have e1 := f.ge_of_sc_le ha1
  have e2 := f.le_of_le_sc ha2
  rw [h1, ← sc_eq_smul] at e1 e2
  have := osc_le e1 e2
  linarith

lemma norm_le_of_unital (h1 : f 1 = 1) {Q : 𝔄} (hQ : IsSelfAdjoint Q) : ‖f Q‖ ≤ ‖Q‖ := by
  have := f.norm_le_sa hQ
  rw [h1] at this
  exact le_trans this (by nlinarith [norm_one_le_one (𝔄 := 𝔄), norm_nonneg Q])

/-- Unital positive maps preserve the bounds `a ≤ Q ≤ b`. -/
lemma sc_le_of_unital (h1 : f 1 = 1) {Q : 𝔄} {a : ℝ} (h : sc a ≤ Q) : sc a ≤ f Q := by
  have := f.ge_of_sc_le h; rwa [h1, ← sc_eq_smul] at this

lemma le_sc_of_unital (h1 : f 1 = 1) {Q : 𝔄} {b : ℝ} (h : Q ≤ sc b) : f Q ≤ sc b := by
  have := f.le_of_le_sc h; rwa [h1, ← sc_eq_smul] at this

end PMap

end QTO
