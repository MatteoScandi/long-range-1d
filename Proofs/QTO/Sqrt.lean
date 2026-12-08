import QTO.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Square roots and inverse square roots of operators bounded below

For `a ≥ κ > 0` we write `rt a = a^{1/2}` and `irt a = a^{-1/2}`, both defined by the real
continuous functional calculus. The key estimate is

  `‖a^{1/2} − b^{1/2}‖ ≤ ‖a − b‖ / (2√κ)`  for `a, b ≥ κ`,

proved from the operator monotonicity of the square root (Löwner–Heinz, in Mathlib), instead of the
integral representation used in the notes.
-/

open CFC

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-- `a^{1/2}`. -/
def rt (a : 𝔄) : 𝔄 := cfc Real.sqrt a

/-- `a^{-1/2}`. -/
def irt (a : 𝔄) : 𝔄 := cfc (fun x => (Real.sqrt x)⁻¹) a

/-- `a` is bounded below by `κ > 0`. -/
structure LB (κ : ℝ) (a : 𝔄) : Prop where
  pos : 0 < κ
  sa : IsSelfAdjoint a
  le : sc κ ≤ a

namespace LB

variable {κ : ℝ} {a : 𝔄}

lemma nonneg (h : LB κ a) : 0 ≤ a := le_trans (sc_nonneg h.pos.le) h.le

lemma spec (h : LB κ a) : ∀ x ∈ spectrum ℝ a, κ ≤ x :=
  (algebraMap_le_iff_le_spectrum (a := a) h.sa).mp h.le

lemma spec_pos (h : LB κ a) : ∀ x ∈ spectrum ℝ a, 0 < x :=
  fun x hx => lt_of_lt_of_le h.pos (h.spec x hx)

lemma mono {κ' : ℝ} (h : LB κ a) (h' : 0 < κ') (hk : κ' ≤ κ) : LB κ' a :=
  ⟨h', h.sa, le_trans (sc_le_sc hk) h.le⟩

end LB

lemma rt_eq_sqrt {a : 𝔄} (ha : 0 ≤ a) : rt a = CFC.sqrt a := by
  rw [sqrt_eq_real_sqrt a ha, rt, cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := by simp)]

lemma rt_nonneg (a : 𝔄) : 0 ≤ rt a := cfc_nonneg (fun x _ => Real.sqrt_nonneg x)

lemma rt_sa (a : 𝔄) : IsSelfAdjoint (rt a) := (rt_nonneg a).isSelfAdjoint

lemma irt_sa (a : 𝔄) : IsSelfAdjoint (irt a) := cfc_predicate _ a

lemma rt_mul_rt {a : 𝔄} (ha : 0 ≤ a) : rt a * rt a = a := by
  rw [rt_eq_sqrt ha]; exact sqrt_mul_sqrt_self a ha

variable {κ : ℝ} {a b : 𝔄}

lemma irt_cont (h : LB κ a) : ContinuousOn (fun x => (Real.sqrt x)⁻¹) (spectrum ℝ a) :=
  ContinuousOn.inv₀ (Real.continuous_sqrt.continuousOn)
    (fun x hx => (Real.sqrt_pos.mpr (h.spec_pos x hx)).ne')

lemma irt_nonneg (h : LB κ a) : 0 ≤ irt a :=
  cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))

lemma irt_mul_rt (h : LB κ a) : irt a * rt a = 1 := by
  unfold irt rt
  rw [← cfc_mul _ _ a (by
      exact ContinuousOn.inv₀ (Real.continuous_sqrt.continuousOn)
        (fun x hx => (Real.sqrt_pos.mpr (h.spec_pos x hx)).ne'))]
  rw [← cfc_one ℝ a h.sa]
  apply cfc_congr
  intro x hx
  have := Real.sqrt_pos.mpr (h.spec_pos x hx)
  simp [inv_mul_cancel₀ this.ne']

lemma rt_mul_irt (h : LB κ a) : rt a * irt a = 1 := by
  unfold irt rt
  rw [← cfc_mul _ _ a Real.continuous_sqrt.continuousOn (by
      exact ContinuousOn.inv₀ (Real.continuous_sqrt.continuousOn)
        (fun x hx => (Real.sqrt_pos.mpr (h.spec_pos x hx)).ne'))]
  rw [← cfc_one ℝ a h.sa]
  apply cfc_congr
  intro x hx
  have := Real.sqrt_pos.mpr (h.spec_pos x hx)
  simp [mul_inv_cancel₀ this.ne']

lemma irt_mul_self_mul_irt (h : LB κ a) : irt a * a * irt a = 1 := by
  have e := rt_mul_rt h.nonneg
  calc irt a * a * irt a = irt a * (rt a * rt a) * irt a := by rw [e]
    _ = 1 := by
      rw [show irt a * (rt a * rt a) * irt a = (irt a * rt a) * (rt a * irt a) by noncomm_ring,
        irt_mul_rt h, rt_mul_irt h, one_mul]

/-- `a^{-1/2} ≤ κ^{-1/2}`. -/
lemma irt_le (h : LB κ a) : irt a ≤ sc (Real.sqrt κ)⁻¹ := by
  unfold irt
  apply cfc_le_algebraMap _ _ a _ (hf := irt_cont h) (ha := h.sa)
  intro x hx
  exact inv_anti₀ (Real.sqrt_pos.mpr h.pos) (Real.sqrt_le_sqrt (h.spec x hx))

lemma norm_irt_le (h : LB κ a) : ‖irt a‖ ≤ (Real.sqrt κ)⁻¹ := by
  have h1 := norm_mono (irt_nonneg h) (irt_le h)
  refine le_trans h1 (le_trans (norm_sc_le _) ?_)
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg κ))]

/-- If `a ≤ M`, then `a^{1/2} ≤ √M`. -/
lemma rt_le_of_le {M : ℝ} (ha : 0 ≤ a) (hM : a ≤ sc M) (hM0 : 0 ≤ M) :
    rt a ≤ sc (Real.sqrt M) := by
  unfold rt
  apply cfc_le_algebraMap _ _ a _ (ha := ha.isSelfAdjoint)
  intro x hx
  exact Real.sqrt_le_sqrt ((le_algebraMap_iff_spectrum_le (a := a) ha.isSelfAdjoint).mp hM x hx)

lemma norm_rt_le {M : ℝ} (ha : 0 ≤ a) (hM : a ≤ sc M) (hM0 : 0 ≤ M) :
    ‖rt a‖ ≤ Real.sqrt M := by
  refine le_trans (norm_mono (rt_nonneg a) (rt_le_of_le ha hM hM0)) (le_trans (norm_sc_le _) ?_)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `a^{1/2} ≥ √κ`. -/
lemma le_rt (h : LB κ a) : sc (Real.sqrt κ) ≤ rt a := by
  unfold rt
  apply algebraMap_le_cfc _ _ a _ (ha := h.sa)
  intro x hx
  exact Real.sqrt_le_sqrt (h.spec x hx)

/-- `a^{-1/2} ≥ M^{-1/2}` when `a ≤ M`. -/
lemma le_irt (h : LB κ a) {M : ℝ} (hM : a ≤ sc M) : sc (Real.sqrt M)⁻¹ ≤ irt a := by
  unfold irt
  apply algebraMap_le_cfc _ _ a _ (hf := irt_cont h) (ha := h.sa)
  intro x hx
  have hx0 := h.spec_pos x hx
  exact inv_anti₀ (Real.sqrt_pos.mpr hx0)
    (Real.sqrt_le_sqrt ((le_algebraMap_iff_spectrum_le (a := a) h.sa).mp hM x hx))

lemma irt_mul_irt (h : LB κ a) : irt a * irt a * a = 1 := by
  have e := rt_mul_rt h.nonneg
  calc irt a * irt a * a = irt a * irt a * (rt a * rt a) := by rw [e]
    _ = 1 := by
      rw [show irt a * irt a * (rt a * rt a) = irt a * (irt a * rt a) * rt a by noncomm_ring,
        irt_mul_rt h, mul_one, irt_mul_rt h]

/-- Commutation: anything commuting with `a` commutes with `a^{±1/2}`. -/
lemma commute_rt {c : 𝔄} (hc : Commute a c) : Commute (rt a) c := _root_.Commute.cfc_real hc _
lemma commute_irt {c : 𝔄} (hc : Commute a c) : Commute (irt a) c := _root_.Commute.cfc_real hc _

/-- Closed star-subalgebras are stable under `a ↦ a^{±1/2}`. -/
lemma rt_mem {S : StarSubalgebra ℂ 𝔄} (hS : IsClosed (S : Set 𝔄)) (ha : a ∈ S) : rt a ∈ S := by
  have : IsClosed (S : Set 𝔄) := hS
  exact cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) _ ha

lemma irt_mem {S : StarSubalgebra ℂ 𝔄} (hS : IsClosed (S : Set 𝔄)) (ha : a ∈ S) : irt a ∈ S := by
  have : IsClosed (S : Set 𝔄) := hS
  exact cfc_mem (𝕜 := ℝ) (𝕜' := ℂ) _ ha

lemma rt_sc {r : ℝ} (hr : 0 ≤ r) : rt (sc r : 𝔄) = sc (Real.sqrt r) := by
  unfold rt; exact cfc_algebraMap r Real.sqrt

/-! ### Perturbation of the square root -/

/-- The scalar inequality behind the perturbation bound: for `b ≥ κ`,
`(b + ε)^{1/2} ≤ b^{1/2} + ε / (2√κ)`. -/
lemma rt_add_sc_le (h : LB κ b) {ε : ℝ} (hε : 0 ≤ ε) :
    CFC.sqrt (b + sc ε) ≤ rt b + sc (ε / (2 * Real.sqrt κ)) := by
  set c := ε / (2 * Real.sqrt κ)
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr h.pos
  have hc : 0 ≤ c := div_nonneg hε (by positivity)
  set Y := rt b + sc c
  have hY : 0 ≤ Y := add_nonneg (rt_nonneg b) (sc_nonneg hc)
  -- `b + ε ≤ Y²`
  have hsq : b + sc ε ≤ Y * Y := by
    have hcomm : rt b * sc c = sc c * rt b := (sc_commute c _).symm.eq
    have hexp : Y * Y = rt b * rt b + (c • rt b + c • rt b) + sc (c * c) := by
      simp only [Y, add_mul, mul_add, hcomm, sc_mul_left, sc_mul]
      abel
    have hlow : sc (c * Real.sqrt κ) ≤ c • rt b := by
      have := le_rt h
      rw [← sub_nonneg] at this ⊢
      rw [sc_mul, sc_mul_left, ← smul_sub]
      exact smul_nonneg hc this
    have he : c * Real.sqrt κ + c * Real.sqrt κ = ε := by
      simp only [c]; field_simp; ring
    rw [hexp, rt_mul_rt h.nonneg, ← sub_nonneg]
    have : b + (c • rt b + c • rt b) + sc (c * c) - (b + sc ε) =
        ((c • rt b - sc (c * Real.sqrt κ)) + (c • rt b - sc (c * Real.sqrt κ))) + sc (c * c) := by
      rw [← he, sc_add]; abel
    rw [this]
    exact add_nonneg (add_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hlow))
      (sc_nonneg (mul_nonneg hc hc))
  calc CFC.sqrt (b + sc ε) ≤ CFC.sqrt (Y * Y) := sqrt_le_sqrt _ _ hsq
    _ = Y := sqrt_mul_self Y hY

/-- **Square-root perturbation.** For `a, b ≥ κ > 0`: `‖a^{1/2} − b^{1/2}‖ ≤ ‖a − b‖ / (2√κ)`. -/
theorem norm_rt_sub_le (ha : LB κ a) (hb : LB κ b) :
    ‖rt a - rt b‖ ≤ ‖a - b‖ / (2 * Real.sqrt κ) := by
  set ε := ‖a - b‖
  have hsab : IsSelfAdjoint (a - b) := ha.sa.sub hb.sa
  have h1 : a ≤ b + sc ε := by
    have := le_sc_norm hsab
    rw [← sub_nonneg] at this ⊢; convert this using 1; abel
  have h2 : b ≤ a + sc ε := by
    have := sc_neg_norm_le hsab
    rw [← sub_nonneg] at this ⊢; rw [sc_neg] at this; convert this using 1; abel
  have hab : rt a ≤ rt b + sc (ε / (2 * Real.sqrt κ)) := by
    rw [rt_eq_sqrt ha.nonneg]
    exact le_trans (sqrt_le_sqrt _ _ h1) (rt_add_sc_le hb (norm_nonneg _))
  have hba : rt b ≤ rt a + sc (ε / (2 * Real.sqrt κ)) := by
    rw [rt_eq_sqrt hb.nonneg]
    exact le_trans (sqrt_le_sqrt _ _ h2) (rt_add_sc_le ha (norm_nonneg _))
  apply norm_le_of_abs_le ((rt_sa a).sub (rt_sa b)) (by positivity)
  · rw [sc_neg, ← sub_nonneg]; rw [← sub_nonneg] at hba; convert hba using 1; abel
  · rw [← sub_nonneg]; rw [← sub_nonneg] at hab; convert hab using 1; abel

/-- **Inverse square-root perturbation.** For `a, b ≥ κ > 0`:
`‖a^{-1/2} − b^{-1/2}‖ ≤ ‖a − b‖ / (2 κ^{3/2})`. -/
theorem norm_irt_sub_le (ha : LB κ a) (hb : LB κ b) :
    ‖irt a - irt b‖ ≤ ‖a - b‖ / (2 * Real.sqrt κ) * ((Real.sqrt κ)⁻¹ * (Real.sqrt κ)⁻¹) := by
  have heq : irt a - irt b = irt a * (rt b - rt a) * irt b := by
    rw [mul_sub, sub_mul, mul_assoc (irt a) (rt b), rt_mul_irt hb, mul_one, irt_mul_rt ha, one_mul]
  rw [heq]
  calc ‖irt a * (rt b - rt a) * irt b‖ ≤ ‖irt a‖ * ‖rt b - rt a‖ * ‖irt b‖ := norm_mul₃_le
    _ ≤ (Real.sqrt κ)⁻¹ * (‖a - b‖ / (2 * Real.sqrt κ)) * (Real.sqrt κ)⁻¹ := by
        gcongr
        · exact norm_irt_le ha
        · rw [norm_sub_rev]; exact norm_rt_sub_le ha hb
        · exact norm_irt_le hb
    _ = _ := by ring

end QTO
