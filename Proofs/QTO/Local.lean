import QTO.Invariance

/-!
# Auxiliary estimates: the local seminorm and conjugation bounds

`lnorm k X = ‖X − 𝔼_k X‖`. It is equivalent to the seminorm `‖X‖_k = inf_{X_k ∈ 𝒜_{[1,k]}} ‖X − X_k‖`
of the notes: `‖X‖_k ≤ lnorm k X ≤ 2 ‖X‖_k`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

namespace Chain

variable (C : Chain 𝔄)

/-- The local seminorm. -/
def lnorm (k : ℕ) (X : 𝔄) : ℝ := ‖X - C.E k X‖

lemma lnorm_nonneg (k : ℕ) (X : 𝔄) : 0 ≤ C.lnorm k X := norm_nonneg _

lemma lnorm_le_two_mul {k : ℕ} (X : 𝔄) {L : 𝔄} (hL : L ∈ C.loc (I1 k)) :
    C.lnorm k X ≤ 2 * ‖X - L‖ := by
  unfold lnorm
  have : X - C.E k X = (X - L) - C.E k (X - L) := by
    rw [PMap.map_sub, C.E_id k L hL]; abel
  rw [this]
  calc ‖(X - L) - C.E k (X - L)‖ ≤ ‖X - L‖ + ‖C.E k (X - L)‖ := norm_sub_le _ _
    _ ≤ ‖X - L‖ + ‖X - L‖ := by gcongr; exact C.E_norm k _
    _ = 2 * ‖X - L‖ := by ring

lemma lnorm_le_two_norm (k : ℕ) (X : 𝔄) : C.lnorm k X ≤ 2 * ‖X‖ := by
  have := C.lnorm_le_two_mul X (C.sc_mem (I1 k) 0)
  rwa [sc_zero, sub_zero] at this

lemma lnorm_add_sc (k : ℕ) (X : 𝔄) (r : ℝ) : C.lnorm k (X + sc r) = C.lnorm k X := by
  unfold lnorm
  rw [PMap.map_add, C.E_sc]; congr 1; abel

lemma lnorm_sub_sc (k : ℕ) (X : 𝔄) (r : ℝ) : C.lnorm k (X - sc r) = C.lnorm k X := by
  rw [sub_eq_add_neg, ← sc_neg, lnorm_add_sc]

lemma lnorm_mono {k k' : ℕ} (h : k ≤ k') (X : 𝔄) : C.lnorm k' X ≤ 2 * C.lnorm k X := by
  have := C.lnorm_le_two_mul (k := k') X (C.loc_I1_mono h (C.E_mem k X))
  exact this

lemma lnorm_of_mem {k : ℕ} {X : 𝔄} (h : X ∈ C.loc (I1 k)) : C.lnorm k X = 0 := by
  unfold lnorm; rw [C.E_id k X h, sub_self, norm_zero]

lemma lnorm_sub_le (k : ℕ) (X Y : 𝔄) : C.lnorm k X ≤ C.lnorm k Y + 2 * ‖X - Y‖ := by
  unfold lnorm
  have : X - C.E k X = (Y - C.E k Y) + ((X - Y) - C.E k (X - Y)) := by
    rw [PMap.map_sub]; abel
  rw [this]
  calc ‖(Y - C.E k Y) + ((X - Y) - C.E k (X - Y))‖
      ≤ ‖Y - C.E k Y‖ + ‖(X - Y) - C.E k (X - Y)‖ := norm_add_le _ _
    _ ≤ ‖Y - C.E k Y‖ + 2 * ‖X - Y‖ := by
        gcongr
        exact le_trans (norm_sub_le _ _) (by linarith [C.E_norm k (X - Y)])

lemma lnorm_tendsto (X : 𝔄) : Tendsto (fun k => C.lnorm k X) atTop (𝓝 0) := C.quasiLocal X

lemma E_lnorm_le (k : ℕ) (X : 𝔄) : ‖C.E k X‖ ≤ ‖X‖ := C.E_norm k X

end Chain

/-! ### Conjugation bounds -/

lemma conj_sc_eq (c : 𝔄) (r : ℝ) : star c * sc r * c = r • (star c * c) := by
  rw [sc_mul_right, smul_mul_assoc]

lemma norm_conj_le (c X : 𝔄) : ‖star c * X * c‖ ≤ ‖c‖ ^ 2 * ‖X‖ := by
  calc ‖star c * X * c‖ ≤ ‖star c‖ * ‖X‖ * ‖c‖ := norm_mul₃_le
    _ = ‖c‖ ^ 2 * ‖X‖ := by rw [norm_star]; ring

variable {κ M : ℝ} {a : 𝔄}

/-- `a^{-1/2} a^{-1/2} ≥ M^{-1}` if `a ≤ M`. -/
lemma le_irt_sq (h : LB κ a) (hM : a ≤ sc M) : sc M⁻¹ ≤ irt a * irt a := by
  have e : irt a * irt a = cfc (fun x => ((Real.sqrt x)⁻¹) * ((Real.sqrt x)⁻¹)) a := by
    unfold irt; rw [cfc_mul _ _ a (irt_cont h) (irt_cont h)]
  rw [e]
  apply algebraMap_le_cfc _ _ a _ (hf := (irt_cont h).mul (irt_cont h)) (ha := h.sa)
  intro x hx
  have hx0 := h.spec_pos x hx
  have hxM : x ≤ M := (le_algebraMap_iff_spectrum_le (a := a) h.sa).mp hM x hx
  simp only [Pi.mul_apply]; rw [← mul_inv, Real.mul_self_sqrt hx0.le]
  exact inv_anti₀ hx0 hxM

/-- `a^{-1/2} a^{-1/2} ≤ κ^{-1}`. -/
lemma irt_sq_le (h : LB κ a) : irt a * irt a ≤ sc κ⁻¹ := by
  have e : irt a * irt a = cfc (fun x => ((Real.sqrt x)⁻¹) * ((Real.sqrt x)⁻¹)) a := by
    unfold irt; rw [cfc_mul _ _ a (irt_cont h) (irt_cont h)]
  rw [e]
  apply cfc_le_algebraMap _ _ a _ (hf := (irt_cont h).mul (irt_cont h)) (ha := h.sa)
  intro x hx
  have hx0 := h.spec_pos x hx
  simp only [Pi.mul_apply]; rw [← mul_inv, Real.mul_self_sqrt hx0.le]
  exact inv_anti₀ h.pos (h.spec x hx)

/-- `‖a^{1/2}‖ ≤ √M` and `‖a^{-1/2}‖ ≤ κ^{-1/2}` as squares. -/
lemma norm_rt_sq_le (h0 : 0 ≤ a) (hM : a ≤ sc M) (hM0 : 0 ≤ M) : ‖rt a‖ ^ 2 ≤ M := by
  have := norm_rt_le h0 hM hM0
  calc ‖rt a‖ ^ 2 ≤ Real.sqrt M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = M := Real.sq_sqrt hM0

lemma norm_irt_sq_le (h : LB κ a) : ‖irt a‖ ^ 2 ≤ κ⁻¹ := by
  have := norm_irt_le h
  calc ‖irt a‖ ^ 2 ≤ (Real.sqrt κ)⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = κ⁻¹ := by rw [inv_pow, Real.sq_sqrt h.pos.le]

lemma star_rt (a : 𝔄) : star (rt a) = rt a := (rt_sa a).star_eq
lemma star_irt (a : 𝔄) : star (irt a) = irt a := (irt_sa a).star_eq

end QTO
