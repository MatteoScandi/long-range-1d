import QTO.Tilt

/-!
# The abstract contraction lemma, item 3: contraction of the spectral diameter

With `m = N − ℓ − 1`, `d = f₋/(K²Λ₊f₊)` and
`𝖤 = (f₊ Ξ(ℓ) + K²(A_m − 1) f₊^{3/2} f₋^{-1/2}) / (f₋ Λ₋)`:

  `osc(P_i Q) ≤ (1 − d + 2𝖤) osc(Q) + 2 ‖Q − 𝔼_m Q‖`   for self-adjoint `Q`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace Tilt

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (T : Tilt C N ℓ K Ξ)

/-- The error constant `𝖤`. -/
def Eerr : ℝ := (T.fp * Ξ ℓ + K ^ 2 * (Aseq K Ξ N (N - ℓ - 1) - 1) * T.fp *
  Real.sqrt T.fp / Real.sqrt T.fm) / (T.fm * T.Lm)

lemma Eerr_nonneg (hS : Standing Ξ N ℓ K) : 0 ≤ T.Eerr := by
  unfold Eerr
  have h1 := hS.tail.nonneg ℓ
  have h2 := hS.tail.one_le_A hS.K1 (N - ℓ - 1)
  have := T.fp_pos; have := T.fm_pos; have := T.Lm_pos
  have : 0 ≤ Aseq K Ξ N (N - ℓ - 1) - 1 := by linarith
  positivity

/-- `𝔼_m f` is bounded below by `f₋` and above by `f₊`. -/
lemma LB_E (i k : ℕ) : LB T.fm (C.E k (T.f i)) :=
  ⟨T.fm_pos, (C.E k).sa (T.flb i).sa, by
    have := (C.E k).mono (T.flb i).le; rwa [C.E_sc] at this⟩

lemma E_le (i k : ℕ) : C.E k (T.f i) ≤ sc T.fp := by
  have := (C.E k).mono (T.fub i); rwa [C.E_sc] at this

lemma norm_f_le (i : ℕ) : ‖T.f i‖ ≤ T.fp :=
  le_trans (norm_mono (T.f_nonneg i) (T.fub i)) (le_trans (norm_sc_le _) (by
    rw [abs_of_nonneg T.fp_pos.le]))

/-- **Lower bound (Step 2).** For `0 ≤ Y ∈ 𝒜_{[1,m]}`:
`P_i(Y) ≥ (d · y/s_F − 𝖤 ‖Y‖)`, with `Sl_N(F_m^{1/2} Y F_m^{1/2}) = y` and `Sl_N(F_m) = s_F`. -/
lemma lower_bound (hS : Standing Ξ N ℓ K) (i : ℕ) {Y : 𝔄}
    (hY : Y ∈ C.loc (I1 (N - ℓ - 1))) (h0 : 0 ≤ Y) {y sF : ℝ}
    (hy : C.Sl N (rt (C.E (N - ℓ - 1) (T.f i)) * Y * rt (C.E (N - ℓ - 1) (T.f i))) = sc y)
    (hsF : C.Sl N (C.E (N - ℓ - 1) (T.f i)) = sc sF) :
    sc (T.d * (y / sF) - T.Eerr * ‖Y‖) ≤ T.P i Y := by
  set m := N - ℓ - 1 with hmdef
  set F := T.f i
  set Fm := C.E m F
  set r := rt F
  set rm := rt Fm
  set Y' := rm * Y * rm with hY'def
  have hK : 1 ≤ K := hS.K1
  have hK0 : 0 < K := by linarith
  have hK2 : 0 < K ^ 2 := by positivity
  have hZ := C.Z_pos N
  have hfm := T.fm_pos
  have hfp := T.fp_pos
  have hLFm : LB T.fm Fm := T.LB_E i m
  have hLF : LB T.fm F := T.flb i
  have hFm_le : Fm ≤ sc T.fp := T.E_le i m
  -- `Y' ∈ 𝒜_{[1,m]}`, `Y' ≥ 0`
  have hrm : rm ∈ C.loc (I1 m) := rt_mem (C.loc_closed _) (C.E_mem m F)
  have hY'mem : Y' ∈ C.loc (I1 m) := C.mul_mem (C.mul_mem hrm hY) hrm
  have hY'0 : 0 ≤ Y' := by
    have := conj_nonneg h0 rm; rwa [star_rt] at this
  have hy0 : 0 ≤ y := by
    have := (C.Sl N).map_nonneg hY'0
    rw [hy, ← sc_zero] at this; exact sc_le_sc_iff.mp this
  have hsF : T.fm * C.Z N ≤ sF := by
    have := (C.Sl N).mono hLFm.le
    rw [PMap.map_sc, C.Sl_one, smul_sc, hsF] at this; exact sc_le_sc_iff.mp this
  have hsFpos : 0 < sF := lt_of_lt_of_le (by positivity) hsF
  -- (F2) and (F3)
  obtain ⟨hF2, -⟩ := (T.q i).F2 hS.hℓ hY'mem hY'0 hy
  have hnY' : ‖Y'‖ ≤ T.fp * ‖Y‖ := by
    have := norm_conj_le rm Y
    rw [star_rt] at this
    exact le_trans this (by gcongr; exact norm_rt_sq_le hLFm.nonneg hFm_le hfp.le)
  have hF3 := (T.q i).F3l hK0 Y'
  have hMY' : sc ((K ^ 2)⁻¹ * y - C.Z N * Ξ ℓ * (T.fp * ‖Y‖)) ≤ T.M i Y' := by
    have h1 := sub_le_of_norm_sub ((T.M i).sa hY'0.isSelfAdjoint)
      ((T.q i).Ml.sa hY'0.isSelfAdjoint) hF3
    rw [sc_sub]
    refine le_trans (sub_le_sub hF2 ?_) h1
    exact sc_le_sc (mul_le_mul_of_nonneg_left hnY' (mul_nonneg hZ.le (hS.tail.nonneg ℓ)))
  -- replacing `F_m^{1/2}` by `F^{1/2}`
  set X := r * Y * r
  have hXY' : ‖X - Y'‖ ≤ (Aseq K Ξ N m - 1) * T.fp * Real.sqrt T.fp / Real.sqrt T.fm * ‖Y‖ := by
    have h1 := norm_conj_sub_le r rm Y
    rw [star_rt, star_rt] at h1
    have h2 : ‖r - rm‖ ≤ ‖F - Fm‖ / (2 * Real.sqrt T.fm) := norm_rt_sub_le hLF hLFm
    have h3 : ‖F - Fm‖ ≤ (Aseq K Ξ N m - 1) * T.fp := by
      refine le_trans (Cone.loc (hS.tail.one_le_A hS.K1) (T.cone i) m) ?_
      have := hS.tail.one_le_A hS.K1 m
      exact mul_le_mul_of_nonneg_left (T.norm_f_le i) (by linarith)
    have h4 : ‖r‖ ≤ Real.sqrt T.fp := norm_rt_le hLF.nonneg (T.fub i) hfp.le
    have h5 : ‖rm‖ ≤ Real.sqrt T.fp := norm_rt_le hLFm.nonneg hFm_le hfp.le
    have hsfm : 0 < Real.sqrt T.fm := Real.sqrt_pos.mpr hfm
    calc ‖X - Y'‖ ≤ ‖r - rm‖ * ‖Y‖ * (‖r‖ + ‖rm‖) := h1
      _ ≤ (‖F - Fm‖ / (2 * Real.sqrt T.fm)) * ‖Y‖ * (Real.sqrt T.fp + Real.sqrt T.fp) := by
          gcongr
      _ ≤ ((Aseq K Ξ N m - 1) * T.fp / (2 * Real.sqrt T.fm)) * ‖Y‖ *
            (Real.sqrt T.fp + Real.sqrt T.fp) := by gcongr
      _ = _ := by field_simp; ring
  have hMX : sc ((K ^ 2)⁻¹ * y - C.Z N * ‖Y‖ * (Ξ ℓ * T.fp + K ^ 2 *
      ((Aseq K Ξ N m - 1) * T.fp * Real.sqrt T.fp / Real.sqrt T.fm))) ≤ T.M i X := by
    have h1 : ‖T.M i X - T.M i Y'‖ ≤ K ^ 2 * C.Z N *
        ((Aseq K Ξ N m - 1) * T.fp * Real.sqrt T.fp / Real.sqrt T.fm * ‖Y‖) := by
      rw [← PMap.map_sub]
      refine le_trans (QBPType.norm_Lmap_le (T.q i).dΨ _) ?_
      gcongr
    have hXsa : IsSelfAdjoint X := by
      have : X = star r * Y * r := by rw [star_rt]
      rw [this]; exact (conj_nonneg h0 r).isSelfAdjoint
    have h2 := sub_le_of_norm_sub ((T.M i).sa hXsa) ((T.M i).sa hY'0.isSelfAdjoint) h1
    refine le_trans ?_ (le_trans (sub_le_sub hMY' le_rfl) h2)
    rw [← sc_sub]; apply sc_le_sc; ring_nf; rfl
  -- conjugation by `f_{i+1}^{-1/2}` and division by `λ_i`
  set α := (K ^ 2)⁻¹ * y
  set β := C.Z N * ‖Y‖ * (Ξ ℓ * T.fp + K ^ 2 *
      ((Aseq K Ξ N m - 1) * T.fp * Real.sqrt T.fp / Real.sqrt T.fm))
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by
    have := hS.tail.nonneg ℓ
    have : 0 ≤ Aseq K Ξ N m - 1 := by linarith [hS.tail.one_le_A hS.K1 m]
    positivity
  set g := irt (T.f (i + 1))
  have hLf1 := T.flb (i + 1)
  have hG1 : sc T.fp⁻¹ ≤ g * g := le_irt_sq hLf1 (T.fub (i + 1))
  have hG2 : g * g ≤ sc T.fm⁻¹ := irt_sq_le hLf1
  have hconj : sc (α / T.fp - β / T.fm) ≤ g * T.M i X * g := by
    have h1 := conj_le hMX g
    rw [conj_sc_eq, star_irt] at h1
    refine le_trans ?_ h1
    rw [sub_smul]
    have e1 : sc (α / T.fp) ≤ α • (g * g) := by
      have := smul_mono hG1 hα; rwa [smul_sc] at this
    have e2 : β • (g * g) ≤ sc (β / T.fm) := by
      have := smul_mono hG2 hβ; rwa [smul_sc] at this
    rw [sc_sub]; exact sub_le_sub e1 e2
  have hlam := T.lam_pos i
  have hPY : T.P i Y = (T.lam i)⁻¹ • (g * T.M i X * g) := T.P_apply i Y
  rw [hPY]
  have h3 : sc ((T.lam i)⁻¹ * (α / T.fp - β / T.fm)) ≤ (T.lam i)⁻¹ • (g * T.M i X * g) := by
    rw [← smul_sc]; exact smul_mono hconj (inv_nonneg.mpr hlam.le)
  refine le_trans (sc_le_sc ?_) h3
  -- scalar inequality
  have hlo := T.lam_lo i
  have hhi := T.lam_hi i
  have hLp := T.Lp_pos
  have hLm := T.Lm_pos
  have e1 : T.d * (y / sF) ≤ (T.lam i)⁻¹ * (α / T.fp) := by
    have a1 : T.d * (y / sF) ≤ y / (K ^ 2 * T.Lp * C.Z N * T.fp) := by
      unfold d
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hsF
        (by positivity : (0:ℝ) ≤ K ^ 2 * T.Lp * T.fp * y)
      nlinarith
    have a2 : y / (K ^ 2 * T.Lp * C.Z N * T.fp) ≤ (T.lam i)⁻¹ * (α / T.fp) := by
      have : (T.lam i)⁻¹ * (α / T.fp) = y / (K ^ 2 * T.lam i * T.fp) := by
        simp only [α]; field_simp
      rw [this]
      apply div_le_div_of_nonneg_left hy0 (by positivity)
      have : K ^ 2 * T.lam i * T.fp ≤ K ^ 2 * (T.Lp * C.Z N) * T.fp := by gcongr
      linarith
    linarith
  have e2 : (T.lam i)⁻¹ * (β / T.fm) ≤ T.Eerr * ‖Y‖ := by
    have : (T.lam i)⁻¹ ≤ (T.Lm * C.Z N)⁻¹ := inv_anti₀ (by positivity) hlo
    calc (T.lam i)⁻¹ * (β / T.fm) ≤ (T.Lm * C.Z N)⁻¹ * (β / T.fm) := by gcongr
      _ = T.Eerr * ‖Y‖ := by
          simp only [β, Eerr]; rw [hmdef]; field_simp
  rw [mul_sub]; linarith

/-- Contraction on `𝒜_{[1,m]}` (Step 3). -/
lemma contraction_local (hS : Standing Ξ N ℓ K) (i : ℕ) {Q : 𝔄}
    (hQm : Q ∈ C.loc (I1 (N - ℓ - 1))) (hQ : IsSelfAdjoint Q) :
    osc (T.P i Q) ≤ (1 - T.d + 2 * T.Eerr) * osc Q := by
  set m := N - ℓ - 1 with hmdef
  have hK0 : 0 < K := by linarith [hS.K1]
  have hE0 := T.Eerr_nonneg hS
  have hd1 := T.d_le_one hK0
  have hcoef : 0 ≤ 1 - T.d + 2 * T.Eerr := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, h1, h2⟩ := exists_osc_lt hQ (div_pos hε (by linarith) : 0 < ε / (1 + 1 - T.d + 2 * T.Eerr + 1))
  set ε' := ε / (1 + 1 - T.d + 2 * T.Eerr + 1)
  set b := a + osc Q + ε'
  set Fm := C.E m (T.f i)
  set rm := rt Fm
  have hrm : rm ∈ C.loc (I1 m) := rt_mem (C.loc_closed _) (C.E_mem m _)
  set Qp := sc b - Q
  set Qn := Q - sc a
  have hQp0 : 0 ≤ Qp := sub_nonneg.mpr h2
  have hQn0 : 0 ≤ Qn := sub_nonneg.mpr h1
  have hQpm : Qp ∈ C.loc (I1 m) := (C.loc _).sub_mem (C.sc_mem _ b) hQm
  have hQnm : Qn ∈ C.loc (I1 m) := (C.loc _).sub_mem hQm (C.sc_mem _ a)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hab : 0 ≤ b - a := by have := osc_nonneg Q hQ; simp only [b]; linarith
  have hnQp : ‖Qp‖ ≤ b - a := by
    refine le_trans (norm_mono hQp0 (?_ : Qp ≤ sc (b - a))) (le_trans (norm_sc_le _) (by
      rw [abs_of_nonneg hab]))
    simp only [Qp]; rw [sc_sub]; exact sub_le_sub le_rfl h1
  have hnQn : ‖Qn‖ ≤ b - a := by
    refine le_trans (norm_mono hQn0 (?_ : Qn ≤ sc (b - a))) (le_trans (norm_sc_le _) (by
      rw [abs_of_nonneg hab]))
    simp only [Qn]; rw [sc_sub]; exact sub_le_sub h2 le_rfl
  have hmN : m ≤ N := by omega
  -- scalars
  have memN : ∀ {X : 𝔄}, X ∈ C.loc (I1 m) → rm * X * rm ∈ C.loc (I1 N) := fun hX =>
    C.loc_I1_mono hmN (C.mul_mem (C.mul_mem hrm hX) hrm)
  have saY : ∀ {X : 𝔄}, IsSelfAdjoint X → IsSelfAdjoint (rm * X * rm) := fun {X} hX => by
    show star (rm * X * rm) = rm * X * rm
    rw [star_mul, star_mul, star_rt, hX.star_eq, mul_assoc]
  obtain ⟨yp, hyp⟩ := C.Sl_scalar N _ (memN hQpm) (saY hQp0.isSelfAdjoint)
  obtain ⟨yn, hyn⟩ := C.Sl_scalar N _ (memN hQnm) (saY hQn0.isSelfAdjoint)
  obtain ⟨sF, hsF⟩ := C.Sl_scalar N Fm (C.loc_I1_mono hmN (C.E_mem m _)) (T.LB_E i m).sa
  have hsFpos : 0 < sF := by
    have := (C.Sl N).mono (T.LB_E i m).le
    rw [PMap.map_sc, C.Sl_one, smul_sc, hsF] at this
    have := sc_le_sc_iff.mp this
    exact lt_of_lt_of_le (mul_pos T.fm_pos (C.Z_pos N)) this
  have hsum : yp + yn = (b - a) * sF := by
    have e : rm * Qp * rm + rm * Qn * rm = (b - a) • Fm := by
      simp only [Qp, Qn]
      rw [← add_mul, ← mul_add, show sc b - Q + (Q - sc a) = sc (b - a) by rw [sc_sub]; abel,
        sc_mul_right, smul_mul_assoc, rt_mul_rt (T.LB_E i m).nonneg]
    have := congrArg (C.Sl N) e
    rw [PMap.map_add, hyp, hyn, PMap.map_smul_real, hsF, ← sc_add, smul_sc] at this
    exact (algebraMap ℝ 𝔄).injective this
  -- lower bounds
  have lp := T.lower_bound hS i hQpm hQp0 hyp hsF
  have ln := T.lower_bound hS i hQnm hQn0 hyn hsF
  have hP1 := T.P_one i
  have ePp : T.P i Qp = sc b - T.P i Q := by
    simp only [Qp]; rw [PMap.map_sub, PMap.map_sc, hP1, ← sc_eq_smul]
  have ePn : T.P i Qn = T.P i Q - sc a := by
    simp only [Qn]; rw [PMap.map_sub, PMap.map_sc, hP1, ← sc_eq_smul]
  rw [ePp] at lp
  rw [ePn] at ln
  have up : T.P i Q ≤ sc (b - (T.d * (yp / sF) - T.Eerr * (b - a))) := by
    have : sc (T.d * (yp / sF) - T.Eerr * (b - a)) ≤ sc b - T.P i Q :=
      le_trans (sc_le_sc (by nlinarith)) lp
    rw [sc_sub]
    rw [← sub_nonneg] at this ⊢; convert this using 1; abel
  have lo : sc (a + (T.d * (yn / sF) - T.Eerr * (b - a))) ≤ T.P i Q := by
    have : sc (T.d * (yn / sF) - T.Eerr * (b - a)) ≤ T.P i Q - sc a :=
      le_trans (sc_le_sc (by nlinarith)) ln
    rw [sc_add]
    rw [← sub_nonneg] at this ⊢; convert this using 1; abel
  have hosc := osc_le lo up
  have hd : T.d * (yp / sF) + T.d * (yn / sF) = T.d * (b - a) := by
    rw [← mul_add, ← add_div, hsum, mul_div_assoc, div_self hsFpos.ne', mul_one]
  have hba : b - a = osc Q + ε' := by simp only [b]; ring
  calc osc (T.P i Q) ≤ (1 - T.d + 2 * T.Eerr) * (b - a) := by nlinarith
    _ = (1 - T.d + 2 * T.Eerr) * osc Q + (1 - T.d + 2 * T.Eerr) * ε' := by rw [hba]; ring
    _ ≤ (1 - T.d + 2 * T.Eerr) * osc Q + ε := by
        refine add_le_add le_rfl ?_
        have hpos : 0 < 1 + 1 - T.d + 2 * T.Eerr + 1 := by linarith
        have : (1 - T.d + 2 * T.Eerr) * ε' ≤ (1 + 1 - T.d + 2 * T.Eerr + 1) * ε' := by
          apply mul_le_mul_of_nonneg_right _ hε'.le; linarith
        calc (1 - T.d + 2 * T.Eerr) * ε' ≤ (1 + 1 - T.d + 2 * T.Eerr + 1) * ε' := this
          _ = ε := by simp only [ε']; field_simp

/-- **Contraction** (abstract contraction lemma, item 3):
`osc(P_i Q) ≤ (1 − d + 2𝖤) osc Q + 2 ‖Q − 𝔼_m Q‖` for self-adjoint `Q`. -/
theorem contraction (hS : Standing Ξ N ℓ K) (i : ℕ) {Q : 𝔄} (hQ : IsSelfAdjoint Q) :
    osc (T.P i Q) ≤ (1 - T.d + 2 * T.Eerr) * osc Q + 2 * C.lnorm (N - ℓ - 1) Q := by
  set m := N - ℓ - 1
  have hK0 : 0 < K := by linarith [hS.K1]
  have hcoef : 0 ≤ 1 - T.d + 2 * T.Eerr := by
    linarith [T.Eerr_nonneg hS, T.d_le_one hK0]
  set Qm := C.E m Q
  have hQm : IsSelfAdjoint Qm := (C.E m).sa hQ
  have h1 := osc_sub_le ((T.P i).sa hQ) ((T.P i).sa hQm)
  have h2 := T.contraction_local hS i (C.E_mem m Q) hQm
  have h3 : osc Qm ≤ osc Q := (C.E m).osc_le_of_unital (C.E_one m) hQ
  have h4 : ‖T.P i Q - T.P i Qm‖ ≤ C.lnorm m Q := by
    rw [← PMap.map_sub]
    exact (T.P i).norm_le_of_unital (T.P_one i) (hQ.sub hQm)
  calc osc (T.P i Q) ≤ osc (T.P i Qm) + 2 * ‖T.P i Q - T.P i Qm‖ := h1
    _ ≤ (1 - T.d + 2 * T.Eerr) * osc Q + 2 * C.lnorm m Q := by
        have := mul_le_mul_of_nonneg_left h3 hcoef
        linarith

end Tilt

end QTO
