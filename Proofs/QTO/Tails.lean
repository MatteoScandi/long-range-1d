import QTO.Telescope

/-!
# The abstract contraction lemma, items 4–5: tails and decoupling

* Tails: `‖P^{(i,j)} Q − 𝔼_k P^{(i,j)} Q‖ ≤ γ(k) osc(Q) + 2B² ‖Q − 𝔼_{k+jN} Q‖`, with
  `γ(k) = B³ (5(A_k − 1) + 8 S_N(k)/Λ₋)`.
* Decoupling: `Λ^{-1} ‖𝓜^{(i,j)}(W T_{k+jN}Y) − 𝓜^{(i,j)}(W) T_k Y‖ ≤ (16B²/Λ₋) S_N(k) ‖W‖‖Y‖`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace Tilt

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (T : Tilt C N ℓ K Ξ)

/-- `γ(k) = B³(5(A_k − 1) + 8 S_N(k)/Λ₋)`. -/
def gam (k : ℕ) : ℝ := T.B ^ 3 * (5 * (Aseq K Ξ N k - 1) + 8 * Ssum Ξ N k / T.Lm)

lemma gam_nonneg (hS : Standing Ξ N ℓ K) (k : ℕ) : 0 ≤ T.gam k := by
  unfold gam
  have := hS.tail.one_le_A hS.K1 k
  have := hS.tail.S_nonneg k
  have := T.B_pos; have := T.Lm_pos
  have : 0 ≤ Aseq K Ξ N k - 1 := by linarith
  positivity

lemma sqrt_ratio_le_B : Real.sqrt T.fp / Real.sqrt T.fm ≤ T.B := by
  have h1 : Real.sqrt T.fp / Real.sqrt T.fm = Real.sqrt T.B := by
    rw [B, Real.sqrt_div' _ T.fm_pos.le]
  rw [h1]
  have hB := T.one_le_B
  calc Real.sqrt T.B ≤ Real.sqrt (T.B ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = T.B := Real.sqrt_sq T.B_pos.le

/-- Norm of a difference of two-sided multiplications. -/
lemma norm_sandwich_sub (a b Z : 𝔄) : ‖a * Z * a - b * Z * b‖ ≤ ‖a - b‖ * ‖Z‖ * (‖a‖ + ‖b‖) := by
  have : a * Z * a - b * Z * b = (a - b) * Z * a + b * Z * (a - b) := by noncomm_ring
  rw [this]
  calc _ ≤ ‖(a - b) * Z * a‖ + ‖b * Z * (a - b)‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ * ‖Z‖ * ‖a‖ + ‖b‖ * ‖Z‖ * ‖a - b‖ := add_le_add norm_mul₃_le norm_mul₃_le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Tails** (abstract contraction lemma, item 4). -/
theorem tails (hS : Standing Ξ N ℓ K) (i j k : ℕ) {Q : 𝔄} (hQ : IsSelfAdjoint Q) :
    C.lnorm k (T.Pseg i j Q) ≤ T.gam k * osc Q + 2 * T.B ^ 2 * C.lnorm (k + j * N) Q := by
  have hA := hS.tail.one_le_A hS.K1
  have hB := T.B_pos
  have hB1 := T.one_le_B
  have hLm := T.Lm_pos
  have hfm := T.fm_pos
  have hfp := T.fp_pos
  have hgam := T.gam_nonneg hS k
  have hS0 := hS.tail.S_nonneg k
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc⟩ := exists_center hQ (by positivity : 0 < ε / (2 * T.gam k + 1))
  set ε' := ε / (2 * T.gam k + 1)
  have hε' : 0 < ε' := by positivity
  set Q0 := Q - sc c
  have hQ0 : IsSelfAdjoint Q0 := hQ.sub (sc_isSelfAdjoint c)
  have hPQ0 : T.Pseg i j Q0 = T.Pseg i j Q - sc c := by
    simp only [Q0]; rw [PMap.map_sub, PMap.map_sc, Pseg_one, ← sc_eq_smul]
  have hl1 : C.lnorm k (T.Pseg i j Q) = C.lnorm k (T.Pseg i j Q0) := by
    rw [hPQ0, C.lnorm_sub_sc]
  have hl2 : C.lnorm (k + j * N) Q0 = C.lnorm (k + j * N) Q := C.lnorm_sub_sc _ _ _
  have hnQ0 : 2 * ‖Q0‖ ≤ osc Q + 2 * ε' := by linarith
  rw [hl1]
  -- main estimate: `lnorm ≤ γ (2‖Q°‖) + 2B² lnorm`
  suffices hmain : C.lnorm k (T.Pseg i j Q0) ≤ T.gam k * (2 * ‖Q0‖) +
      2 * T.B ^ 2 * C.lnorm (k + j * N) Q0 by
    rw [hl2] at hmain
    calc C.lnorm k (T.Pseg i j Q0) ≤ T.gam k * (2 * ‖Q0‖) + 2 * T.B ^ 2 * C.lnorm (k + j * N) Q :=
          hmain
      _ ≤ T.gam k * (osc Q + 2 * ε') + 2 * T.B ^ 2 * C.lnorm (k + j * N) Q := by gcongr
      _ = T.gam k * osc Q + 2 * T.B ^ 2 * C.lnorm (k + j * N) Q + 2 * T.gam k * ε' := by ring
      _ ≤ T.gam k * osc Q + 2 * T.B ^ 2 * C.lnorm (k + j * N) Q + ε := by
          have : 2 * T.gam k * ε' ≤ ε := by
            simp only [ε']
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  by_cases hk : 4 * T.B * Ssum Ξ N k / T.Lm ≤ 1
  swap
  · -- trivial regime
    push Not at hk
    have h1 : C.lnorm k (T.Pseg i j Q0) ≤ 2 * ‖Q0‖ := by
      refine le_trans (C.lnorm_le_two_norm k _) ?_
      have := (T.Pseg i j).norm_le_of_unital (T.Pseg_one i j) hQ0
      linarith
    have h2 : 1 ≤ T.gam k := by
      have e : T.gam k = T.B ^ 3 * (5 * (Aseq K Ξ N k - 1)) +
          2 * T.B ^ 2 * (4 * T.B * Ssum Ξ N k / T.Lm) := by unfold gam; field_simp; ring
      have h5 : 0 ≤ T.B ^ 3 * (5 * (Aseq K Ξ N k - 1)) := by
        have := hA k; have : 0 ≤ Aseq K Ξ N k - 1 := by linarith
        positivity
      have h6 : 1 ≤ T.B ^ 2 := one_le_pow₀ hB1
      have h7 : 2 * T.B ^ 2 * 1 ≤ 2 * T.B ^ 2 * (4 * T.B * Ssum Ξ N k / T.Lm) :=
        mul_le_mul_of_nonneg_left hk.le (by positivity)
      linarith
    have h8 : 2 * ‖Q0‖ ≤ T.gam k * (2 * ‖Q0‖) :=
      le_mul_of_one_le_left (by positivity) h2
    have h9 : 0 ≤ 2 * T.B ^ 2 * C.lnorm (k + j * N) Q0 := by
      have := C.lnorm_nonneg (k + j * N) Q0; positivity
    linarith
  -- the main regime
  set k' := k + j * N
  set F := T.f i
  set F' := C.E k' F
  set G := T.f (i + j)
  set Gk := C.E k G
  set Λ := T.Lam i j
  have hΛ : 0 < Λ := T.Lam_pos i j
  have hLF := T.flb i
  have hLF' : LB T.fm F' := T.LB_E i k'
  have hLG := T.flb (i + j)
  have hLGk : LB T.fm Gk := T.LB_E (i + j) k
  set A1 := rt F * Q0 * rt F
  set A2 := rt F' * C.E k' Q0 * rt F'
  have hA2mem : A2 ∈ C.loc (I1 k') := by
    have hr : rt F' ∈ C.loc (I1 k') := rt_mem (C.loc_closed _) (C.E_mem k' F)
    exact C.mul_mem (C.mul_mem hr (C.E_mem k' Q0)) hr
  set Zr := T.Rseg i j k A2
  have hZmem : Zr ∈ C.loc (I1 k) := T.Rseg_loc i j k (by simpa using hA2mem)
  set L := Λ⁻¹ • (irt Gk * Zr * irt Gk)
  have hLmem : L ∈ C.loc (I1 k) := by
    have hi : irt Gk ∈ C.loc (I1 k) := irt_mem (C.loc_closed _) (C.E_mem k G)
    have := (C.loc (I1 k)).smul_mem (C.mul_mem (C.mul_mem hi hZmem) hi) ((Λ⁻¹ : ℝ) : ℂ)
    rw [show L = ((Λ⁻¹ : ℝ) : ℂ) • (irt Gk * Zr * irt Gk) from (Complex.coe_smul _ _).symm]
    exact this
  have hX : T.Pseg i j Q0 = Λ⁻¹ • (irt G * T.Mseg i j A1 * irt G) := T.Pseg_formula i j Q0
  -- decomposition
  have hdecomp : T.Pseg i j Q0 - L =
      Λ⁻¹ • (irt G * T.Mseg i j (A1 - A2) * irt G) +
      Λ⁻¹ • (irt G * (T.Mseg i j A2 - Zr) * irt G) +
      Λ⁻¹ • (irt G * Zr * irt G - irt Gk * Zr * irt Gk) := by
    rw [hX, PMap.map_sub]; simp only [L]
    rw [← smul_add, ← smul_add, ← smul_sub]; congr 1; noncomm_ring
  -- auxiliary bounds
  have hnG : ‖irt G‖ ^ 2 ≤ T.fm⁻¹ := norm_irt_sq_le hLG
  have hnGk : ‖irt Gk‖ ^ 2 ≤ T.fm⁻¹ := norm_irt_sq_le hLGk
  have hnG1 : ‖irt G‖ ≤ (Real.sqrt T.fm)⁻¹ := norm_irt_le hLG
  have hnGk1 : ‖irt Gk‖ ≤ (Real.sqrt T.fm)⁻¹ := norm_irt_le hLGk
  have hEQ0 : ‖C.E k' Q0‖ ≤ ‖Q0‖ := C.E_norm k' Q0
  have hrF : ‖rt F‖ ≤ Real.sqrt T.fp := norm_rt_le hLF.nonneg (T.fub i) hfp.le
  have hrF' : ‖rt F'‖ ≤ Real.sqrt T.fp := norm_rt_le hLF'.nonneg (T.E_le i k') hfp.le
  have hrF2 : ‖rt F‖ ^ 2 ≤ T.fp := norm_rt_sq_le hLF.nonneg (T.fub i) hfp.le
  have hrF'2 : ‖rt F'‖ ^ 2 ≤ T.fp := norm_rt_sq_le hLF'.nonneg (T.E_le i k') hfp.le
  have hnA2 : ‖A2‖ ≤ T.fp * ‖Q0‖ := by
    have := norm_conj_le (rt F') (C.E k' Q0)
    rw [star_rt] at this
    calc ‖A2‖ ≤ ‖rt F'‖ ^ 2 * ‖C.E k' Q0‖ := this
      _ ≤ T.fp * ‖Q0‖ := mul_le_mul hrF'2 hEQ0 (norm_nonneg _) hfp.le
  have hFF' : ‖F - F'‖ ≤ (Aseq K Ξ N k' - 1) * T.fp := by
    refine le_trans (Cone.loc hA (T.cone i) k') ?_
    exact mul_le_mul_of_nonneg_left (T.norm_f_le i) (by linarith [hA k'])
  have hGGk : ‖G - Gk‖ ≤ (Aseq K Ξ N k - 1) * T.fp := by
    refine le_trans (Cone.loc hA (T.cone (i + j)) k) ?_
    exact mul_le_mul_of_nonneg_left (T.norm_f_le (i + j)) (by linarith [hA k])
  have hAk' : Aseq K Ξ N k' ≤ Aseq K Ξ N k := hS.tail.A_anti hS.K1 (by omega)
  have hsfm : 0 < Real.sqrt T.fm := Real.sqrt_pos.mpr hfm
  have hsq : Real.sqrt T.fm * Real.sqrt T.fm = T.fm := Real.mul_self_sqrt hfm.le
  have hratio := T.sqrt_ratio_le_B
  -- T1
  have hA12 : ‖A1 - A2‖ ≤ T.fp * C.lnorm k' Q0 +
      ‖Q0‖ * ((Aseq K Ξ N k' - 1) * T.fp) * (Real.sqrt T.fp / Real.sqrt T.fm) := by
    have e : A1 - A2 = rt F * (Q0 - C.E k' Q0) * rt F +
        (rt F * C.E k' Q0 * rt F - rt F' * C.E k' Q0 * rt F') := by
      simp only [A1, A2]; noncomm_ring
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · have := norm_conj_le (rt F) (Q0 - C.E k' Q0)
      rw [star_rt] at this
      exact le_trans this (mul_le_mul hrF2 le_rfl (norm_nonneg _) hfp.le)
    · refine le_trans (norm_sandwich_sub _ _ _) ?_
      have h1 : ‖rt F - rt F'‖ ≤ ‖F - F'‖ / (2 * Real.sqrt T.fm) := norm_rt_sub_le hLF hLF'
      calc ‖rt F - rt F'‖ * ‖C.E k' Q0‖ * (‖rt F‖ + ‖rt F'‖)
          ≤ (‖F - F'‖ / (2 * Real.sqrt T.fm)) * ‖Q0‖ * (Real.sqrt T.fp + Real.sqrt T.fp) := by
            gcongr
        _ = ‖Q0‖ * ‖F - F'‖ * (Real.sqrt T.fp / Real.sqrt T.fm) := by field_simp; ring
        _ ≤ _ := by gcongr
  have hT1 : ‖Λ⁻¹ • (irt G * T.Mseg i j (A1 - A2) * irt G)‖ ≤
      T.B ^ 2 * C.lnorm k' Q0 + T.B ^ 3 * (Aseq K Ξ N k' - 1) * ‖Q0‖ := by
    have hsa : IsSelfAdjoint (A1 - A2) := by
      have h1 : IsSelfAdjoint A1 := by
        show star (rt F * Q0 * rt F) = rt F * Q0 * rt F
        rw [star_mul, star_mul, star_rt, hQ0.star_eq, mul_assoc]
      have h2 : IsSelfAdjoint A2 := by
        show star (rt F' * C.E k' Q0 * rt F') = rt F' * C.E k' Q0 * rt F'
        rw [star_mul, star_mul, star_rt, ((C.E k').sa hQ0).star_eq, mul_assoc]
      exact h1.sub h2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
    have h1 := norm_conj_le (irt G) (T.Mseg i j (A1 - A2))
    rw [star_irt] at h1
    have h2 := T.norm_Mseg_sa i j hsa
    calc Λ⁻¹ * ‖irt G * T.Mseg i j (A1 - A2) * irt G‖
        ≤ Λ⁻¹ * (T.fm⁻¹ * (T.B * Λ * ‖A1 - A2‖)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul hnG h2 (norm_nonneg _)
            (inv_nonneg.mpr hfm.le))) (inv_nonneg.mpr hΛ.le)
      _ = T.B / T.fm * ‖A1 - A2‖ := by field_simp
      _ ≤ T.B / T.fm * (T.fp * C.lnorm k' Q0 +
            ‖Q0‖ * ((Aseq K Ξ N k' - 1) * T.fp) * T.B) := by
          gcongr
          refine le_trans hA12 (add_le_add le_rfl ?_)
          have : 0 ≤ ‖Q0‖ * ((Aseq K Ξ N k' - 1) * T.fp) := by
            have := hA k'; have := norm_nonneg Q0
            have : 0 ≤ Aseq K Ξ N k' - 1 := by linarith
            positivity
          exact mul_le_mul_of_nonneg_left hratio this
      _ = T.B ^ 2 * C.lnorm k' Q0 + T.B ^ 3 * (Aseq K Ξ N k' - 1) * ‖Q0‖ := by
          simp only [B]; field_simp
  -- T2
  have htel := T.telescope hS k hk j i A2
  have hT2 : ‖Λ⁻¹ • (irt G * (T.Mseg i j A2 - Zr) * irt G)‖ ≤
      8 * T.B ^ 3 / T.Lm * Ssum Ξ N k * ‖Q0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
    have h1 := norm_conj_le (irt G) (T.Mseg i j A2 - Zr)
    rw [star_irt] at h1
    calc Λ⁻¹ * ‖irt G * (T.Mseg i j A2 - Zr) * irt G‖
        ≤ Λ⁻¹ * (T.fm⁻¹ * (8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * Λ * (T.fp * ‖Q0‖))) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hΛ.le)
          refine le_trans h1 (mul_le_mul hnG (le_trans htel.1 ?_) (norm_nonneg _)
            (inv_nonneg.mpr hfm.le))
          exact mul_le_mul_of_nonneg_left hnA2 (by positivity)
      _ = 8 * T.B ^ 3 / T.Lm * Ssum Ξ N k * ‖Q0‖ := by simp only [B]; field_simp
  -- T3
  have hT3 : ‖Λ⁻¹ • (irt G * Zr * irt G - irt Gk * Zr * irt Gk)‖ ≤
      4 * T.B ^ 3 * (Aseq K Ξ N k - 1) * ‖Q0‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)]
    have h1 := norm_sandwich_sub (irt G) (irt Gk) Zr
    have h2 := norm_irt_sub_le hLG hLGk
    have hZ : ‖Zr‖ ≤ 4 * T.B * Λ * (T.fp * ‖Q0‖) := le_trans htel.2 (by gcongr)
    calc Λ⁻¹ * ‖irt G * Zr * irt G - irt Gk * Zr * irt Gk‖
        ≤ Λ⁻¹ * ((‖G - Gk‖ / (2 * Real.sqrt T.fm) * ((Real.sqrt T.fm)⁻¹ * (Real.sqrt T.fm)⁻¹)) *
            (4 * T.B * Λ * (T.fp * ‖Q0‖)) * ((Real.sqrt T.fm)⁻¹ + (Real.sqrt T.fm)⁻¹)) := by
          gcongr
          exact le_trans h1 (mul_le_mul (mul_le_mul h2 hZ (norm_nonneg _) (by positivity))
            (add_le_add hnG1 hnGk1) (by positivity) (by positivity))
      _ = 4 * T.B * T.fp * ‖Q0‖ * ‖G - Gk‖ / (T.fm * T.fm) := by
          field_simp
          rw [show Real.sqrt T.fm ^ 4 = (Real.sqrt T.fm * Real.sqrt T.fm) ^ 2 by ring, hsq]
          ring
      _ ≤ 4 * T.B * T.fp * ‖Q0‖ * ((Aseq K Ξ N k - 1) * T.fp) / (T.fm * T.fm) := by gcongr
      _ = 4 * T.B ^ 3 * (Aseq K Ξ N k - 1) * ‖Q0‖ := by simp only [B]; field_simp
  -- assemble
  have htot : ‖T.Pseg i j Q0 - L‖ ≤ T.B ^ 2 * C.lnorm k' Q0 + T.B ^ 3 * (Aseq K Ξ N k' - 1) * ‖Q0‖ +
      8 * T.B ^ 3 / T.Lm * Ssum Ξ N k * ‖Q0‖ + 4 * T.B ^ 3 * (Aseq K Ξ N k - 1) * ‖Q0‖ := by
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
      (add_le_add hT1 hT2)) hT3)
  have hl := C.lnorm_le_two_mul (T.Pseg i j Q0) hLmem
  have hB3 : 0 ≤ T.B ^ 3 := by positivity
  have hnQ := norm_nonneg Q0
  have h1 : T.B ^ 3 * (Aseq K Ξ N k' - 1) * ‖Q0‖ ≤ T.B ^ 3 * (Aseq K Ξ N k - 1) * ‖Q0‖ := by
    gcongr
  have e : T.gam k * (2 * ‖Q0‖) = 2 * (5 * (T.B ^ 3 * (Aseq K Ξ N k - 1) * ‖Q0‖)) +
      2 * (8 * T.B ^ 3 / T.Lm * Ssum Ξ N k * ‖Q0‖) := by unfold gam; ring
  linarith

/-- **Decoupling** (abstract contraction lemma, item 5, for the segments `𝓜^{(i,j)}`). -/
theorem decouple (hS : Standing Ξ N ℓ K) (i j k : ℕ) (W Y : 𝔄) :
    ‖T.Mseg i j (W * C.T (k + j * N) Y) - T.Mseg i j W * C.T k Y‖ ≤
      16 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * (‖W‖ * ‖Y‖) := by
  have hB := T.B_pos
  have hB1 := T.one_le_B
  have hLm := T.Lm_pos
  have hΛ := T.Lam_pos i j
  have hS0 := hS.tail.S_nonneg k
  have hWY : ‖W * C.T (k + j * N) Y‖ ≤ ‖W‖ * ‖Y‖ := by
    refine le_trans (norm_mul_le _ _) (by rw [C.T_norm])
  have hTY : ‖C.T k Y‖ = ‖Y‖ := C.T_norm k Y
  by_cases hk : 4 * T.B * Ssum Ξ N k / T.Lm ≤ 1
  · have h1 := (T.telescope hS k hk j i (W * C.T (k + j * N) Y)).1
    have h2 := (T.telescope hS k hk j i W).1
    have e : T.Mseg i j (W * C.T (k + j * N) Y) - T.Mseg i j W * C.T k Y =
        (T.Mseg i j (W * C.T (k + j * N) Y) - T.Rseg i j k (W * C.T (k + j * N) Y)) -
          (T.Mseg i j W - T.Rseg i j k W) * C.T k Y := by
      rw [T.Rseg_factor, sub_mul]; abel
    rw [e]
    calc _ ≤ ‖T.Mseg i j (W * C.T (k + j * N) Y) - T.Rseg i j k (W * C.T (k + j * N) Y)‖ +
          ‖T.Mseg i j W - T.Rseg i j k W‖ * ‖C.T k Y‖ := by
          refine le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * (‖W‖ * ‖Y‖) +
          8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * ‖W‖ * ‖Y‖ := by
          rw [hTY]
          refine add_le_add (le_trans h1 ?_) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left hWY (by positivity)
      _ = _ := by ring
  · push Not at hk
    have h1 := T.norm_Mseg i j (W * C.T (k + j * N) Y)
    have h2 := T.norm_Mseg i j W
    have h3 : 4 * T.B ≤ 16 * T.B ^ 2 / T.Lm * Ssum Ξ N k := by
      have e : 16 * T.B ^ 2 / T.Lm * Ssum Ξ N k = 4 * T.B * (4 * T.B * Ssum Ξ N k / T.Lm) := by
        field_simp; ring
      rw [e]; nlinarith
    calc _ ≤ ‖T.Mseg i j (W * C.T (k + j * N) Y)‖ + ‖T.Mseg i j W‖ * ‖C.T k Y‖ :=
          le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ 2 * T.B * T.Lam i j * (‖W‖ * ‖Y‖) + 2 * T.B * T.Lam i j * ‖W‖ * ‖Y‖ := by
          rw [hTY]
          refine add_le_add (le_trans h1 ?_) (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left hWY (by positivity)
      _ = 4 * T.B * T.Lam i j * (‖W‖ * ‖Y‖) := by ring
      _ ≤ _ := by
          have := mul_nonneg hΛ.le (mul_nonneg (norm_nonneg W) (norm_nonneg Y))
          have := mul_le_mul_of_nonneg_right h3 this
          linarith [show 16 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * (‖W‖ * ‖Y‖) =
            16 * T.B ^ 2 / T.Lm * Ssum Ξ N k * (T.Lam i j * (‖W‖ * ‖Y‖)) by ring,
            show 4 * T.B * T.Lam i j * (‖W‖ * ‖Y‖) = 4 * T.B * (T.Lam i j * (‖W‖ * ‖Y‖)) by ring]

end Tilt

end QTO
