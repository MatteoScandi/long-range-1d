import QTO.Cone

/-!
# The Ruelle cone is invariant under maps of QBP type

Constants: `D = 4K⁴`, `c = 2K²D⁴`, `S_N(k) = Σ_{s≥0} Ξ(k+sN)`, `A_k = min{D, exp(c S_N(k))}`.
The cone is taken in operator form, `C(A) = {Q ≥ 0 : A_k^{-1} 𝔼_k Q ≤ Q ≤ A_k 𝔼_k Q ∀k}`.

Standing hypothesis: `K²D² Ξ(ℓ) ≤ 1/4` and `A_m² ≤ 2`, `m = N − ℓ − 1`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-- `D = 4K⁴`. -/
def Dc (K : ℝ) : ℝ := 4 * K ^ 4
/-- `c = 2K²D⁴`. -/
def cc (K : ℝ) : ℝ := 2 * K ^ 2 * Dc K ^ 4
/-- `S_N(k) = Σ_{s ≥ 0} Ξ(k + sN)`. -/
def Ssum (Ξ : ℕ → ℝ) (N k : ℕ) : ℝ := ∑' s : ℕ, Ξ (k + s * N)
/-- `A_k = min{D, exp(c S_N(k))}`. -/
def Aseq (K : ℝ) (Ξ : ℕ → ℝ) (N k : ℕ) : ℝ := min (Dc K) (Real.exp (cc K * Ssum Ξ N k))

/-- Hypotheses on the tail function `Ξ`. -/
structure TailFn (Ξ : ℕ → ℝ) (N : ℕ) : Prop where
  nonneg : ∀ x, 0 ≤ Ξ x
  anti : Antitone Ξ
  summ : ∀ k, Summable (fun s : ℕ => Ξ (k + s * N))

namespace TailFn

variable {Ξ : ℕ → ℝ} {N : ℕ} (hΞ : TailFn Ξ N)
include hΞ

lemma S_nonneg (k : ℕ) : 0 ≤ Ssum Ξ N k := tsum_nonneg fun s => hΞ.nonneg _

lemma le_S (k : ℕ) : Ξ k ≤ Ssum Ξ N k := by
  have := (hΞ.summ k).le_tsum 0 (fun s _ => hΞ.nonneg _)
  simpa [Ssum] using this

lemma S_step (k : ℕ) : Ssum Ξ N k = Ξ k + Ssum Ξ N (k + N) := by
  unfold Ssum
  rw [(hΞ.summ k).tsum_eq_zero_add]
  congr 1
  · simp
  · congr 1; ext s; congr 1; ring

lemma S_anti : Antitone (Ssum Ξ N) := by
  intro k k' h
  exact (hΞ.summ k').tsum_le_tsum (fun s => hΞ.anti (by omega)) (hΞ.summ k)

lemma S_le_add (k j : ℕ) : Ssum Ξ N (k + j * N) ≤ Ssum Ξ N k := hΞ.S_anti (by omega)

end TailFn

lemma Dc_pos {K : ℝ} (hK : 1 ≤ K) : 0 < Dc K := by unfold Dc; positivity
lemma one_le_Dc {K : ℝ} (hK : 1 ≤ K) : 1 ≤ Dc K := by
  unfold Dc; nlinarith [pow_le_pow_left₀ (zero_le_one) hK 4, one_le_pow₀ (n := 4) hK]
lemma cc_pos {K : ℝ} (hK : 1 ≤ K) : 0 < cc K := by
  unfold cc; have := Dc_pos hK; positivity

namespace TailFn

variable {Ξ : ℕ → ℝ} {N : ℕ} (hΞ : TailFn Ξ N) {K : ℝ}
include hΞ

lemma one_le_A (hK : 1 ≤ K) (k : ℕ) : 1 ≤ Aseq K Ξ N k :=
  le_min (one_le_Dc hK) (Real.one_le_exp (mul_nonneg (cc_pos hK).le (hΞ.S_nonneg k)))

lemma A_le_D (k : ℕ) : Aseq K Ξ N k ≤ Dc K := min_le_left _ _

lemma A_le_exp (k : ℕ) : Aseq K Ξ N k ≤ Real.exp (cc K * Ssum Ξ N k) := min_le_right _ _

lemma A_anti (hK : 1 ≤ K) : Antitone (Aseq K Ξ N) := by
  intro k k' h
  unfold Aseq
  apply min_le_min le_rfl
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (hΞ.S_anti h) (cc_pos hK).le

lemma A_pos (hK : 1 ≤ K) (k : ℕ) : 0 < Aseq K Ξ N k := lt_of_lt_of_le one_pos (hΞ.one_le_A hK k)

end TailFn

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- The Ruelle cone, in operator form. -/
def Cone (C : Chain 𝔄) (A : ℕ → ℝ) : Set 𝔄 :=
  {Q | 0 ≤ Q ∧ ∀ k, (A k)⁻¹ • C.E k Q ≤ Q ∧ Q ≤ A k • C.E k Q}

namespace Cone

variable {C : Chain 𝔄} {A : ℕ → ℝ} (hA : ∀ k, 1 ≤ A k)
include hA

lemma zero_mem : (0 : 𝔄) ∈ Cone C A := ⟨le_rfl, fun k => by simp⟩

lemma smul_mem {Q : 𝔄} (hQ : Q ∈ Cone C A) {r : ℝ} (hr : 0 ≤ r) : r • Q ∈ Cone C A := by
  refine ⟨smul_nonneg hr hQ.1, fun k => ⟨?_, ?_⟩⟩
  · rw [PMap.map_smul_real, smul_comm]; exact smul_mono (hQ.2 k).1 hr
  · rw [PMap.map_smul_real, smul_comm]; exact smul_mono (hQ.2 k).2 hr

/-- The basic two-sided bounds from the `k = 0` constraint. -/
lemma bounds {Q : 𝔄} (hQ : Q ∈ Cone C A) :
    C.E 0 Q = sc (C.tr Q).re ∧ 0 ≤ (C.tr Q).re ∧ sc ((C.tr Q).re / A 0) ≤ Q ∧
      Q ≤ sc (A 0 * (C.tr Q).re) ∧ ‖Q‖ ≤ A 0 * (C.tr Q).re := by
  set t := (C.tr Q).re
  have hE := C.E0_scalar hQ.1.isSelfAdjoint
  have ht : 0 ≤ t := by
    have := (C.E 0).map_nonneg hQ.1
    rw [hE, ← sc_zero] at this; exact sc_le_sc_iff.mp this
  have h1 := (hQ.2 0).1
  have h2 := (hQ.2 0).2
  rw [hE, smul_sc] at h1 h2
  refine ⟨hE, ht, ?_, h2, ?_⟩
  · convert h1 using 2; simp only [t]; ring
  · refine le_trans (norm_mono hQ.1 h2) (le_trans (norm_sc_le _) ?_)
    rw [abs_of_nonneg (mul_nonneg (le_trans zero_le_one (hA 0)) ht)]

lemma low {Q : 𝔄} (hQ : Q ∈ Cone C A) : sc (‖Q‖ / (A 0) ^ 2) ≤ Q := by
  obtain ⟨-, ht, h1, -, h3⟩ := bounds hA hQ
  refine le_trans (sc_le_sc ?_) h1
  have hA0 : 0 < A 0 := lt_of_lt_of_le one_pos (hA 0)
  rw [div_le_div_iff₀ (by positivity) hA0]
  nlinarith

lemma E_low {Q : 𝔄} (hQ : Q ∈ Cone C A) (k : ℕ) : sc (‖Q‖ / (A 0) ^ 2) ≤ C.E k Q := by
  have := (C.E k).mono (low hA hQ)
  rwa [C.E_sc] at this

/-- Locality of cone elements: `‖Q − 𝔼_k Q‖ ≤ (A_k − 1) ‖𝔼_k Q‖ ≤ (A_k − 1)‖Q‖`. -/
lemma loc {Q : 𝔄} (hQ : Q ∈ Cone C A) (k : ℕ) : ‖Q - C.E k Q‖ ≤ (A k - 1) * ‖Q‖ := by
  have hAk := hA k
  have hE0 : 0 ≤ C.E k Q := (C.E k).map_nonneg hQ.1
  have h1 := (hQ.2 k).1
  have h2 := (hQ.2 k).2
  have up : Q - C.E k Q ≤ (A k - 1) • C.E k Q := by
    rw [sub_smul, one_smul]; exact sub_le_sub_right h2 _
  have lo : -((A k - 1) • C.E k Q) ≤ Q - C.E k Q := by
    have : -((A k - 1) • C.E k Q) ≤ ((A k)⁻¹ - 1) • C.E k Q := by
      rw [← neg_smul]
      apply smul_mono_left hE0
      have : 0 < A k := by linarith
      have : (A k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAk
      have hpos : 0 < A k := by linarith
      have hinv : A k * (A k)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      have : 1 - (A k)⁻¹ ≤ A k - 1 := by
        have h3 : (A k - 1) * (A k - 1) ≥ 0 := mul_self_nonneg _
        have h4 : (A k)⁻¹ * ((A k - 1) * (A k - 1)) ≥ 0 :=
          mul_nonneg (inv_nonneg.mpr hpos.le) h3
        have : (A k)⁻¹ * ((A k - 1) * (A k - 1)) = A k - 2 + (A k)⁻¹ := by
          field_simp; ring
        linarith
      linarith
    refine le_trans this ?_
    rw [sub_smul, one_smul]; exact sub_le_sub_right h1 _
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le lo up (hQ.1.isSelfAdjoint.sub hE0.isSelfAdjoint)
  rw [norm_neg, max_self, norm_smul, Real.norm_of_nonneg (by linarith)] at hn
  refine le_trans hn (mul_le_mul_of_nonneg_left ?_ (by linarith))
  -- `‖𝔼_k Q‖ ≤ ‖Q‖`
  exact C.E_norm k Q

lemma isClosed : IsClosed (Cone C A) := by
  have hc : ∀ k, Continuous (C.E k) := fun k =>
    AddMonoidHomClass.continuous_of_bound (C.E k).toLin 1 (fun X => by rw [one_mul]; exact C.E_norm k X)
  have h0 : IsClosed {Q : 𝔄 | 0 ≤ Q} := CStarAlgebra.isClosed_nonneg
  have : Cone C A = {Q : 𝔄 | 0 ≤ Q} ∩ ⋂ k, ({Q : 𝔄 | (A k)⁻¹ • C.E k Q ≤ Q} ∩
      {Q : 𝔄 | Q ≤ A k • C.E k Q}) := by
    ext Q; simp [Cone]
  rw [this]
  refine h0.inter (isClosed_iInter fun k => (isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_))
  · exact ((hc k).const_smul _)
  · exact continuous_id
  · exact continuous_id
  · exact ((hc k).const_smul _)

end Cone

/-! ### Cone invariance -/

/-- The standing hypothesis (H). -/
structure Standing (Ξ : ℕ → ℝ) (N ℓ : ℕ) (K : ℝ) : Prop where
  K1 : 1 ≤ K
  hℓ : ℓ + 1 ≤ N
  tail : TailFn Ξ N
  hΞℓ : K ^ 2 * Dc K ^ 2 * Ξ ℓ ≤ 1 / 4
  hAm : Aseq K Ξ N (N - ℓ - 1) ^ 2 ≤ 2

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (q : QBPType C N ℓ K Ξ)

/-- Scalar comparison: if `c₁ ≤ X ≤ c₂` with `c₂ ≤ D c₁`, then `X` satisfies the cone constraint
with constant `D` at every level. -/
lemma cone_of_scalar_bounds {X : 𝔄} {c₁ c₂ Dd : ℝ} (hc₁ : 0 < c₁) (hD : 0 < Dd)
    (h1 : sc c₁ ≤ X) (h2 : X ≤ sc c₂) (h12 : c₂ ≤ Dd * c₁) (k : ℕ) :
    Dd⁻¹ • C.E k X ≤ X ∧ X ≤ Dd • C.E k X := by
  have e1 : sc c₁ ≤ C.E k X := by have := (C.E k).mono h1; rwa [C.E_sc] at this
  have e2 : C.E k X ≤ sc c₂ := by have := (C.E k).mono h2; rwa [C.E_sc] at this
  constructor
  · calc Dd⁻¹ • C.E k X ≤ Dd⁻¹ • sc c₂ := smul_mono e2 (inv_nonneg.mpr hD.le)
      _ = sc (Dd⁻¹ * c₂) := smul_sc _ _
      _ ≤ sc c₁ := sc_le_sc (by rw [inv_mul_le_iff₀ hD]; linarith)
      _ ≤ X := h1
  · calc X ≤ sc c₂ := h2
      _ ≤ sc (Dd * c₁) := sc_le_sc h12
      _ = Dd • sc c₁ := (smul_sc _ _).symm
      _ ≤ Dd • C.E k X := smul_mono e1 hD.le

set_option maxHeartbeats 2000000 in
/-- **Cone invariance** (Lemma abstractCone / Lemma RuelleCone item 2). -/
theorem cone_invariant (hS : Standing Ξ N ℓ K) {Q : 𝔄} (hQ : Q ∈ Cone C (Aseq K Ξ N)) :
    q.M Q ∈ Cone C (Aseq K Ξ N) := by
  set A := Aseq K Ξ N with hAdef
  set D := Dc K with hDdef
  set c := cc K with hcdef
  have hA : ∀ k, 1 ≤ A k := hS.tail.one_le_A hS.K1
  have hK : 1 ≤ K := hS.K1
  have hK0 : 0 < K := by linarith
  have hZ := C.Z_pos N
  have hD1 : 1 ≤ D := one_le_Dc hK
  have hDpos : 0 < D := by linarith
  have hA0D : A 0 ≤ D := hS.tail.A_le_D 0
  have hA0pos : 0 < A 0 := by linarith [hA 0]
  have hΞ0 : ∀ x, 0 ≤ Ξ x := hS.tail.nonneg
  obtain ⟨hE0, ht, hlo, hup, hnorm⟩ := Cone.bounds hA hQ
  set t := (C.tr Q).re with htdef
  rcases ht.eq_or_lt with ht0 | htpos
  · have hQ0 : Q = 0 := by
      have : ‖Q‖ ≤ 0 := by rw [← ht0, mul_zero] at hnorm; exact hnorm
      exact norm_le_zero_iff.mp this
    rw [hQ0, PMap.map_zero]; exact Cone.zero_mem hA
  have hMQ0 : 0 ≤ q.M Q := q.M.map_nonneg hQ.1
  refine ⟨hMQ0, fun k => ?_⟩
  have hK2 : 0 < K ^ 2 := by positivity
  ------------------------------------------------------------------
  -- the bound with constant `D`
  ------------------------------------------------------------------
  have hDbound : D⁻¹ • C.E k (q.M Q) ≤ q.M Q ∧ q.M Q ≤ D • C.E k (q.M Q) := by
    set m := N - ℓ - 1 with hmdef
    set Y := C.E m Q with hYdef
    have hY : Y ∈ C.loc (I1 m) := C.E_mem m Q
    have hY0 : 0 ≤ Y := (C.E m).map_nonneg hQ.1
    have hYlo : sc (t / A 0) ≤ Y := by have := (C.E m).mono hlo; rwa [C.E_sc] at this
    have hYn : ‖Y‖ ≤ A 0 * t := le_trans (C.E_norm m Q) hnorm
    obtain ⟨x, hx0, hx⟩ := C.Sl_scalar_nonneg N (C.loc_I1_mono (by omega) hY) hY0
    have hxlo : C.Z N * (t / A 0) ≤ x := by
      have := (C.Sl N).mono hYlo
      rw [PMap.map_sc, C.Sl_one, smul_sc, hx] at this
      have := sc_le_sc_iff.mp this; linarith
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxlo
    obtain ⟨hF2lo, hF2up⟩ := q.F2 hS.hℓ hY hY0 hx
    have hF3 := q.F3l hK0 Y
    set e := C.Z N * Ξ ℓ * ‖Y‖ with hedef
    have hu : Ξ ℓ * A 0 ^ 2 ≤ 1 / (4 * K ^ 2) := by
      have h1 : Ξ ℓ * A 0 ^ 2 ≤ Ξ ℓ * D ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0pos.le hA0D 2) (hΞ0 ℓ)
      have h2 := hS.hΞℓ
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have he : e ≤ Ξ ℓ * A 0 ^ 2 * x := by
      have h1 : C.Z N * t ≤ A 0 * x := by
        have := hxlo; rw [mul_div_assoc', div_le_iff₀ hA0pos] at this; linarith
      calc e = Ξ ℓ * (C.Z N * ‖Y‖) := by rw [hedef]; ring
        _ ≤ Ξ ℓ * (C.Z N * (A 0 * t)) := by gcongr; exact hΞ0 ℓ
        _ = Ξ ℓ * A 0 * (C.Z N * t) := by ring
        _ ≤ Ξ ℓ * A 0 * (A 0 * x) := by gcongr; exact mul_nonneg (hΞ0 ℓ) hA0pos.le
        _ = _ := by ring
    have hMYsa : IsSelfAdjoint (q.M Y) := q.M.sa hY0.isSelfAdjoint
    have hMlYsa : IsSelfAdjoint (q.Ml Y) := q.Ml.sa hY0.isSelfAdjoint
    have hMYlo : sc ((K ^ 2)⁻¹ * x - e) ≤ q.M Y := by
      have := sub_le_of_norm_sub hMYsa hMlYsa hF3
      rw [sc_sub]; exact le_trans (sub_le_sub hF2lo le_rfl) this
    have hMYup : q.M Y ≤ sc (K ^ 2 * x + e) := by
      have := le_add_of_norm_sub hMYsa hMlYsa hF3
      rw [sc_add]; exact le_trans this (add_le_add hF2up le_rfl)
    set Am := A m
    have hAm1 : 1 ≤ Am := hA m
    have hAm2 : Am ^ 2 ≤ 2 := hS.hAm
    have hQm1 := (hQ.2 m).1
    have hQm2 := (hQ.2 m).2
    have hlowMQ : sc (Am⁻¹ * ((K ^ 2)⁻¹ * x - e)) ≤ q.M Q := by
      have h1 := q.M.mono hQm1
      rw [PMap.map_smul_real] at h1
      refine le_trans ?_ h1
      rw [← smul_sc]; exact smul_mono hMYlo (inv_nonneg.mpr (by linarith))
    have hupMQ : q.M Q ≤ sc (Am * (K ^ 2 * x + e)) := by
      have h1 := q.M.mono hQm2
      rw [PMap.map_smul_real] at h1
      refine le_trans h1 ?_
      rw [← smul_sc]; exact smul_mono hMYup (by linarith)
    have hpos1 : 0 < (K ^ 2)⁻¹ * x - e := by
      have : e ≤ x / (4 * K ^ 2) := by
        calc e ≤ Ξ ℓ * A 0 ^ 2 * x := he
          _ ≤ 1 / (4 * K ^ 2) * x := by gcongr
          _ = x / (4 * K ^ 2) := by ring
      have : (K ^ 2)⁻¹ * x - x / (4 * K ^ 2) = 3 * x / (4 * K ^ 2) := by field_simp; ring
      have : 0 < 3 * x / (4 * K ^ 2) := by positivity
      linarith
    refine QBPType.cone_of_scalar_bounds (C := C) (mul_pos (inv_pos.mpr (by linarith)) hpos1) hDpos hlowMQ hupMQ ?_ k
    -- `c₂ ≤ D c₁`
    have hex : e ≤ x / (4 * K ^ 2) := by
      calc e ≤ Ξ ℓ * A 0 ^ 2 * x := he
        _ ≤ 1 / (4 * K ^ 2) * x := by gcongr
        _ = x / (4 * K ^ 2) := by ring
    have hAm0 : 0 < Am := by linarith
    rw [show D * (Am⁻¹ * ((K ^ 2)⁻¹ * x - e)) = Am⁻¹ * (D * ((K ^ 2)⁻¹ * x - e)) by ring]
    rw [le_inv_mul_iff₀ hAm0]
    have h1 : Am * (Am * (K ^ 2 * x + e)) ≤ 2 * (K ^ 2 * x + x / (4 * K ^ 2)) := by
      have : Am * (Am * (K ^ 2 * x + e)) = Am ^ 2 * (K ^ 2 * x + e) := by ring
      rw [this]
      have he0 : 0 ≤ e := by rw [hedef]; have := hΞ0 ℓ; positivity
      calc Am ^ 2 * (K ^ 2 * x + e) ≤ 2 * (K ^ 2 * x + e) :=
            mul_le_mul_of_nonneg_right hAm2 (by positivity)
        _ ≤ _ := by linarith
    have h2 : 3 * K ^ 2 * x ≤ D * ((K ^ 2)⁻¹ * x - e) := by
      have : D * ((K ^ 2)⁻¹ * x - x / (4 * K ^ 2)) = 3 * K ^ 2 * x := by
        rw [hDdef, Dc]; field_simp; ring
      rw [← this]; gcongr
    have h3 : 2 * (K ^ 2 * x + x / (4 * K ^ 2)) ≤ 3 * K ^ 2 * x := by
      have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
      have : x / (4 * K ^ 2) ≤ K ^ 2 * x / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    linarith
  ------------------------------------------------------------------
  -- case split on which term realises the minimum
  ------------------------------------------------------------------
  by_cases hbr : D ≤ Real.exp (c * Ssum Ξ N k)
  · have hAk : A k = D := min_eq_left hbr
    rw [hAk]; exact hDbound
  push Not at hbr
  have hAk : A k = Real.exp (c * Ssum Ξ N k) := min_eq_right hbr.le
  rw [hAk]
  -- notation
  set Mr := q.Mr k
  set A' := A (N + k)
  have hA'1 : 1 ≤ A' := hA (N + k)
  have hA'D : A' ≤ D := hS.tail.A_le_D (N + k)
  have hA'exp : A' ≤ Real.exp (c * Ssum Ξ N (N + k)) := hS.tail.A_le_exp (N + k)
  have hA'pos : 0 < A' := by linarith
  have hstep : Ssum Ξ N k = Ξ k + Ssum Ξ N (k + N) := hS.tail.S_step k
  rw [show k + N = N + k by ring] at hstep
  set ε := C.Z N * Ξ k * ‖Q‖ with hεdef
  set w := Ξ k * K ^ 2 * A 0 ^ 2 with hwdef
  have hw0 : 0 ≤ w := by have := hΞ0 k; positivity
  have hwD : w ≤ Ξ k * K ^ 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0pos.le hA0D 2) (mul_nonneg (hΞ0 k) hK2.le)
  -- cone constraint at `N + k`, transported by `𝓜^→`
  have hEMr : C.E k (Mr Q) = Mr (C.E (N + k) Q) := q.E_Mr k k rfl Q
  have hMr1 : A'⁻¹ • C.E k (Mr Q) ≤ Mr Q := by
    rw [hEMr, ← PMap.map_smul_real]; exact Mr.mono (hQ.2 (N + k)).1
  have hMr2 : Mr Q ≤ A' • C.E k (Mr Q) := by
    rw [hEMr, ← PMap.map_smul_real]; exact Mr.mono (hQ.2 (N + k)).2
  -- comparison of `𝓜` and `𝓜^→`
  have hF3 : ‖q.M Q - Mr Q‖ ≤ ε := q.F3r hK0 k Q
  have hMsa : IsSelfAdjoint (q.M Q) := hMQ0.isSelfAdjoint
  have hMrsa : IsSelfAdjoint (Mr Q) := Mr.sa hQ.1.isSelfAdjoint
  have hc1 : q.M Q ≤ Mr Q + sc ε := le_add_of_norm_sub hMsa hMrsa hF3
  have hc2 : Mr Q - sc ε ≤ q.M Q := sub_le_of_norm_sub hMsa hMrsa hF3
  have hc3 : C.E k (Mr Q) ≤ C.E k (q.M Q) + sc ε := by
    have := (C.E k).mono (le_add_of_norm_sub (ε := ε) hMrsa hMsa (by rw [norm_sub_rev]; exact hF3))
    rwa [PMap.map_add, C.E_sc] at this
  have hc4 : C.E k (q.M Q) - sc ε ≤ C.E k (Mr Q) := by
    have := (C.E k).mono (sub_le_of_norm_sub (ε := ε) hMrsa hMsa (by rw [norm_sub_rev]; exact hF3))
    rwa [PMap.map_sub, C.E_sc] at this
  -- lower bound on `𝔼_k 𝓜 Q` and comparison with `ε`
  have hEMQ0 : 0 ≤ C.E k (q.M Q) := (C.E k).map_nonneg hMQ0
  have hεw : sc ε ≤ w • C.E k (q.M Q) := by
    have hl := Cone.low hA hQ
    have h1 := q.M.mono hl
    rw [PMap.map_sc] at h1
    have h2 := (Lmap_one_bounds (C := C) (N := N) q.dΨ).1
    have h3 : sc (‖Q‖ / A 0 ^ 2 * ((K ^ 2)⁻¹ * C.Z N)) ≤ q.M Q := by
      refine le_trans ?_ h1
      rw [← smul_sc]; exact smul_mono h2 (by positivity)
    have h4 := (C.E k).mono h3
    rw [C.E_sc] at h4
    calc sc ε = sc (w * (‖Q‖ / A 0 ^ 2 * ((K ^ 2)⁻¹ * C.Z N))) := by
          congr 1; rw [hεdef, hwdef]; field_simp
      _ = w • sc (‖Q‖ / A 0 ^ 2 * ((K ^ 2)⁻¹ * C.Z N)) := (smul_sc _ _).symm
      _ ≤ w • C.E k (q.M Q) := smul_mono h4 hw0
  have hcpos : 0 < c := cc_pos hK
  have hcK : 2 * K ^ 2 * D ^ 2 * D ^ 2 = c := by rw [hcdef, cc, ← hDdef]; ring
  constructor
  · -- lower bound
    have hcoef : (Real.exp (c * Ssum Ξ N k))⁻¹ ≤ A'⁻¹ - (A'⁻¹ + 1) * w := by
      set x := c * Ξ k
      have hx0 : 0 ≤ x := mul_nonneg hcpos.le (hΞ0 k)
      have hxS : x ≤ c * Ssum Ξ N k := mul_le_mul_of_nonneg_left (hS.tail.le_S k) hcpos.le
      have hexpx : D⁻¹ ≤ Real.exp (-x) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.mpr hxS) hbr.le)
      have h1e : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
        have := Real.add_one_le_exp x
        have hp := Real.exp_pos (-x)
        have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      have hA'inv : D⁻¹ ≤ A'⁻¹ := inv_anti₀ hA'pos hA'D
      have hkey : 2 * w ≤ A'⁻¹ * (1 - Real.exp (-x)) := by
        have h2 : D⁻¹ * (x * D⁻¹) ≤ A'⁻¹ * (1 - Real.exp (-x)) := by
          apply mul_le_mul hA'inv (le_trans (mul_le_mul_of_nonneg_left hexpx hx0) h1e)
            (by positivity) (by positivity)
        have h3 : 2 * w ≤ D⁻¹ * (x * D⁻¹) := by
          have : D⁻¹ * (x * D⁻¹) = 2 * K ^ 2 * D ^ 2 * Ξ k := by
            rw [show x = c * Ξ k from rfl, ← hcK]; field_simp
          rw [this]; nlinarith [hwD]
        linarith
      have hexpS : (Real.exp (c * Ssum Ξ N k))⁻¹ ≤ A'⁻¹ * Real.exp (-x) := by
        rw [hstep, mul_add, Real.exp_add, mul_inv, ← Real.exp_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hA'pos hA'exp) (Real.exp_pos _).le
      have hAinv1 : A'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA'1
      have h5 : (A'⁻¹ + 1) * w ≤ 2 * w := mul_le_mul_of_nonneg_right (by linarith) hw0
      have h6 : A'⁻¹ * (1 - Real.exp (-x)) = A'⁻¹ - A'⁻¹ * Real.exp (-x) := by ring
      linarith
    calc (Real.exp (c * Ssum Ξ N k))⁻¹ • C.E k (q.M Q)
        ≤ (A'⁻¹ - (A'⁻¹ + 1) * w) • C.E k (q.M Q) := smul_mono_left hEMQ0 hcoef
      _ = A'⁻¹ • C.E k (q.M Q) - (A'⁻¹ + 1) • (w • C.E k (q.M Q)) := by
          rw [sub_smul, smul_smul]
      _ ≤ A'⁻¹ • C.E k (q.M Q) - (A'⁻¹ + 1) • sc ε :=
          sub_le_sub le_rfl (smul_mono hεw (by positivity))
      _ = A'⁻¹ • (C.E k (q.M Q) - sc ε) - sc ε := by module
      _ ≤ A'⁻¹ • C.E k (Mr Q) - sc ε := sub_le_sub (smul_mono hc4 (by positivity)) le_rfl
      _ ≤ Mr Q - sc ε := sub_le_sub hMr1 le_rfl
      _ ≤ q.M Q := hc2
  · -- upper bound
    have hcoef : A' + (A' + 1) * w ≤ Real.exp (c * Ssum Ξ N k) := by
      have h1 : (A' + 1) * w ≤ c * Ξ k := by
        have : (A' + 1) * w ≤ (2 * D) * (Ξ k * K ^ 2 * D ^ 2) :=
          mul_le_mul (by linarith) hwD hw0 (by positivity)
        have : (2 * D) * (Ξ k * K ^ 2 * D ^ 2) ≤ c * Ξ k := by
          rw [← hcK]
          have : 0 ≤ Ξ k * K ^ 2 * D ^ 3 := by have := hΞ0 k; positivity
          nlinarith [hD1]
        linarith
      have h2 : A' + c * Ξ k ≤ A' * Real.exp (c * Ξ k) := by
        have := Real.add_one_le_exp (c * Ξ k)
        have : 0 ≤ c * Ξ k := mul_nonneg hcpos.le (hΞ0 k)
        nlinarith
      have h3 : A' * Real.exp (c * Ξ k) ≤ Real.exp (c * Ssum Ξ N k) := by
        rw [hstep, mul_add, Real.exp_add, mul_comm (Real.exp _) (Real.exp _)]
        exact mul_le_mul_of_nonneg_right hA'exp (Real.exp_pos _).le
      linarith
    calc q.M Q ≤ Mr Q + sc ε := hc1
      _ ≤ A' • C.E k (Mr Q) + sc ε := add_le_add hMr2 le_rfl
      _ ≤ A' • (C.E k (q.M Q) + sc ε) + sc ε := add_le_add (smul_mono hc3 (by positivity)) le_rfl
      _ = A' • C.E k (q.M Q) + (A' + 1) • sc ε := by module
      _ ≤ A' • C.E k (q.M Q) + (A' + 1) • (w • C.E k (q.M Q)) :=
          add_le_add le_rfl (smul_mono hεw (by positivity))
      _ = (A' + (A' + 1) * w) • C.E k (q.M Q) := by module
      _ ≤ Real.exp (c * Ssum Ξ N k) • C.E k (q.M Q) := smul_mono_left hEMQ0 hcoef

end QBPType

end QTO
