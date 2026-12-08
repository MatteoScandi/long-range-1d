import QTO.Model

/-!
# Thm. decayCorr: decay of correlations

For `X ∈ 𝒜_{[1,b]}` and any `Y`,

  `|ω(X T_{b+r}Y) − ω(X) ω(T_{b+r}Y)| ≤ Δ(r) ‖X‖ ‖Y‖`,   `Δ(r) = 3c₁ S_N(⌊r/2⌋) + 6 η_N(⌊r/2N⌋ − 1)`,

uniformly in `b`, both for `ω = ρ_H = ω^ℕ` and for the translation-invariant extension `ω^ℤ`.
Here `c₁ = 32K²D⁶` and `η_N` is the *forgetting coefficient*

  `η_N(n) = sup { ‖μ^{-j} L^j X − ρ_H(X) h_N‖ : X ∈ 𝒜_{[1,b]}, ‖X‖ ≤ 1, j ≥ ⌊b/N⌋ + 1 + n }`.

`Δ` is antitone and `Δ(r) → 0`.

The proof follows the manuscript, with the infinite-volume tilted map `P` (stationary family on `h`)
in place of the finite-volume maps `P̃_k` (the half-chain state is already `ρ_H`):

1. *Decoupling:* `ρ_H(W T_{k+jN} Y) ≈ ρ_H(μ^{-j}L^j(W) T_k Y)` up to `c₁ S_N(k)‖W‖‖Y‖`.
2. *Forgetting:* `‖μ^{-j}L^j X − ρ_H(X)h_N‖ ≤ osc(P^j(h^{-1/2}Xh^{-1/2}))`. After `⌊b/N⌋+1`
   steps the tilted observable has tails bounded by a *common* function
   `η(k) ∝ γ(k) + (A_k − 1)` (tail estimate of the contraction lemma together with the cone
   localisation of `h`), and the uniform decay of the spectral diameter gives `η_N(n) → 0`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- `osc(cW) ≤ c osc(W)` for `c ≥ 0`. -/
lemma osc_smul_le {W : 𝔄} (hW : IsSelfAdjoint W) {c : ℝ} (hc : 0 ≤ c) :
    osc (c • W) ≤ c * osc W := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨a, h1, h2⟩ := exists_osc_lt hW (by positivity : 0 < δ / (c + 1))
  have h1' := smul_mono h1 hc
  have h2' := smul_mono h2 hc
  rw [smul_sc] at h1' h2'
  have := osc_le h1' h2'
  have e : c * (a + osc W + δ / (c + 1)) - c * a = c * osc W + c * (δ / (c + 1)) := by ring
  have hlt : c * (δ / (c + 1)) < δ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma Chain.lnorm_smul (C : Chain 𝔄) (k : ℕ) (c : ℝ) (hc : 0 ≤ c) (W : 𝔄) :
    C.lnorm k (c • W) = c * C.lnorm k W := by
  unfold Chain.lnorm
  rw [PMap.map_smul_real, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- The stationary family does not depend on the starting index. -/
lemma hTilt_Pseg (n : ℕ) : ∀ i X, (q.hTilt hS hTH).Pseg i n X = (q.hTilt hS hTH).Pseg 0 n X := by
  induction n with
  | zero => intro i X; rfl
  | succ n ih => intro i X; rw [Tilt.Pseg_succ, Tilt.Pseg_succ, ih (i + 1), ih 1]; rfl

/-- The tilted observable `Z = h^{-1/2} X h^{-1/2}`. -/
def tiltObs (X : 𝔄) : 𝔄 := irt q.hvec * X * irt q.hvec

/-- `μ^{-n} L^n X = h^{1/2} P^n(Z) h^{1/2}`. -/
lemma Lhat_eq (n : ℕ) (X : 𝔄) :
    (q.mu ^ n)⁻¹ • q.Lit n X =
      rt q.hvec * (q.hTilt hS hTH).Pseg 0 n (q.tiltObs X) * rt q.hvec := by
  set T := q.hTilt hS hTH
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  set h := q.hvec
  have hrq : rt h * q.tiltObs X * rt h = X := by
    simp only [tiltObs]
    calc rt h * (irt h * X * irt h) * rt h = (rt h * irt h) * X * (irt h * rt h) := by noncomm_ring
      _ = X := by rw [rt_mul_irt hLB, irt_mul_rt hLB, one_mul, mul_one]
  rw [T.Pseg_formula]
  change _ = rt h * (((q.hTilt hS hTH).Lam 0 n)⁻¹ •
    (irt h * T.Mseg 0 n (rt h * q.tiltObs X * rt h) * irt h)) * rt h
  rw [q.hTilt_Lam, hrq, q.Mseg_eq_Lit T (fun _ => rfl), mul_smul_comm, smul_mul_assoc]
  congr 1
  calc q.Lit n X = (rt h * irt h) * q.Lit n X * (irt h * rt h) := by
        rw [rt_mul_irt hLB, irt_mul_rt hLB, one_mul, mul_one]
    _ = _ := by noncomm_ring

lemma tiltObs_sa {X : 𝔄} (hX : IsSelfAdjoint X) : IsSelfAdjoint (q.tiltObs X) := by
  unfold tiltObs
  have := hX.conjugate (irt q.hvec)
  rwa [star_irt] at this

lemma norm_tiltObs_le (X : 𝔄) : ‖q.tiltObs X‖ ≤ Dc K ^ 2 * ‖X‖ := by
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  have hD := Dc_pos hS.K1
  have h1 := norm_irt_sq_le hLB
  rw [inv_inv] at h1
  unfold tiltObs
  have := norm_conj_le (irt q.hvec) X
  rw [star_irt] at this
  exact le_trans this (by gcongr)

/-- **Forgetting bound.** For self-adjoint `X`, `‖μ^{-j} L^j X − ρ_H(X) h_N‖ ≤ osc(P^j Z)`. -/
lemma forget_le_osc {X : 𝔄} (hX : IsSelfAdjoint X) (j : ℕ) :
    ‖(q.mu ^ j)⁻¹ • q.Lit j X - q.rhoH hS hTH X • q.hN hS hTH‖ ≤
      osc ((q.hTilt hS hTH).Pseg 0 j (q.tiltObs X)) := by
  set T := q.hTilt hS hTH
  obtain ⟨hc, -, hLB, hle, -⟩ := q.hvec_spec hS hTH
  set W := T.Pseg 0 j (q.tiltObs X)
  have hW : IsSelfAdjoint W := (T.Pseg 0 j).sa (q.tiltObs_sa hS hTH hX)
  have hrt : ‖rt q.hvec‖ ^ 2 ≤ 1 := norm_rt_sq_le hc.1 hle zero_le_one
  have hstep : ∀ m, ‖(q.mu ^ (j + m))⁻¹ • q.Lit (j + m) X - (q.mu ^ j)⁻¹ • q.Lit j X‖ ≤ osc W := by
    intro m
    rw [q.Lhat_eq hS hTH, q.Lhat_eq hS hTH, T.Pseg_add, zero_add, q.hTilt_Pseg hS hTH m j]
    have e : rt q.hvec * T.Pseg 0 m W * rt q.hvec - rt q.hvec * W * rt q.hvec =
        star (rt q.hvec) * (T.Pseg 0 m W - W) * rt q.hvec := by
      rw [star_rt]; noncomm_ring
    rw [e]
    refine le_trans (norm_conj_le _ _) ?_
    have := (T.Pseg 0 m).norm_sub_le_osc (T.Pseg_one 0 m) hW
    calc ‖rt q.hvec‖ ^ 2 * ‖T.Pseg 0 m W - W‖ ≤ 1 * osc W :=
          mul_le_mul hrt this (norm_nonneg _) zero_le_one
      _ = osc W := one_mul _
  have hlim := (q.loc3 hS hTH X).comp (tendsto_atTop_mono (fun m => Nat.le_add_left m j) tendsto_id)
  have hlim' : Tendsto (fun m => ‖(q.mu ^ (j + m))⁻¹ • q.Lit (j + m) X - (q.mu ^ j)⁻¹ • q.Lit j X‖)
      atTop (𝓝 ‖q.rhoH hS hTH X • q.hN hS hTH - (q.mu ^ j)⁻¹ • q.Lit j X‖) :=
    (hlim.sub_const _).norm
  rw [norm_sub_rev]
  exact le_of_tendsto' hlim' hstep

/-- Localisation of the tilted observable: for `X ∈ 𝒜_{[1,b]}` and `k' ≥ b`,
`‖Z − 𝔼_{k'} Z‖ ≤ 2D⁴ (A_{k'} − 1) ‖X‖`. -/
lemma lnorm_tiltObs {b k' : ℕ} (hbk : b ≤ k') {X : 𝔄} (hX : X ∈ C.loc (I1 b)) :
    C.lnorm k' (q.tiltObs X) ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N k' - 1) * ‖X‖ := by
  obtain ⟨hc, hn, hLB, -, -⟩ := q.hvec_spec hS hTH
  have hA := hS.tail.one_le_A hS.K1
  have hD := Dc_pos hS.K1
  set h := q.hvec
  set e := C.E k' h
  have hLBe : LB (Dc K ^ 2)⁻¹ e := by
    refine ⟨hLB.pos, (C.E k').sa hLB.sa, ?_⟩
    have := (C.E k').mono hLB.le
    rwa [C.E_sc] at this
  have hmem : irt e * X * irt e ∈ C.loc (I1 k') :=
    C.mul_mem (C.mul_mem (irt_mem (C.loc_closed _) (C.E_mem k' h)) (C.loc_I1_mono hbk hX))
      (irt_mem (C.loc_closed _) (C.E_mem k' h))
  have h1 := C.lnorm_le_two_mul (k := k') (q.tiltObs X) hmem
  have hhe : ‖h - e‖ ≤ Aseq K Ξ N k' - 1 := by
    have := Cone.loc hA hc k'; rwa [hn, mul_one] at this
  have hsq : Real.sqrt (Dc K ^ 2)⁻¹ = (Dc K)⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hD.le]
  have hirt := norm_irt_sub_le hLB hLBe
  rw [hsq, inv_inv] at hirt
  have hn1 : ‖irt h‖ ≤ Dc K := by have := norm_irt_le hLB; rwa [hsq, inv_inv] at this
  have hn2 : ‖irt e‖ ≤ Dc K := by have := norm_irt_le hLBe; rwa [hsq, inv_inv] at this
  have h2 := norm_conj_sub_le (irt h) (irt e) X
  rw [star_irt, star_irt] at h2
  have hA1 := hA k'
  calc C.lnorm k' (q.tiltObs X) ≤ 2 * ‖q.tiltObs X - irt e * X * irt e‖ := h1
    _ ≤ 2 * (‖irt h - irt e‖ * ‖X‖ * (‖irt h‖ + ‖irt e‖)) := by
        unfold tiltObs; gcongr
    _ ≤ 2 * ((Aseq K Ξ N k' - 1) / (2 * (Dc K)⁻¹) * (Dc K * Dc K) * ‖X‖ * (Dc K + Dc K)) := by
        gcongr
        exact le_trans hirt (by gcongr)
    _ = 2 * Dc K ^ 4 * (Aseq K Ξ N k' - 1) * ‖X‖ := by field_simp; ring


/-- **Uniform forgetting.** The spectral diameter of `P^j Z_X` is uniformly small for all
`X ∈ 𝒜_{[1,b]}` (self-adjoint, `‖X‖ ≤ 1`) once `j` exceeds `j₀ + n₀` with `b ≤ j₀ N`. -/
theorem uniform_forget : ∀ ε > 0, ∃ n0 : ℕ, ∀ (b j0 : ℕ), b ≤ j0 * N → ∀ X : 𝔄,
    X ∈ C.loc (I1 b) → IsSelfAdjoint X → ‖X‖ ≤ 1 → ∀ j, j0 + n0 ≤ j →
    osc ((q.hTilt hS hTH).Pseg 0 j (q.tiltObs X)) ≤ ε := by
  intro ε hε
  set T := q.hTilt hS hTH
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hA := hS.tail.one_le_A hS.K1
  have hB : T.B = Dc K ^ 2 := q.hTilt_B hS hTH
  set κ := (Dc K ^ 2)⁻¹
  have hκ : 0 < κ := by positivity
  set η : ℕ → ℝ := fun k => κ * (T.gam k * (2 * Dc K ^ 2) +
    2 * T.B ^ 2 * (2 * Dc K ^ 4 * (Aseq K Ξ N k - 1)))
  have hη : Tendsto η atTop (𝓝 0) := by
    have h1 := T.gam_tendsto hS
    have h2 := (hS.tail.A_tendsto hN hS.K1).sub_const 1
    have := ((h1.mul_const (2 * Dc K ^ 2)).add
      ((h2.const_mul (2 * Dc K ^ 4)).const_mul (2 * T.B ^ 2))).const_mul κ
    simpa using this
  set 𝒦 : Set 𝔄 := {Q | ∃ b j0 X, b ≤ j0 * N ∧ X ∈ C.loc (I1 b) ∧ IsSelfAdjoint X ∧ ‖X‖ ≤ 1 ∧
    Q = κ • T.Pseg 0 j0 (q.tiltObs X)}
  have h𝒦 : ∀ Q ∈ 𝒦, IsSelfAdjoint Q ∧ osc Q ≤ 2 ∧ ∀ k, C.lnorm k Q ≤ η k := by
    rintro Q ⟨b, j0, X, hb, hX, hsa, hn, rfl⟩
    have hZ := q.tiltObs_sa hS hTH hsa
    have hW := (T.Pseg 0 j0).sa hZ
    have hnZ : ‖q.tiltObs X‖ ≤ Dc K ^ 2 :=
      le_trans (q.norm_tiltObs_le hS hTH X) (by nlinarith [norm_nonneg X])
    have hnW : ‖T.Pseg 0 j0 (q.tiltObs X)‖ ≤ Dc K ^ 2 :=
      le_trans ((T.Pseg 0 j0).norm_le_of_unital (T.Pseg_one 0 j0) hZ) hnZ
    refine ⟨(IsSelfAdjoint.all κ).smul hW, ?_, fun k => ?_⟩
    · refine le_trans (osc_le_two_norm ((IsSelfAdjoint.all κ).smul hW)) ?_
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      have : κ * ‖T.Pseg 0 j0 (q.tiltObs X)‖ ≤ κ * Dc K ^ 2 := by gcongr
      have e : κ * Dc K ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      linarith
    · rw [C.lnorm_smul k κ hκ.le]
      apply mul_le_mul_of_nonneg_left _ hκ.le
      have ht := T.tails hS 0 j0 k hZ
      have hoZ : osc (q.tiltObs X) ≤ 2 * Dc K ^ 2 :=
        le_trans (osc_le_two_norm hZ) (by linarith)
      have hl := q.lnorm_tiltObs hS hTH (k' := k + j0 * N) (by omega) hX
      have hAk : Aseq K Ξ N (k + j0 * N) ≤ Aseq K Ξ N k := hS.tail.A_anti hS.K1 (by omega)
      have hg := T.gam_nonneg hS k
      have hAk1 := hA (k + j0 * N)
      calc C.lnorm k (T.Pseg 0 j0 (q.tiltObs X))
          ≤ T.gam k * osc (q.tiltObs X) + 2 * T.B ^ 2 * C.lnorm (k + j0 * N) (q.tiltObs X) := ht
        _ ≤ T.gam k * (2 * Dc K ^ 2) + 2 * T.B ^ 2 * (2 * Dc K ^ 4 * (Aseq K Ξ N k - 1)) := by
            gcongr
            calc C.lnorm (k + j0 * N) (q.tiltObs X)
                ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N (k + j0 * N) - 1) * ‖X‖ := hl
              _ ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N (k + j0 * N) - 1) * 1 := by gcongr
              _ ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N k - 1) := by rw [mul_one]; gcongr
  obtain ⟨n0, hn0⟩ := T.osc_decay hS (q.hTilt_Thr hS hTH) η hη 𝒦 h𝒦 (κ * ε) (by positivity)
  refine ⟨n0, fun b j0 hb X hX hsa hn j hj => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hZ := q.tiltObs_sa hS hTH hsa
  have hW := (T.Pseg 0 j0).sa hZ
  have hmem : κ • T.Pseg 0 j0 (q.tiltObs X) ∈ 𝒦 := ⟨b, j0, X, hb, hX, hsa, hn, rfl⟩
  have h1 := hn0 (n0 + m) (by omega) _ hmem
  have e : T.Pseg 0 (j0 + n0 + m) (q.tiltObs X) =
      Dc K ^ 2 • T.Pseg 0 (n0 + m) (κ • T.Pseg 0 j0 (q.tiltObs X)) := by
    rw [show j0 + n0 + m = j0 + (n0 + m) by ring, T.Pseg_add, zero_add,
      q.hTilt_Pseg hS hTH (n0 + m) j0, PMap.map_smul_real, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [e]
  refine le_trans (osc_smul_le ((T.Pseg 0 (n0 + m)).sa ((IsSelfAdjoint.all κ).smul hW))
    (by positivity)) ?_
  calc Dc K ^ 2 * osc (T.Pseg 0 (n0 + m) (κ • T.Pseg 0 j0 (q.tiltObs X)))
      ≤ Dc K ^ 2 * (κ * ε) := by gcongr
    _ = ε := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Real and imaginary parts stay in a local algebra. -/
lemma re_im_loc {S : Set ℤ} {X : 𝔄} (hX : X ∈ C.loc S) :
    ∃ a b : 𝔄, a ∈ C.loc S ∧ b ∈ C.loc S ∧ IsSelfAdjoint a ∧ IsSelfAdjoint b ∧
      ‖a‖ ≤ ‖X‖ ∧ ‖b‖ ≤ ‖X‖ ∧ X = a + Complex.I • b := by
  refine ⟨(2⁻¹ : ℂ) • (X + star X), (-(Complex.I / 2)) • (X - star X),
    (C.loc S).smul_mem ((C.loc S).add_mem hX (C.star_mem hX)) _,
    (C.loc S).smul_mem ((C.loc S).sub_mem hX (C.star_mem hX)) _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]
    module
  · rw [norm_smul]
    calc ‖(2⁻¹ : ℂ)‖ * ‖X + star X‖ ≤ 2⁻¹ * (‖X‖ + ‖X‖) := by
          gcongr
          · simp
          · exact le_trans (norm_add_le _ _) (by rw [norm_star])
      _ = ‖X‖ := by ring
  · rw [norm_smul]
    calc ‖-(Complex.I / 2)‖ * ‖X - star X‖ ≤ 2⁻¹ * (‖X‖ + ‖X‖) := by
          gcongr
          · simp
          · exact le_trans (norm_sub_le _ _) (by rw [norm_star])
      _ = ‖X‖ := by ring
  · have : Complex.I * -(Complex.I / 2) = 2⁻¹ := by
      rw [mul_neg, ← mul_div_assoc, Complex.I_mul_I]; ring
    rw [smul_smul, this]; module

/-- The set whose supremum is the forgetting coefficient. -/
def forgetSet (n : ℕ) : Set ℝ :=
  {e | ∃ (b j0 j : ℕ) (X : 𝔄), b ≤ j0 * N ∧ j0 + n ≤ j ∧ X ∈ C.loc (I1 b) ∧ ‖X‖ ≤ 1 ∧
    e = ‖(q.mu ^ j)⁻¹ • q.Lit j X - q.rhoH hS hTH X • q.hN hS hTH‖}

/-- The **forgetting coefficient** `η_N(n)`. -/
def forget (n : ℕ) : ℝ := sSup (q.forgetSet hS hTH n)

lemma forgetSet_bdd (n : ℕ) : ∀ e ∈ q.forgetSet hS hTH n, e ≤ 4 * Dc K ^ 2 := by
  rintro e ⟨b, j0, j, X, -, -, -, hn, rfl⟩
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have h1 : ‖(q.mu ^ j)⁻¹ • q.Lit j X‖ ≤ 2 * Dc K ^ 2 * ‖X‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := q.norm_Lit_le hS hTH j X
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [show 2 * Dc K ^ 2 * q.mu ^ j * ‖X‖ = q.mu ^ j * (2 * Dc K ^ 2 * ‖X‖) by ring]
  have h2 : ‖q.rhoH hS hTH X • q.hN hS hTH‖ ≤ 2 * ‖X‖ * Dc K ^ 2 := by
    rw [norm_smul]
    exact mul_le_mul (q.norm_rhoH_le hS hTH X) (q.norm_hN_le hS hTH) (norm_nonneg _) (by positivity)
  calc _ ≤ ‖(q.mu ^ j)⁻¹ • q.Lit j X‖ + ‖q.rhoH hS hTH X • q.hN hS hTH‖ := norm_sub_le _ _
    _ ≤ 2 * Dc K ^ 2 * ‖X‖ + 2 * ‖X‖ * Dc K ^ 2 := add_le_add h1 h2
    _ ≤ 4 * Dc K ^ 2 := by nlinarith [norm_nonneg X]

lemma forgetSet_nonempty (n : ℕ) : (q.forgetSet hS hTH n).Nonempty :=
  ⟨_, 0, 0, n, 0, by simp, by simp, (C.loc _).zero_mem, by simp, rfl⟩

lemma le_forget {n b j0 j : ℕ} {X : 𝔄} (hb : b ≤ j0 * N) (hj : j0 + n ≤ j)
    (hX : X ∈ C.loc (I1 b)) (hn : ‖X‖ ≤ 1) :
    ‖(q.mu ^ j)⁻¹ • q.Lit j X - q.rhoH hS hTH X • q.hN hS hTH‖ ≤ q.forget hS hTH n :=
  le_csSup ⟨_, q.forgetSet_bdd hS hTH n⟩ ⟨b, j0, j, X, hb, hj, hX, hn, rfl⟩

lemma forget_nonneg (n : ℕ) : 0 ≤ q.forget hS hTH n := by
  obtain ⟨e, he⟩ := q.forgetSet_nonempty hS hTH n
  obtain ⟨b, j0, j, X, h1, h2, h3, h4, rfl⟩ := he
  exact le_trans (norm_nonneg _) (le_csSup ⟨_, q.forgetSet_bdd hS hTH n⟩
    ⟨b, j0, j, X, h1, h2, h3, h4, rfl⟩)

lemma forget_anti : Antitone (q.forget hS hTH) := by
  intro n n' hnn
  apply csSup_le_csSup ⟨_, q.forgetSet_bdd hS hTH n⟩ (q.forgetSet_nonempty hS hTH n')
  rintro e ⟨b, j0, j, X, hb, hj, hX, hn, rfl⟩
  exact ⟨b, j0, j, X, hb, by omega, hX, hn, rfl⟩

/-- **`η_N(n) → 0`.** -/
theorem forget_tendsto : Tendsto (q.forget hS hTH) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := q.uniform_forget hS hTH (ε / 4) (by positivity)
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (q.forget_nonneg hS hTH n)]
  have : q.forget hS hTH n ≤ ε / 2 := by
    apply csSup_le (q.forgetSet_nonempty hS hTH n)
    rintro e ⟨b, j0, j, X, hb, hj, hX, hnX, rfl⟩
    obtain ⟨a, c, ha, hc, hsa, hsc, hna, hnc, rfl⟩ := q.re_im_loc hS hTH hX
    have h1 := le_trans (q.forget_le_osc hS hTH hsa j)
      (hn0 b j0 hb a ha hsa (le_trans hna hnX) j (by omega))
    have h2 := le_trans (q.forget_le_osc hS hTH hsc j)
      (hn0 b j0 hb c hc hsc (le_trans hnc hnX) j (by omega))
    have hr : q.rhoH hS hTH (a + Complex.I • c) = q.rhoH hS hTH a + Complex.I * q.rhoH hS hTH c := by
      rw [q.rhoH_add, q.rhoH_smul]
    have e : (q.mu ^ j)⁻¹ • q.Lit j (a + Complex.I • c) -
        q.rhoH hS hTH (a + Complex.I • c) • q.hN hS hTH =
        ((q.mu ^ j)⁻¹ • q.Lit j a - q.rhoH hS hTH a • q.hN hS hTH) +
          Complex.I • ((q.mu ^ j)⁻¹ • q.Lit j c - q.rhoH hS hTH c • q.hN hS hTH) := by
      rw [q.Lit_add, q.Lit_smul, hr, add_smul, mul_smul, smul_add, smul_sub, smul_comm _ Complex.I]
      abel
    rw [e]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith
  linarith


/-- Decoupling with a general left factor `W`. -/
lemma rhoH_decouple_W (k n : ℕ) (W Y : 𝔄) :
    ‖q.rhoH hS hTH (W * C.T (k + n * N) Y) -
      q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n W * C.T k Y)‖ ≤
      32 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * (‖W‖ * ‖Y‖) := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set T := q.hTilt hS hTH
  have hdec := T.decouple hS 0 n k W Y
  rw [q.Mseg_eq_Lit T (fun _ => rfl), q.Mseg_eq_Lit T (fun _ => rfl), q.hTilt_Lam, q.hTilt_B] at hdec
  have hLm : T.Lm = (K ^ 2 * Dc K ^ 2)⁻¹ := rfl
  rw [hLm] at hdec
  set ρf := (q.rhoHf hS hTH).toLin
  have hμc : (q.mu : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
  have e1 : q.rhoH hS hTH (W * C.T (k + n * N) Y) =
      (q.mu ^ n)⁻¹ * q.rhoH hS hTH (q.Lit n (W * C.T (k + n * N) Y)) := by
    rw [q.rhoH_Lit hS hTH]; push_cast; field_simp
  have e2 : q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n W * C.T k Y) =
      (q.mu ^ n)⁻¹ * q.rhoH hS hTH (q.Lit n W * C.T k Y) := by
    rw [smul_mul_assoc, ← Complex.coe_smul, q.rhoH_smul]
  have e3 : q.rhoH hS hTH (q.Lit n (W * C.T (k + n * N) Y)) - q.rhoH hS hTH (q.Lit n W * C.T k Y) =
      q.rhoH hS hTH (q.Lit n (W * C.T (k + n * N) Y) - q.Lit n W * C.T k Y) :=
    (ρf.map_sub _ _).symm
  rw [e1, e2, ← mul_sub, e3, norm_mul]
  have hb := q.norm_rhoH_le hS hTH (q.Lit n (W * C.T (k + n * N) Y) - q.Lit n W * C.T k Y)
  have hS0 := hS.tail.S_nonneg k
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖q.rhoH hS hTH (q.Lit n (W * C.T (k + n * N) Y) - q.Lit n W * C.T k Y)‖
      ≤ 2 * (16 * (Dc K ^ 2) ^ 2 / (K ^ 2 * Dc K ^ 2)⁻¹ * Ssum Ξ N k * q.mu ^ n * (‖W‖ * ‖Y‖)) := by
        linarith
    _ = q.mu ^ n * (32 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * (‖W‖ * ‖Y‖)) := by field_simp; ring

/-- The correlation profile `Δ(r)`. -/
def Δ (r : ℕ) : ℝ :=
  if 2 * N ≤ r then
    min 6 (3 * (32 * K ^ 2 * Dc K ^ 6) * Ssum Ξ N (r / 2) + 6 * q.forget hS hTH (r / (2 * N) - 1))
  else 6

/-- Correlations of normalised observables. -/
lemma corr_unit (b r : ℕ) {X : 𝔄} (hX : X ∈ C.loc (I1 b)) (hn : ‖X‖ ≤ 1) (Y : 𝔄) :
    ‖q.rhoH hS hTH (X * C.T (b + r) Y) - q.rhoH hS hTH X * q.rhoH hS hTH (C.T (b + r) Y)‖ ≤
      q.Δ hS hTH r * ‖Y‖ := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set ρ := q.rhoH hS hTH
  set ρf := (q.rhoHf hS hTH).toLin
  have hρX : ‖ρ X‖ ≤ 2 := le_trans (q.norm_rhoH_le hS hTH X) (by linarith)
  -- the trivial bound
  have htriv : ‖ρ (X * C.T (b + r) Y) - ρ X * ρ (C.T (b + r) Y)‖ ≤ 6 * ‖Y‖ := by
    have h1 : ‖ρ (X * C.T (b + r) Y)‖ ≤ 2 * ‖Y‖ := by
      refine le_trans (q.norm_rhoH_le hS hTH _) ?_
      have := norm_mul_le X (C.T (b + r) Y)
      rw [C.T_norm] at this
      nlinarith [norm_nonneg X, norm_nonneg Y]
    have h2 : ‖ρ (C.T (b + r) Y)‖ ≤ 2 * ‖Y‖ := by
      have := q.norm_rhoH_le hS hTH (C.T (b + r) Y); rwa [C.T_norm] at this
    calc _ ≤ ‖ρ (X * C.T (b + r) Y)‖ + ‖ρ X * ρ (C.T (b + r) Y)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖Y‖ + 2 * (2 * ‖Y‖) := by
          rw [norm_mul]; gcongr
      _ = 6 * ‖Y‖ := by ring
  unfold Δ
  split_ifs with hr
  swap
  · exact htriv
  -- the main case `r ≥ 2N`
  set t := r / (2 * N)
  set u := b / N
  set n := t - 1
  set j := u + 1 + n
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have htN : t * (2 * N) ≤ r := Nat.div_mul_le_self r (2 * N)
  have huN : u * N ≤ b := Nat.div_mul_le_self b N
  have hbu : b < u * N + N := Nat.lt_div_mul_add hN
  have hjN : j * N ≤ b + r / 2 := by
    have e : j * N = u * N + t * N := by simp only [j, n]; rw [show u + 1 + (t - 1) = u + t by omega]; ring
    rw [e]
    have : t * N ≤ r / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith [show t * (2 * N) = t * N * 2 by ring]
    omega
  set k := b + r - j * N
  have hk : k + j * N = b + r := by omega
  have hk2 : r / 2 ≤ k := by omega
  have hb0 : b ≤ (u + 1) * N := by nlinarith
  -- forgetting estimates
  have hF := q.le_forget hS hTH (n := n) (j := j) hb0 (le_refl _) hX hn
  have hF1 := q.le_forget hS hTH (n := n) (j := j) hb0 (le_refl _) (C.one_mem (I1 b))
    (by rw [norm_one])
  set F := q.forget hS hTH n
  set c₁ := 32 * K ^ 2 * Dc K ^ 6
  have hS0 : Ssum Ξ N k ≤ Ssum Ξ N (r / 2) := hS.tail.S_anti hk2
  have hSn := hS.tail.S_nonneg k
  -- decoupling
  have d1 := q.rhoH_decouple_W hS hTH k j X Y
  have d2 := q.rhoH_decouple_W hS hTH k j 1 Y
  rw [one_mul, norm_one, one_mul] at d2
  rw [hk] at d1 d2
  -- the two loc3-type replacements
  set A := (q.mu ^ j)⁻¹ • q.Lit j X
  set A1 := (q.mu ^ j)⁻¹ • q.Lit j (1 : 𝔄)
  set hN' := q.hN hS hTH
  have hTk : ‖C.T k Y‖ = ‖Y‖ := C.T_norm k Y
  have r1 : ‖ρ (A * C.T k Y) - ρ X * ρ (hN' * C.T k Y)‖ ≤ 2 * F * ‖Y‖ := by
    have e : ρ (A * C.T k Y) - ρ X * ρ (hN' * C.T k Y) = ρ ((A - ρ X • hN') * C.T k Y) := by
      change ρf (A * C.T k Y) - ρf X * ρf (hN' * C.T k Y) = ρf ((A - ρf X • hN') * C.T k Y)
      rw [sub_mul, map_sub, smul_mul_assoc (ρf X) hN' (C.T k Y), map_smul, smul_eq_mul]
    rw [e]
    refine le_trans (q.norm_rhoH_le hS hTH _) ?_
    have := norm_mul_le (A - ρ X • hN') (C.T k Y)
    rw [hTk] at this
    nlinarith [norm_nonneg Y, norm_nonneg (A - ρ X • hN')]
  have r2 : ‖ρ (A1 * C.T k Y) - ρ (hN' * C.T k Y)‖ ≤ 2 * F * ‖Y‖ := by
    have e : ρ (A1 * C.T k Y) - ρ (hN' * C.T k Y) = ρ ((A1 - ρ 1 • hN') * C.T k Y) := by
      have h1 : ρ 1 = 1 := q.rhoH_one hS hTH
      rw [h1, one_smul, sub_mul]
      change ρf (A1 * C.T k Y) - ρf (hN' * C.T k Y) = ρf (A1 * C.T k Y - hN' * C.T k Y)
      rw [map_sub]
    rw [e]
    refine le_trans (q.norm_rhoH_le hS hTH _) ?_
    have := norm_mul_le (A1 - ρ 1 • hN') (C.T k Y)
    rw [hTk] at this
    nlinarith [norm_nonneg Y, norm_nonneg (A1 - ρ 1 • hN')]
  -- assemble
  have hd1 : ‖ρ (X * C.T (b + r) Y) - ρ (A * C.T k Y)‖ ≤ c₁ * Ssum Ξ N k * ‖Y‖ := by
    calc ‖ρ (X * C.T (b + r) Y) - ρ (A * C.T k Y)‖ ≤ c₁ * Ssum Ξ N k * (‖X‖ * ‖Y‖) := d1
      _ ≤ c₁ * Ssum Ξ N k * (1 * ‖Y‖) := by gcongr
      _ = c₁ * Ssum Ξ N k * ‖Y‖ := by ring
  have hd2 : ‖ρ (C.T (b + r) Y) - ρ (A1 * C.T k Y)‖ ≤ c₁ * Ssum Ξ N k * ‖Y‖ := d2
  have main : ‖ρ (X * C.T (b + r) Y) - ρ X * ρ (C.T (b + r) Y)‖ ≤
      (3 * c₁ * Ssum Ξ N k + 6 * F) * ‖Y‖ := by
    have e : ρ (X * C.T (b + r) Y) - ρ X * ρ (C.T (b + r) Y) =
        (ρ (X * C.T (b + r) Y) - ρ (A * C.T k Y)) +
        (ρ (A * C.T k Y) - ρ X * ρ (hN' * C.T k Y)) -
        ρ X * ((ρ (C.T (b + r) Y) - ρ (A1 * C.T k Y)) + (ρ (A1 * C.T k Y) - ρ (hN' * C.T k Y))) := by
      ring
    rw [e]
    refine le_trans (norm_sub_le _ _) ?_
    refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
    rw [norm_mul]
    have h3 := norm_add_le (ρ (C.T (b + r) Y) - ρ (A1 * C.T k Y)) (ρ (A1 * C.T k Y) - ρ (hN' * C.T k Y))
    have h4 : ‖ρ X‖ * ‖(ρ (C.T (b + r) Y) - ρ (A1 * C.T k Y)) + (ρ (A1 * C.T k Y) - ρ (hN' * C.T k Y))‖
        ≤ 2 * (c₁ * Ssum Ξ N k * ‖Y‖ + 2 * F * ‖Y‖) :=
      mul_le_mul hρX (le_trans h3 (add_le_add hd2 r2)) (norm_nonneg _) (by norm_num)
    nlinarith
  rw [min_mul_of_nonneg _ _ (norm_nonneg Y)]
  refine le_min htriv (le_trans main ?_)
  have hF0 := q.forget_nonneg hS hTH n
  gcongr

/-- **Thm. decayCorr for `ω^ℕ = ρ_H`.** For `X ∈ 𝒜_{[1,b]}` and any `Y`, uniformly in `b`. -/
theorem rhoH_corr (b r : ℕ) {X : 𝔄} (hX : X ∈ C.loc (I1 b)) (Y : 𝔄) :
    ‖q.rhoH hS hTH (X * C.T (b + r) Y) - q.rhoH hS hTH X * q.rhoH hS hTH (C.T (b + r) Y)‖ ≤
      q.Δ hS hTH r * ‖X‖ * ‖Y‖ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · have h0 : q.rhoH hS hTH 0 = 0 := (q.rhoHf hS hTH).toLin.map_zero
    simp [h0]
  have hn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  set X' := ((‖X‖ : ℂ)⁻¹) • X
  have hX' : X' ∈ C.loc (I1 b) := (C.loc _).smul_mem hX _
  have hn' : ‖X'‖ ≤ 1 := by
    simp only [X', norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le]
    rw [inv_mul_cancel₀ hn.ne']
  have h := q.corr_unit hS hTH b r hX' hn' Y
  have eX : X = (‖X‖ : ℂ) • X' := by
    simp only [X', smul_smul]; rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
  have e : q.rhoH hS hTH (X * C.T (b + r) Y) - q.rhoH hS hTH X * q.rhoH hS hTH (C.T (b + r) Y) =
      (‖X‖ : ℂ) * (q.rhoH hS hTH (X' * C.T (b + r) Y) -
        q.rhoH hS hTH X' * q.rhoH hS hTH (C.T (b + r) Y)) := by
    conv_lhs => rw [eX]
    rw [smul_mul_assoc, q.rhoH_smul, q.rhoH_smul]; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn.le]
  calc ‖X‖ * _ ≤ ‖X‖ * (q.Δ hS hTH r * ‖Y‖) := by gcongr
    _ = _ := by ring

lemma Δ_anti : Antitone (q.Δ hS hTH) := by
  intro r r' hrr
  have hN : 0 < N := by have := hS.hℓ; omega
  unfold Δ
  split_ifs with h1 h2 h2
  · apply min_le_min le_rfl
    have hs := hS.tail.S_anti (Nat.div_le_div_right (c := 2) hrr)
    have hf := q.forget_anti hS hTH (Nat.sub_le_sub_right (Nat.div_le_div_right (c := 2 * N) hrr) 1)
    have : (0 : ℝ) ≤ 3 * (32 * K ^ 2 * Dc K ^ 6) := by have := Dc_pos hS.K1; positivity
    nlinarith
  · exact min_le_left _ _
  · omega
  · exact le_rfl

/-- `Δ(r) → 0`. -/
theorem Δ_tendsto : Tendsto (q.Δ hS hTH) atTop (𝓝 0) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have h1 : Tendsto (fun r : ℕ => r / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun a ha => by omega⟩
  have h2 : Tendsto (fun r : ℕ => r / (2 * N) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(b + 1) * (2 * N), fun a ha => by
      have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * N)).mpr ha; omega⟩
  have hg : Tendsto (fun r : ℕ => 3 * (32 * K ^ 2 * Dc K ^ 6) * Ssum Ξ N (r / 2) +
      6 * q.forget hS hTH (r / (2 * N) - 1)) atTop (𝓝 0) := by
    have := (((hS.tail.S_tendsto hN).comp h1).const_mul (3 * (32 * K ^ 2 * Dc K ^ 6))).add
      (((q.forget_tendsto hS hTH).comp h2).const_mul 6)
    simpa using this
  have hm : Tendsto (fun r : ℕ => min 6 (3 * (32 * K ^ 2 * Dc K ^ 6) * Ssum Ξ N (r / 2) +
      6 * q.forget hS hTH (r / (2 * N) - 1))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (6 : ℝ))).min hg
    simpa using this
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * N)] with r hr
  unfold Δ; simp only [hr, ↓reduceIte]

end QBPType

/-- **Thm. decayCorr.** If `N` and `N+1` are admissible, the translation-invariant state `ω^ℤ`
has decaying correlations: for `X ∈ 𝒜_{[1,b]}` (any `b`) and any `Y`,
`|ω^ℤ(X T_{b+r} Y) − ω^ℤ(X) ω^ℤ(Y)| ≤ Δ(r) ‖X‖ ‖Y‖`, with `Δ` antitone and `Δ(r) → 0`. -/
theorem decayCorr {C : Chain 𝔄} {G : Gibbs C} {N ℓ ℓ' : ℕ} {K K' : ℝ} {Ξ Ξ' : ℕ → ℝ}
    (q : QBPType C N ℓ K Ξ) (q' : QBPType C (N + 1) ℓ' K' Ξ')
    (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    (hS' : Standing Ξ' (N + 1) ℓ' K') (hTH' : q'.Thresh hS')
    (H : Hastings G q) (H' : Hastings G q') :
    ∃ ωZ : PosFun 𝔄, ωZ 1 = 1 ∧
      (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
      (∀ Y, ωZ (C.T 1 Y) = ωZ Y) ∧
      ∀ (b r : ℕ) (X Y : 𝔄), X ∈ C.loc (I1 b) →
        ‖ωZ (X * C.T (b + r) Y) - ωZ X * ωZ Y‖ ≤ q.Δ hS hTH r * ‖X‖ * ‖Y‖ := by
  obtain ⟨ωZ, h1, hlim, hinv⟩ := omega_Z hS hTH hS' hTH' H H'
  refine ⟨ωZ, h1, hlim, hinv, fun b r X Y hX => ?_⟩
  have hinvn : ∀ n Y, ωZ (C.T n Y) = ωZ Y := by
    intro n
    induction n with
    | zero => intro Y; rw [C.T_zero]
    | succ n ih => intro Y; rw [show n + 1 = 1 + n by ring, C.T_add, hinv, ih]
  have hk : ∀ k, ‖q.rhoH hS hTH (C.T k (X * C.T (b + r) Y)) -
      q.rhoH hS hTH (C.T k X) * q.rhoH hS hTH (C.T k (C.T (b + r) Y))‖ ≤
      q.Δ hS hTH r * ‖X‖ * ‖Y‖ := by
    intro k
    have hXk := C.T_loc k b X hX
    have := q.rhoH_corr hS hTH (k + b) r hXk Y
    rw [C.T_norm] at this
    rw [map_mul, ← C.T_add, show k + (b + r) = k + b + r by ring]
    exact this
  have hT := ((hlim (X * C.T (b + r) Y)).sub ((hlim X).mul (hlim (C.T (b + r) Y)))).norm
  rw [hinvn] at hT
  exact le_of_tendsto' hT hk

end QTO
