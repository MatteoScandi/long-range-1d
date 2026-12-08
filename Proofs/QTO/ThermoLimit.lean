import QTO.FiniteVolume

/-!
# Thm. thermodynamic-limit

(i)  `ω^{[1,a]}_β(Q) → ρ_H(Q)` for every `Q ∈ 𝒜_ℕ`; in particular the limit does not depend
     on `N`, and it is the unique normalised eigenfunctional of `L_N`.
(ii) `a^{-1} log 𝒵_{[1,a]} → N^{-1} log μ_N`.

Proof of (i). Write `a = m + nN` with `m ≈ a/2`. The Hastings identity gives

  `ω^{[1,a]}(Q) = ω^{[1,m]}(μ^{-n} L^{[n]} Q) / ω^{[1,m]}(μ^{-n} L^{[n]} 𝟙)`,

Lemma finiteVolume replaces `μ^{-n}L^{[n]}` by `μ^{-n}L^n` up to `O(S_ε(m))`, and Thm. loc3
replaces `μ^{-n}L^n Q` by `ρ_H(Q) h_N`. Since `h_N ≥ D^{-2}`, the denominator stays away from `0`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

namespace QBPType

variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- `h_N ≥ D^{-2}`. -/
lemma hN_ge : sc (Dc K ^ 2)⁻¹ ≤ q.hN hS hTH := by
  obtain ⟨r, hr, hr1, -⟩ := q.rhoh_hinv hS hTH
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  have hD := Dc_pos hS.K1
  have e : q.hN hS hTH = r • q.hvec := by
    unfold hN; rw [hr, Complex.coe_smul]
  rw [e]
  calc sc (Dc K ^ 2)⁻¹ ≤ sc (r * (Dc K ^ 2)⁻¹) := sc_le_sc (by
        have : 0 ≤ (Dc K ^ 2)⁻¹ := by positivity
        nlinarith)
    _ = r • sc (Dc K ^ 2)⁻¹ := (smul_sc _ _).symm
    _ ≤ r • q.hvec := smul_mono hLB.le (by linarith)

/-- `‖h_N‖ ≤ D²`. -/
lemma norm_hN_le : ‖q.hN hS hTH‖ ≤ Dc K ^ 2 := by
  obtain ⟨r, hr, -, hr2⟩ := q.rhoh_hinv hS hTH
  have hn := (q.hvec_spec hS hTH).2.1
  unfold hN; rw [hr, norm_smul, Complex.norm_real, hn, mul_one, Real.norm_of_nonneg (by
    have := q.rhoh_hinv hS hTH; obtain ⟨r', hr', h1, -⟩ := this
    rw [hr] at hr'; have : r = r' := by exact_mod_cast hr'
    linarith)]
  exact hr2

end QBPType

namespace Hastings

variable {G : Gibbs C} {q : QBPType C N ℓ K Ξ}
variable (H : Hastings G q) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)

/-- The Hastings ratio formula. -/
lemma ratio (m n : ℕ) (X : 𝔄) (hX : X ∈ C.loc (I1 (m + n * N))) :
    G.ω (m + n * N) X = G.ω m (H.Fseq m n X) / G.ω m (H.Fseq m n 1) := by
  have hZa : (G.Zg (m + n * N) : ℂ) ≠ 0 := by exact_mod_cast (G.Z_pos _).ne'
  have hZm : (G.Zg m : ℂ) ≠ 0 := by exact_mod_cast (G.Z_pos _).ne'
  have h1 : G.Gw m (H.Fseq m n 1) = G.Zg (m + n * N) := by
    rw [← H.Gw_Fseq n m 1 (C.one_mem _)]; exact (G.Gw _).one_eq
  unfold Gibbs.ω
  rw [h1, H.Gw_Fseq n m X hX]
  field_simp

include H hS hTH

/-- **Quantitative form of (i).** -/
theorem omega_close (m n : ℕ) (hm : H.Small m) (X : 𝔄) (hX : X ∈ C.loc (I1 (m + n * N)))
    (e e1 : ℝ)
    (he : ‖(q.mu ^ n)⁻¹ • q.Lit n X - q.rhoH hS hTH X • q.hN hS hTH‖ +
      8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖X‖ ≤ e)
    (he1 : ‖(q.mu ^ n)⁻¹ • q.Lit n 1 - q.rhoH hS hTH 1 • q.hN hS hTH‖ +
      8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖(1 : 𝔄)‖ ≤ e1)
    (he1s : e1 ≤ (Dc K ^ 2)⁻¹ / 4) :
    ‖G.ω (m + n * N) X - q.rhoH hS hTH X‖ ≤ 2 * Dc K ^ 2 * (2 * e + 4 * ‖X‖ * e1) := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  set c : ℝ := (q.mu ^ n)⁻¹
  have hc : 0 < c := by positivity
  set U : 𝔄 → 𝔄 := fun Y => c • H.Fseq m n Y
  set ρ := q.rhoH hS hTH X
  set hN := q.hN hS hTH
  -- triangle inequalities through finiteVolume and loc3
  have hU : ∀ Y, Y ∈ C.loc (I1 (m + n * N)) →
      ‖U Y - q.rhoH hS hTH Y • hN‖ ≤ ‖c • q.Lit n Y - q.rhoH hS hTH Y • hN‖ +
        8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖Y‖ := by
    intro Y hY
    have := H.finiteVolume hS hTH n m hm Y hY
    calc ‖U Y - q.rhoH hS hTH Y • hN‖ ≤ ‖U Y - c • q.Lit n Y‖ + ‖c • q.Lit n Y - q.rhoH hS hTH Y • hN‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith
  have hUX := le_trans (hU X hX) he
  have hU1 := le_trans (hU 1 (C.one_mem _)) he1
  rw [q.rhoH_one hS hTH, one_smul] at hU1
  -- the denominator
  obtain ⟨w, hw0, hw1⟩ := G.ω_lower m (q.hN_ge hS hTH)
  have hw : G.ω m hN = w := hw0
  set u := G.ω m (U X)
  set v := G.ω m (U 1)
  have hu : ‖u - ρ * w‖ ≤ 2 * e := by
    have := G.norm_ω_le m (U X - ρ • hN)
    rw [G.ω_sub, G.ω_smul, hw] at this
    linarith
  have hv : ‖v - w‖ ≤ 2 * e1 := by
    have := G.norm_ω_le m (U 1 - hN)
    rw [G.ω_sub, hw] at this
    linarith
  have hρ : ‖ρ‖ ≤ 2 * ‖X‖ := q.norm_rhoH_le hS hTH X
  have hwn : (Dc K ^ 2)⁻¹ ≤ ‖(w : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [inv_pos.mpr (pow_pos hD 2)])]; exact hw1
  have hvlow : (Dc K ^ 2)⁻¹ / 2 ≤ ‖v‖ := by
    have := norm_sub_norm_le (w : ℂ) v
    rw [norm_sub_rev] at this; linarith
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvlow; have : 0 < (Dc K ^ 2)⁻¹ := by positivity
    linarith
  -- the ratio
  have hratio : G.ω (m + n * N) X = u / v := by
    rw [H.ratio m n X hX]
    have hcc : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [u, v, U, ← Complex.coe_smul, G.ω_smul]
    field_simp
  rw [hratio]
  have e2 : u / v - ρ = ((u - ρ * w) + ρ * (w - v)) / v := by field_simp; ring
  rw [e2, norm_div]
  have hnum : ‖(u - ρ * w) + ρ * (w - v)‖ ≤ 2 * e + 4 * ‖X‖ * e1 := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_sub_rev (w : ℂ)]
    have := mul_le_mul hρ hv (norm_nonneg _) (by positivity)
    linarith
  rw [div_le_iff₀ (by linarith [inv_pos.mpr (pow_pos hD 2)] : 0 < ‖v‖)]
  have hnn : 0 ≤ 2 * e + 4 * ‖X‖ * e1 := le_trans (norm_nonneg _) hnum
  calc ‖(u - ρ * w) + ρ * (w - v)‖ ≤ 2 * e + 4 * ‖X‖ * e1 := hnum
    _ = 2 * Dc K ^ 2 * (2 * e + 4 * ‖X‖ * e1) * ((Dc K ^ 2)⁻¹ / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hvlow (by positivity)


omit H hS hTH in
/-- The splitting `a = m(a) + n(a) N` with `n(a) = ⌊a/2N⌋`. -/
lemma split_facts (hN : 0 < N) :
    (∀ a, a - a / (2 * N) * N + a / (2 * N) * N = a) ∧
    Tendsto (fun a => a / (2 * N)) atTop atTop ∧
    Tendsto (fun a => a - a / (2 * N) * N) atTop atTop := by
  have hle : ∀ a, 2 * (a / (2 * N) * N) ≤ a := fun a => by
    have := Nat.div_mul_le_self a (2 * N); linarith [show a / (2 * N) * (2 * N) = 2 * (a / (2 * N) * N) by ring]
  refine ⟨fun a => Nat.sub_add_cancel (by linarith [hle a]), ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro b; refine ⟨b * (2 * N), fun a ha => ?_⟩
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr ha
  · rw [tendsto_atTop_atTop]
    intro b; refine ⟨2 * b, fun a ha => ?_⟩
    have := hle a; omega

/-- **Thm. thermodynamic-limit (i), local observables.** -/
theorem omega_tendsto_local (a0 : ℕ) (X : 𝔄) (hX : X ∈ C.loc (I1 a0)) :
    Tendsto (fun a => G.ω a X) atTop (𝓝 (q.rhoH hS hTH X)) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  obtain ⟨hsplit, hn, hm⟩ := split_facts (N := N) hN
  set nf : ℕ → ℕ := fun a => a / (2 * N)
  set mf : ℕ → ℕ := fun a => a - a / (2 * N) * N
  set cst := 8 * K ^ 2 * Dc K ^ 6
  have hloc3 : ∀ Y : 𝔄, Tendsto (fun a => ‖(q.mu ^ nf a)⁻¹ • q.Lit (nf a) Y -
      q.rhoH hS hTH Y • q.hN hS hTH‖) atTop (𝓝 0) := fun Y =>
    (tendsto_iff_norm_sub_tendsto_zero.mp (q.loc3 hS hTH Y)).comp hn
  have hSm : Tendsto (fun a => Ssum H.ε N (mf a)) atTop (𝓝 0) := (H.ε_tail.S_tendsto hN).comp hm
  set e : ℕ → ℝ := fun a => ‖(q.mu ^ nf a)⁻¹ • q.Lit (nf a) X - q.rhoH hS hTH X • q.hN hS hTH‖ +
    cst * Ssum H.ε N (mf a) * ‖X‖
  set e1 : ℕ → ℝ := fun a => ‖(q.mu ^ nf a)⁻¹ • q.Lit (nf a) 1 - q.rhoH hS hTH 1 • q.hN hS hTH‖ +
    cst * Ssum H.ε N (mf a) * ‖(1 : 𝔄)‖
  have he : Tendsto e atTop (𝓝 0) := by
    simpa using (hloc3 X).add ((hSm.const_mul cst).mul_const ‖X‖)
  have he1 : Tendsto e1 atTop (𝓝 0) := by
    have := (hloc3 1).add ((hSm.const_mul cst).mul_const ‖(1 : 𝔄)‖)
    rw [mul_zero, zero_mul, add_zero] at this; exact this
  have hB : Tendsto (fun a => 2 * Dc K ^ 2 * (2 * e a + 4 * ‖X‖ * e1 a)) atTop (𝓝 0) := by
    simpa using ((he.const_mul 2).add (he1.const_mul (4 * ‖X‖))).const_mul (2 * Dc K ^ 2)
  -- eventual hypotheses
  have hsmall : ∀ᶠ a in atTop, H.Small (mf a) := by
    have : ∀ᶠ a in atTop, 2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) * Ssum H.ε N (mf a) ≤ 1 / 2 := by
      have := (hSm.const_mul (2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2))).eventually
        (ge_mem_nhds (by norm_num : (2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2)) * 0 < 1 / 2))
      exact this
    exact this
  have he1s : ∀ᶠ a in atTop, e1 a ≤ (Dc K ^ 2)⁻¹ / 4 :=
    he1.eventually (ge_mem_nhds (by positivity))
  have ha0 : ∀ᶠ a in atTop, a0 ≤ a := eventually_ge_atTop a0
  refine squeeze_zero_norm' ?_ hB |> tendsto_sub_nhds_zero_iff.mp
  filter_upwards [hsmall, he1s, ha0] with a h1 h2 h3
  have hXa : X ∈ C.loc (I1 (mf a + nf a * N)) := by
    rw [hsplit a]; exact C.loc_I1_mono h3 hX
  have := H.omega_close hS hTH (mf a) (nf a) h1 X hXa (e a) (e1 a) le_rfl le_rfl h2
  rwa [hsplit a] at this

/-- **Thm. thermodynamic-limit (i).** `ω^{[1,a]}_β(Q) → ρ_H(Q)` for every `Q ∈ 𝒜_ℕ`. -/
theorem omega_tendsto (Q : 𝔄) : Tendsto (fun a => G.ω a Q) atTop (𝓝 (q.rhoH hS hTH Q)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((C.quasiLocal Q).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).exists
  set Y := C.E k Q
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp (H.omega_tendsto_local hS hTH k Y (C.E_mem k Q))
    (ε / 4) (by positivity)
  refine ⟨A, fun a ha => ?_⟩
  have h1 := G.norm_ω_le a (Q - Y)
  have h2 := hA a ha
  have h3 := q.norm_rhoH_le hS hTH (Q - Y)
  have hr : q.rhoH hS hTH (Q - Y) = q.rhoH hS hTH Q - q.rhoH hS hTH Y :=
    (q.rhoHf hS hTH).toLin.map_sub Q Y
  rw [G.ω_sub] at h1
  rw [hr] at h3
  rw [dist_eq_norm] at h2 ⊢
  have hk' : ‖Q - Y‖ < ε / 8 := hk
  calc ‖G.ω a Q - q.rhoH hS hTH Q‖
      = ‖(G.ω a Q - G.ω a Y) + (G.ω a Y - q.rhoH hS hTH Y) -
          (q.rhoH hS hTH Q - q.rhoH hS hTH Y)‖ := by ring_nf
    _ ≤ ‖G.ω a Q - G.ω a Y‖ + ‖G.ω a Y - q.rhoH hS hTH Y‖ +
          ‖q.rhoH hS hTH Q - q.rhoH hS hTH Y‖ := by
        refine le_trans (norm_sub_le _ _) ?_; gcongr; exact norm_add_le _ _
    _ < ε := by linarith


/-- `𝒵_{m+nN} / (𝒵_m μ^n)` stays in a fixed compact subinterval of `(0,∞)` once `m, n` are large. -/
lemma Zratio_bounds : ∃ m1 n1 : ℕ, ∀ m ≥ m1, ∀ n ≥ n1,
    (Dc K ^ 2)⁻¹ / 2 ≤ G.Zg (m + n * N) / (G.Zg m * q.mu ^ n) ∧
    G.Zg (m + n * N) / (G.Zg m * q.mu ^ n) ≤ 3 * Dc K ^ 2 := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  have hμ := q.mu_pos hS hTH
  set κ := (Dc K ^ 2)⁻¹
  have hκ : 0 < κ := by positivity
  set cst := 8 * K ^ 2 * Dc K ^ 6
  -- choose `m1`
  have hS0 := H.ε_tail.S_tendsto hN
  obtain ⟨m1, hm1⟩ := ((hS0.const_mul (2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) + cst)).eventually
    (gt_mem_nhds (by simp; positivity : (2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) + cst) * 0 <
      min (1 / 2) (κ / 8)))).exists_forall_of_atTop
  -- choose `n1`
  have hl := tendsto_iff_norm_sub_tendsto_zero.mp (q.loc3 hS hTH 1)
  obtain ⟨n1, hn1⟩ := (hl.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < κ / 8))).exists_forall_of_atTop
  refine ⟨m1, n1, fun m hm n hn => ?_⟩
  have hSm := H.ε_tail.S_anti hm
  have hS0m := H.ε_tail.S_nonneg m
  have h1 := hm1 m1 le_rfl
  have hcoef : 0 ≤ 2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) := by positivity
  have hcst : 0 ≤ cst := by positivity
  have hsmall : H.Small m := by
    unfold Small
    have := lt_of_lt_of_le h1 (min_le_left _ _)
    nlinarith [H.ε_tail.S_nonneg m1]
  have hcS : cst * Ssum H.ε N m ≤ κ / 8 := by
    have := lt_of_lt_of_le h1 (min_le_right _ _)
    nlinarith [H.ε_tail.S_nonneg m1]
  have hFV := H.finiteVolume hS hTH n m hsmall 1 (C.one_mem _)
  rw [norm_one, mul_one] at hFV
  have hL := hn1 n hn
  rw [q.rhoH_one hS hTH, one_smul] at hL
  set c : ℝ := (q.mu ^ n)⁻¹
  have hc : 0 < c := by positivity
  have hU : ‖c • H.Fseq m n 1 - q.hN hS hTH‖ ≤ κ / 4 := by
    calc ‖c • H.Fseq m n 1 - q.hN hS hTH‖
        ≤ ‖c • H.Fseq m n 1 - c • q.Lit n 1‖ + ‖c • q.Lit n 1 - q.hN hS hTH‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ κ / 4 := by linarith
  obtain ⟨w, hw0, hw1⟩ := G.ω_lower m (q.hN_ge hS hTH)
  have hwu : w ≤ 2 * Dc K ^ 2 := by
    have := G.norm_ω_le m (q.hN hS hTH)
    rw [hw0, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith [q.norm_hN_le hS hTH]
  have hdiff : ‖G.ω m (c • H.Fseq m n 1) - w‖ ≤ κ / 2 := by
    have := G.norm_ω_le m (c • H.Fseq m n 1 - q.hN hS hTH)
    rw [G.ω_sub, hw0] at this; linarith
  -- identify the ratio
  have hZm := G.Z_pos m
  have hid : G.ω m (c • H.Fseq m n 1) = ((G.Zg (m + n * N) / (G.Zg m * q.mu ^ n) : ℝ) : ℂ) := by
    rw [← Complex.coe_smul, G.ω_smul]
    unfold Gibbs.ω
    have : G.Gw m (H.Fseq m n 1) = G.Zg (m + n * N) := by
      rw [← H.Gw_Fseq n m 1 (C.one_mem _)]; exact (G.Gw _).one_eq
    rw [this]; simp only [c]; push_cast
    have : (G.Zg m : ℂ) ≠ 0 := by exact_mod_cast hZm.ne'
    have : (q.mu : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
    field_simp
  rw [hid, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hdiff
  constructor <;> linarith [hdiff.1, hdiff.2]

/-- **Thm. thermodynamic-limit (ii).** `a^{-1} log 𝒵_{[1,a]} → N^{-1} log μ_N`. -/
theorem free_energy :
    Tendsto (fun a : ℕ => Real.log (G.Zg a) / a) atTop (𝓝 (Real.log q.mu / N)) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := Dc_pos hS.K1
  have hμ := q.mu_pos hS hTH
  obtain ⟨m1, n1, hb⟩ := H.Zratio_bounds hS hTH
  set κ := (Dc K ^ 2)⁻¹
  have hκ : 0 < κ := by positivity
  -- uniform bounds
  set L0 : ℝ := |Real.log (κ / 2)| + |Real.log (3 * Dc K ^ 2)|
  set M1 : ℝ := ∑ j ∈ range N, |Real.log (G.Zg (m1 + j))|
  set Cst : ℝ := M1 + L0 + (m1 + N : ℝ) / N * |Real.log q.mu|
  have hbound : ∀ a ≥ m1 + n1 * N + 1, |Real.log (G.Zg a) / a - Real.log q.mu / N| ≤ Cst / a := by
    intro a ha
    set r := (a - m1) % N
    set n := (a - m1) / N
    set m := m1 + r
    have hr : r < N := Nat.mod_lt _ hN
    have ham : m + n * N = a := by
      have := Nat.mod_add_div (a - m1) N
      simp only [m, r, n]; rw [mul_comm] at this; omega
    have hn : n1 ≤ n := by
      simp only [n]; rw [Nat.le_div_iff_mul_le hN]; omega
    have hapos : (0 : ℝ) < a := by
      have : 0 < a := by omega
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := hb m (by omega) n hn
    set t := G.Zg (m + n * N) / (G.Zg m * q.mu ^ n)
    have hZm : 0 < G.Zg m := G.Z_pos m
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) h1
    have hlogt : |Real.log t| ≤ L0 := by
      rw [abs_le]; constructor
      · have := Real.log_le_log (by positivity) h1
        have := neg_abs_le (Real.log (κ / 2))
        have := abs_nonneg (Real.log (3 * Dc K ^ 2)); linarith
      · have := Real.log_le_log htpos h2
        have := le_abs_self (Real.log (3 * Dc K ^ 2))
        have := abs_nonneg (Real.log (κ / 2)); linarith
    have hZa : G.Zg a = G.Zg m * q.mu ^ n * t := by
      simp only [t]; rw [ham]; field_simp
    have hlog : Real.log (G.Zg a) = Real.log (G.Zg m) + n * Real.log q.mu + Real.log t := by
      rw [hZa, Real.log_mul (by positivity) htpos.ne', Real.log_mul hZm.ne' (by positivity),
        Real.log_pow]
    have hMm : |Real.log (G.Zg m)| ≤ M1 := by
      simp only [M1, m]
      exact single_le_sum (f := fun j => |Real.log (G.Zg (m1 + j))|)
        (fun j _ => abs_nonneg _) (mem_range.mpr hr)
    have hna : |(n : ℝ) - a / N| ≤ (m1 + N : ℝ) / N := by
      have e : (a : ℝ) = m + n * N := by exact_mod_cast ham.symm
      have hr' : (r : ℝ) < N := by exact_mod_cast hr
      have e2 : (n : ℝ) - a / N = -((m1 + r : ℝ) / N) := by
        rw [e, show ((m : ℕ) : ℝ) = m1 + r by simp [m]]; field_simp; ring
      rw [e2, abs_neg, abs_of_nonneg (by positivity)]
      gcongr

    rw [hlog, le_div_iff₀ hapos]
    have e : (Real.log (G.Zg m) + n * Real.log q.mu + Real.log t) / a - Real.log q.mu / N =
        (Real.log (G.Zg m) + Real.log t + ((n : ℝ) - a / N) * Real.log q.mu) / a := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hapos, div_mul_cancel₀ _ hapos.ne']
    calc |Real.log (G.Zg m) + Real.log t + ((n : ℝ) - a / N) * Real.log q.mu|
        ≤ |Real.log (G.Zg m)| + |Real.log t| + |(n : ℝ) - a / N| * |Real.log q.mu| := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul]; gcongr; exact abs_add_le _ _
      _ ≤ Cst := by
          simp only [Cst]
          gcongr
  -- conclude
  have hC : Tendsto (fun a : ℕ => Cst / a) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat Cst
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC
  filter_upwards [eventually_ge_atTop (m1 + n1 * N + 1)] with a ha
  rw [Real.norm_eq_abs]; exact hbound a ha

end Hastings

end QTO
