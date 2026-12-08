import QTO.Limit

/-!
# Thm. fixedPoint and Thm. loc3

With `h` the Perron–Frobenius vector, the stationary tilted map
`P(Q) = μ⁻¹ h^{-1/2} L(h^{1/2} Q h^{1/2}) h^{-1/2}` is unital, and the general convergence theorem
gives a state `ρ^h` with `P^n Q → ρ^h(Q) 𝟙`. Undoing the tilt,

  `μ^{-n} L^n Q → ρ_H(Q) h_N`,      `ρ_H(Q) = ρ^h(h^{-1/2} Q h^{-1/2}) / ρ^h(h^{-1})`,
  `h_N = ρ^h(h^{-1}) h`.

As corollaries: `ρ_H ∘ L = μ ρ_H`, `ρ_H(h_N) = 1`, and `ρ_H` is the *only* continuous normalised
functional with `ρ ∘ L = μ ρ`. No fixed-point theorem is used anywhere.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

namespace QBPType

variable (q : QBPType C N ℓ K Ξ)

/-- Iterates `L^n`. -/
def Lit (n : ℕ) (X : 𝔄) : 𝔄 := (fun Y => q.M Y)^[n] X

lemma Lit_zero (X : 𝔄) : q.Lit 0 X = X := rfl

lemma Lit_succ (n : ℕ) (X : 𝔄) : q.Lit (n + 1) X = q.Lit n (q.M X) :=
  Function.iterate_succ_apply _ n X

lemma Lit_succ' (n : ℕ) (X : 𝔄) : q.Lit (n + 1) X = q.M (q.Lit n X) :=
  Function.iterate_succ_apply' _ n X

/-- For a tilted family built on `q` alone, segments are iterates. -/
lemma Mseg_eq_Lit (T : Tilt C N ℓ K Ξ) (hq : ∀ i, T.q i = q) (n : ℕ) :
    ∀ i X, T.Mseg i n X = q.Lit n X := by
  induction n with
  | zero => intro i X; rfl
  | succ n ih => intro i X; rw [Tilt.Mseg_succ, ih, Lit_succ, Tilt.M, hq]

lemma Lit_add (n : ℕ) (X Y : 𝔄) : q.Lit n (X + Y) = q.Lit n X + q.Lit n Y := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih => rw [Lit_succ, Lit_succ, Lit_succ, PMap.map_add, ih]

lemma Lit_smul (n : ℕ) (c : ℂ) (X : 𝔄) : q.Lit n (c • X) = c • q.Lit n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [Lit_succ, Lit_succ, PMap.map_smul, ih]

lemma Lit_smul_real (n : ℕ) (c : ℝ) (X : 𝔄) : q.Lit n (c • X) = c • q.Lit n X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [Lit_succ, Lit_succ, PMap.map_smul_real, ih]

variable (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- The stationary tilted family built on `h`. -/
def hTilt : Tilt C N ℓ K Ξ where
  q _ := q
  f _ := q.hvec
  lam _ := q.mu
  fm := (Dc K ^ 2)⁻¹
  fp := 1
  Lm := (K ^ 2 * Dc K ^ 2)⁻¹
  Lp := K ^ 2
  Lm_pos := (q.gTilt hS).Lm_pos
  eig := fun _ => (q.hvec_spec hS hTH).2.2.2.2.2.2
  cone := fun _ => (q.hvec_spec hS hTH).1
  flb := fun _ => (q.hvec_spec hS hTH).2.2.1
  fub := fun _ => (q.hvec_spec hS hTH).2.2.2.1
  lam_lo := fun _ => by
    have := (q.hvec_spec hS hTH).2.2.2.2.1; rw [div_eq_inv_mul] at this; exact this
  lam_hi := fun _ => (q.hvec_spec hS hTH).2.2.2.2.2.1

/-- The two families share their constants, hence their threshold condition. -/
lemma hTilt_Thr : (q.hTilt hS hTH).Thr := hTH

lemma hTilt_Lam (i n : ℕ) : (q.hTilt hS hTH).Lam i n = q.mu ^ n := by
  simp [Tilt.Lam, hTilt]

lemma mu_pos : 0 < q.mu := (q.hTilt hS hTH).lam_pos 0

/-- `ρ^h`. -/
def rhoh : 𝔄 → ℂ := (q.hTilt hS hTH).rho

/-- `h^{-1} = h^{-1/2} h^{-1/2}`. -/
def hinv : 𝔄 := irt q.hvec * irt q.hvec

/-- `ρ_H(Q) = ρ^h(h^{-1/2} Q h^{-1/2}) / ρ^h(h^{-1})`. -/
def rhoH (Q : 𝔄) : ℂ := q.rhoh hS hTH (irt q.hvec * Q * irt q.hvec) / q.rhoh hS hTH q.hinv

/-- `h_N = ρ^h(h^{-1}) h`. -/
def hN : 𝔄 := q.rhoh hS hTH q.hinv • q.hvec

/-- `ρ^h(h^{-1})` is real and `1 ≤ ρ^h(h^{-1}) ≤ D²`. -/
lemma rhoh_hinv : ∃ r : ℝ, q.rhoh hS hTH q.hinv = r ∧ 1 ≤ r ∧ r ≤ Dc K ^ 2 := by
  obtain ⟨-, -, hLB, hle, -⟩ := q.hvec_spec hS hTH
  have h1 : sc 1 ≤ q.hinv := by
    have := le_irt_sq hLB hle; rwa [inv_one] at this
  have h2 : q.hinv ≤ sc (Dc K ^ 2) := by
    have := irt_sq_le hLB; rwa [inv_inv] at this
  exact (q.hTilt hS hTH).rho_bounds hS (q.hTilt_Thr hS hTH) h1 h2

lemma rhoh_hinv_ne : q.rhoh hS hTH q.hinv ≠ 0 := by
  obtain ⟨r, hr, h1, -⟩ := q.rhoh_hinv hS hTH
  rw [hr]; exact_mod_cast (by linarith : r ≠ 0)

/-- **Thm. loc3.** `μ^{-n} L^n Q → ρ_H(Q) h_N` in norm, for every `Q ∈ 𝒜_ℕ`. -/
theorem loc3 (Q : 𝔄) :
    Tendsto (fun n => (q.mu ^ n)⁻¹ • q.Lit n Q) atTop (𝓝 (q.rhoH hS hTH Q • q.hN hS hTH)) := by
  set T := q.hTilt hS hTH
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  set h := q.hvec
  set Q' := irt h * Q * irt h
  have hP := T.Pseg_tendsto hS (q.hTilt_Thr hS hTH) Q'
  have hrq : rt h * Q' * rt h = Q := by
    simp only [Q']
    calc rt h * (irt h * Q * irt h) * rt h = (rt h * irt h) * Q * (irt h * rt h) := by noncomm_ring
      _ = Q := by rw [rt_mul_irt hLB, irt_mul_rt hLB, one_mul, mul_one]
  have hform : ∀ n, rt h * T.Pseg 0 n Q' * rt h = (q.mu ^ n)⁻¹ • q.Lit n Q := by
    intro n
    rw [T.Pseg_formula]
    change rt h * (((q.hTilt hS hTH).Lam 0 n)⁻¹ • (irt h * T.Mseg 0 n (rt h * Q' * rt h) * irt h)) *
      rt h = _
    rw [q.hTilt_Lam, hrq, q.Mseg_eq_Lit T (fun _ => rfl), mul_smul_comm, smul_mul_assoc]
    congr 1
    calc rt h * (irt h * q.Lit n Q * irt h) * rt h
        = (rt h * irt h) * q.Lit n Q * (irt h * rt h) := by noncomm_ring
      _ = q.Lit n Q := by rw [rt_mul_irt hLB, irt_mul_rt hLB, one_mul, mul_one]
  have hc : Continuous fun X : 𝔄 => rt h * X * rt h :=
    (continuous_const.mul continuous_id).mul continuous_const
  have := (hc.tendsto _).comp hP
  simp only [Function.comp_def, hform] at this
  convert this using 2
  rw [mul_smul_comm, smul_mul_assoc, mul_one, rt_mul_rt hLB.nonneg]
  simp only [rhoH, hN, smul_smul]
  rw [div_mul_cancel₀ _ (q.rhoh_hinv_ne hS hTH)]
  rfl

/-- `h_N ≠ 0`. -/
lemma hN_ne : q.hN hS hTH ≠ 0 := by
  intro h0
  have hn := (q.hvec_spec hS hTH).2.1
  have : q.hvec = 0 := by
    have := congrArg (fun X => (q.rhoh hS hTH q.hinv)⁻¹ • X) h0
    simpa [hN, smul_smul, inv_mul_cancel₀ (q.rhoh_hinv_ne hS hTH)] using this
  rw [this, norm_zero] at hn; exact zero_ne_one hn

lemma smul_hN_inj {a b : ℂ} (h : a • q.hN hS hTH = b • q.hN hS hTH) : a = b := by
  by_contra hab
  have : (a - b) • q.hN hS hTH = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact hab (sub_eq_zero.mp h1)
  · exact q.hN_ne hS hTH h1

/-- `ρ_H` is linear. -/
lemma rhoH_add (X Y : 𝔄) : q.rhoH hS hTH (X + Y) = q.rhoH hS hTH X + q.rhoH hS hTH Y := by
  apply q.smul_hN_inj hS hTH
  rw [add_smul]
  refine tendsto_nhds_unique (q.loc3 hS hTH (X + Y)) ?_
  have := (q.loc3 hS hTH X).add (q.loc3 hS hTH Y)
  refine this.congr fun n => ?_
  rw [q.Lit_add, smul_add]

lemma rhoH_smul (c : ℂ) (X : 𝔄) : q.rhoH hS hTH (c • X) = c * q.rhoH hS hTH X := by
  apply q.smul_hN_inj hS hTH
  rw [mul_smul]
  refine tendsto_nhds_unique (q.loc3 hS hTH (c • X)) ?_
  refine ((q.loc3 hS hTH X).const_smul c).congr fun n => ?_
  rw [q.Lit_smul, smul_comm]

/-- **Thm. fixedPoint (eigenvalue equation).** `ρ_H(L Q) = μ ρ_H(Q)`. -/
theorem rhoH_L (Q : 𝔄) : q.rhoH hS hTH (q.M Q) = q.mu * q.rhoH hS hTH Q := by
  have hμ := q.mu_pos hS hTH
  apply q.smul_hN_inj hS hTH
  have h1 := q.loc3 hS hTH (q.M Q)
  have h2 := ((q.loc3 hS hTH Q).comp (tendsto_add_atTop_nat 1)).const_smul (q.mu : ℂ)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_) |>.trans ?_
  · simp only [Function.comp_apply]
    rw [q.Lit_succ, pow_succ, mul_inv, Complex.coe_smul, smul_smul]
    congr 1
    field_simp
  · rw [smul_smul]

/-- `ρ_H(𝟙) = 1`. -/
lemma rhoH_one : q.rhoH hS hTH 1 = 1 := by
  unfold rhoH
  rw [mul_one]
  exact div_self (q.rhoh_hinv_ne hS hTH)

/-- `ρ_H(h_N) = 1`. -/
lemma rhoH_hN : q.rhoH hS hTH (q.hN hS hTH) = 1 := by
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  have e : irt q.hvec * q.hvec * irt q.hvec = 1 := irt_mul_self_mul_irt hLB
  unfold hN
  rw [q.rhoH_smul]
  unfold rhoH
  rw [e]
  have h1 : q.rhoh hS hTH 1 = 1 := (q.hTilt hS hTH).rho_one hS (q.hTilt_Thr hS hTH)
  rw [h1, mul_one_div_cancel (q.rhoh_hinv_ne hS hTH)]

/-- `ρ_H` is positive. -/
lemma rhoH_nonneg {Q : 𝔄} (hQ : 0 ≤ Q) : ∃ r : ℝ, 0 ≤ r ∧ q.rhoH hS hTH Q = r := by
  obtain ⟨-, -, hLB, -, -⟩ := q.hvec_spec hS hTH
  have h0 : 0 ≤ irt q.hvec * Q * irt q.hvec := by
    have := conj_nonneg hQ (irt q.hvec); rwa [star_irt] at this
  obtain ⟨r, hr, hr0, -⟩ := (q.hTilt hS hTH).rho_bounds hS (q.hTilt_Thr hS hTH)
    (by rw [sc_zero]; exact h0) (le_sc_norm h0.isSelfAdjoint)
  obtain ⟨s, hs, hs1, -⟩ := q.rhoh_hinv hS hTH
  refine ⟨r / s, div_nonneg hr0 (by linarith), ?_⟩
  unfold rhoH rhoh at *
  rw [hr, hs]; push_cast; rfl

/-- **Uniqueness of the eigenstate.** A continuous linear functional with `ρ(𝟙) = 1` and
`ρ ∘ L = μ ρ` coincides with `ρ_H`. -/
theorem eigenstate_unique (ρ : 𝔄 →L[ℂ] ℂ) (h1 : ρ 1 = 1) (hL : ∀ Q, ρ (q.M Q) = q.mu * ρ Q) :
    ∀ Q, ρ Q = q.rhoH hS hTH Q := by
  have hμ := q.mu_pos hS hTH
  have hit : ∀ n Q, ρ ((q.mu ^ n)⁻¹ • q.Lit n Q) = ρ Q := by
    intro n
    induction n with
    | zero => intro Q; simp [Lit_zero]
    | succ n ih =>
      intro Q
      have hρr : ∀ (r : ℝ) (X : 𝔄), ρ (r • X) = r * ρ X := by
        intro r X; rw [← Complex.coe_smul, map_smul, smul_eq_mul]
      have hμc : (q.mu : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
      rw [← ih Q, Lit_succ', hρr, hL, hρr]
      push_cast
      rw [pow_succ]
      field_simp
  have hlim : ∀ Q, ρ Q = q.rhoH hS hTH Q * ρ (q.hN hS hTH) := by
    intro Q
    have := (ρ.continuous.tendsto _).comp (q.loc3 hS hTH Q)
    simp only [Function.comp_def, hit] at this
    rw [tendsto_const_nhds_iff.mp this, map_smul, smul_eq_mul]
  have hN1 : ρ (q.hN hS hTH) = 1 := by
    have := hlim 1; rwa [h1, q.rhoH_one, one_mul, eq_comm] at this
  intro Q; rw [hlim Q, hN1, mul_one]

/-- `L^n` is positive (as a `PMap`, it is the segment of the stationary family). -/
lemma Lit_mono (n : ℕ) {X Y : 𝔄} (h : X ≤ Y) : q.Lit n X ≤ q.Lit n Y := by
  rw [← q.Mseg_eq_Lit (q.gTilt hS) (fun _ => rfl) n 0, ← q.Mseg_eq_Lit (q.gTilt hS) (fun _ => rfl) n 0]
  exact (Tilt.Mseg _ 0 n).mono h

lemma Lit_hvec (n : ℕ) : q.Lit n q.hvec = q.mu ^ n • q.hvec := by
  induction n with
  | zero => simp [Lit_zero]
  | succ n ih =>
    rw [Lit_succ', ih, PMap.map_smul_real, (q.hvec_spec hS hTH).2.2.2.2.2.2, smul_smul, pow_succ]

/-- **Bounds on the powers.** `D^{-2} μ^n 𝟙 ≤ L^n(𝟙) ≤ D² μ^n 𝟙`. -/
theorem Lit_one_bounds (n : ℕ) :
    sc ((Dc K ^ 2)⁻¹ * q.mu ^ n) ≤ q.Lit n 1 ∧ q.Lit n 1 ≤ sc (Dc K ^ 2 * q.mu ^ n) := by
  obtain ⟨-, -, hLB, hle, -⟩ := q.hvec_spec hS hTH
  have hD := Dc_pos hS.K1
  have hμ := q.mu_pos hS hTH
  have hμn : 0 ≤ q.mu ^ n := by positivity
  have hle1 : q.hvec ≤ 1 := by rwa [sc_one] at hle
  constructor
  · have h1 := q.Lit_mono hS hTH n hle1
    rw [q.Lit_hvec hS hTH] at h1
    have h2 : q.mu ^ n • sc (Dc K ^ 2)⁻¹ ≤ q.mu ^ n • q.hvec := smul_mono hLB.le hμn
    rw [smul_sc, mul_comm] at h2
    exact le_trans h2 h1
  · have h1 : (1 : 𝔄) ≤ (Dc K ^ 2) • q.hvec := by
      have := smul_mono hLB.le (by positivity : (0 : ℝ) ≤ Dc K ^ 2)
      rwa [smul_sc, mul_inv_cancel₀ (by positivity), sc_one] at this
    have h2 := q.Lit_mono hS hTH n h1
    rw [q.Lit_smul_real, q.Lit_hvec hS hTH, smul_smul] at h2
    have h3 : (Dc K ^ 2 * q.mu ^ n) • q.hvec ≤ (Dc K ^ 2 * q.mu ^ n) • sc 1 :=
      smul_mono hle (by positivity)
    rw [smul_sc, mul_one] at h3
    exact le_trans h2 h3

end QBPType

end QTO
