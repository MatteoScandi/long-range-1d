import QTO.Recursion

/-!
# The Perron–Frobenius eigenvector without a fixed-point theorem

For a map `L` of QBP type (stationary), define `g_0 = 𝟙`, `g_{n+1} = L(g_n)/‖L(g_n)‖`. The sequence
stays in the cone, and the non-stationary tilted family built on it satisfies the hypotheses of the
abstract contraction lemma. Uniform decay of the spectral diameter then shows that `(g_n)` is Cauchy:

  `‖g_{n+p} − g_n‖ ≤ D² osc(P^{(0,n)} g_p) → 0`  uniformly in `p`.

Its limit `h` satisfies `L h = μ h`. This replaces the Schauder–Tychonoff argument of
Thm. fixedPoint for `h` (and, below, also for `ρ_H`).
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

lemma norm_sc (r : ℝ) (hr : 0 ≤ r) : ‖(sc r : 𝔄)‖ = r := by
  rw [sc_eq_smul, norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr]

lemma norm_smul_of_nonneg {X : 𝔄} {r : ℝ} (hr : 0 ≤ r) : ‖r • X‖ = r * ‖X‖ := by
  rw [norm_smul, Real.norm_of_nonneg hr]

lemma one_mem_cone {A : ℕ → ℝ} (hA : ∀ k, 1 ≤ A k) : (1 : 𝔄) ∈ Cone C A := by
  refine ⟨zero_le_one, fun k => ⟨?_, ?_⟩⟩
  · rw [C.E_one, ← sc_one, smul_sc, mul_one]
    exact sc_le_sc (inv_le_one_of_one_le₀ (hA k))
  · rw [C.E_one, ← sc_one, smul_sc, mul_one]; exact sc_le_sc (hA k)

lemma rt_one' : rt (1 : 𝔄) = 1 := by
  rw [← sc_one, rt_sc zero_le_one, Real.sqrt_one]

namespace QBPType

variable (q : QBPType C N ℓ K Ξ)

/-- The normalised iterates `g_n`. -/
def gseq : ℕ → 𝔄
  | 0 => 1
  | n + 1 => (‖q.M (gseq n)‖)⁻¹ • q.M (gseq n)

/-- `λ_n = ‖L(g_n)‖`. -/
def lseq (n : ℕ) : ℝ := ‖q.M (q.gseq n)‖

variable (hS : Standing Ξ N ℓ K)
include hS

/-- Lower bound for `L` on norm-one cone elements. -/
lemma M_low {Q : 𝔄} (hQ : Q ∈ Cone C (Aseq K Ξ N)) (hn : ‖Q‖ = 1) :
    sc (C.Z N / (K ^ 2 * Dc K ^ 2)) ≤ q.M Q := by
  have hA := hS.tail.one_le_A hS.K1
  have hK : 1 ≤ K := hS.K1
  have hl := Cone.low hA hQ
  rw [hn] at hl
  have h1 := q.M.mono hl
  rw [PMap.map_sc] at h1
  have h2 := (Lmap_one_bounds (C := C) (N := N) q.dΨ).1
  have hA0 : Aseq K Ξ N 0 ≤ Dc K := hS.tail.A_le_D 0
  have hA0p : 0 < Aseq K Ξ N 0 := hS.tail.A_pos hK 0
  have hD : 0 < Dc K := Dc_pos hK
  refine le_trans ?_ h1
  calc sc (C.Z N / (K ^ 2 * Dc K ^ 2)) ≤ sc (1 / Aseq K Ξ N 0 ^ 2 * ((K ^ 2)⁻¹ * C.Z N)) := by
        apply sc_le_sc
        have hZ := C.Z_pos N
        have : 1 / Dc K ^ 2 ≤ 1 / Aseq K Ξ N 0 ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hA0p.le hA0 2)
        calc C.Z N / (K ^ 2 * Dc K ^ 2) = 1 / Dc K ^ 2 * ((K ^ 2)⁻¹ * C.Z N) := by field_simp
          _ ≤ _ := by gcongr
    _ = (1 / Aseq K Ξ N 0 ^ 2) • sc ((K ^ 2)⁻¹ * C.Z N) := (smul_sc _ _).symm
    _ ≤ _ := smul_mono h2 (by positivity)

/-- Properties of the iterates. -/
lemma gseq_props (n : ℕ) : q.gseq n ∈ Cone C (Aseq K Ξ N) ∧ ‖q.gseq n‖ = 1 := by
  have hA := hS.tail.one_le_A hS.K1
  induction n with
  | zero => exact ⟨one_mem_cone hA, norm_one⟩
  | succ n ih =>
    have hMQ := q.cone_invariant hS ih.1
    have hlow := q.M_low hS ih.1 ih.2
    have hpos : 0 < ‖q.M (q.gseq n)‖ := by
      have hZ := C.Z_pos N
      have hK : 0 < K := by linarith [hS.K1]
      have hD := Dc_pos hS.K1
      have := norm_mono (sc_nonneg (by positivity)) hlow
      rw [norm_sc _ (by positivity)] at this
      exact lt_of_lt_of_le (by positivity) this
    refine ⟨Cone.smul_mem hA hMQ (inv_nonneg.mpr hpos.le), ?_⟩
    show ‖(‖q.M (q.gseq n)‖)⁻¹ • q.M (q.gseq n)‖ = 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

lemma lseq_bounds (n : ℕ) :
    C.Z N / (K ^ 2 * Dc K ^ 2) ≤ q.lseq n ∧ q.lseq n ≤ K ^ 2 * C.Z N := by
  obtain ⟨hc, hn⟩ := q.gseq_props hS n
  have hZ := C.Z_pos N
  have hK : 0 < K := by linarith [hS.K1]
  have hD := Dc_pos hS.K1
  constructor
  · have := norm_mono (sc_nonneg (by positivity)) (q.M_low hS hc hn)
    rwa [norm_sc _ (by positivity)] at this
  · have := norm_Lmap_le (C := C) (N := N) q.dΨ (q.gseq n)
    rw [hn, mul_one] at this; exact this

lemma lseq_pos (n : ℕ) : 0 < q.lseq n := by
  have := (q.lseq_bounds hS n).1
  have hZ := C.Z_pos N
  have hK : 0 < K := by linarith [hS.K1]
  have hD := Dc_pos hS.K1
  exact lt_of_lt_of_le (by positivity) this

lemma gseq_eig (n : ℕ) : q.M (q.gseq n) = q.lseq n • q.gseq (n + 1) := by
  show q.M (q.gseq n) = q.lseq n • ((‖q.M (q.gseq n)‖)⁻¹ • q.M (q.gseq n))
  have h := (q.lseq_pos hS n).ne'
  rw [smul_smul, show ‖q.M (q.gseq n)‖ = q.lseq n from rfl, mul_inv_cancel₀ h, one_smul]

lemma gseq_LB (n : ℕ) : LB (Dc K ^ 2)⁻¹ (q.gseq n) := by
  obtain ⟨hc, hn⟩ := q.gseq_props hS n
  have hA := hS.tail.one_le_A hS.K1
  have hD := Dc_pos hS.K1
  refine ⟨by positivity, hc.1.isSelfAdjoint, ?_⟩
  refine le_trans (sc_le_sc ?_) (Cone.low hA hc)
  rw [hn]
  have hA0 : Aseq K Ξ N 0 ≤ Dc K := hS.tail.A_le_D 0
  have hA0p : 0 < Aseq K Ξ N 0 := hS.tail.A_pos hS.K1 0
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hA0p.le hA0 2)

lemma gseq_le (n : ℕ) : q.gseq n ≤ sc 1 := by
  obtain ⟨hc, hn⟩ := q.gseq_props hS n
  have := le_sc_norm hc.1.isSelfAdjoint
  rwa [hn] at this

/-- The non-stationary tilted family built on the iterates. -/
def gTilt : Tilt C N ℓ K Ξ where
  q _ := q
  f := q.gseq
  lam := q.lseq
  fm := (Dc K ^ 2)⁻¹
  fp := 1
  Lm := (K ^ 2 * Dc K ^ 2)⁻¹
  Lp := K ^ 2
  Lm_pos := by have := Dc_pos hS.K1; have : 0 < K := by linarith [hS.K1]
               positivity
  eig := q.gseq_eig hS
  cone := fun n => (q.gseq_props hS n).1
  flb := q.gseq_LB hS
  fub := q.gseq_le hS
  lam_lo := fun n => by
    have := (q.lseq_bounds hS n).1; rw [div_eq_inv_mul] at this; exact this
  lam_hi := fun n => (q.lseq_bounds hS n).2


lemma gTilt_f (n : ℕ) : (q.gTilt hS).f n = q.gseq n := rfl
lemma gTilt_M (i : ℕ) (X : 𝔄) : (q.gTilt hS).M i X = q.M X := rfl

/-- `𝓜^{(i,n)} g_p` is a positive multiple of `g_{p+n}`. -/
lemma Mseg_gseq (n : ℕ) : ∀ i p, ∃ c : ℝ, 0 < c ∧
    (q.gTilt hS).Mseg i n (q.gseq p) = c • q.gseq (p + n) := by
  induction n with
  | zero => intro i p; exact ⟨1, one_pos, by simp [Tilt.Mseg_zero]⟩
  | succ n ih =>
    intro i p
    obtain ⟨c, hc, he⟩ := ih (i + 1) (p + 1)
    refine ⟨q.lseq p * c, mul_pos (q.lseq_pos hS p) hc, ?_⟩
    rw [Tilt.Mseg_succ, q.gTilt_M hS, q.gseq_eig hS, PMap.map_smul_real, he, smul_smul,
      show p + 1 + n = p + (n + 1) by ring]

/-- **Comparison.** `‖g_{p+n} − g_n‖ ≤ D² osc(P^{(0,n)} g_p)`. -/
lemma gseq_close (n p : ℕ) :
    ‖q.gseq (p + n) - q.gseq n‖ ≤ Dc K ^ 2 * osc ((q.gTilt hS).Pseg 0 n (q.gseq p)) := by
  set Y := (q.gTilt hS).Pseg 0 n (q.gseq p)
  have hD := Dc_pos hS.K1
  have hgn := q.gseq_props hS n
  have hgp := q.gseq_props hS (p + n)
  have hLBn := q.gseq_LB hS n
  obtain ⟨c, hc, hM⟩ := q.Mseg_gseq hS n 0 p
  have hΛ := (q.gTilt hS).Lam_pos 0 n
  set α := ((q.gTilt hS).Lam 0 n)⁻¹ * c
  have hα : 0 < α := mul_pos (inv_pos.mpr hΛ) hc
  -- `Z := √g_n Y √g_n = α g_{p+n}`
  have hY : Y = α • (irt (q.gseq n) * q.gseq (p + n) * irt (q.gseq n)) := by
    show (q.gTilt hS).Pseg 0 n (q.gseq p) = _
    rw [(q.gTilt hS).Pseg_formula]
    change ((q.gTilt hS).Lam 0 n)⁻¹ • (irt (q.gseq (0 + n)) *
      (q.gTilt hS).Mseg 0 n (rt 1 * q.gseq p * rt 1) * irt (q.gseq (0 + n))) = _
    rw [zero_add, rt_one', one_mul, mul_one, hM, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hZ : rt (q.gseq n) * Y * rt (q.gseq n) = α • q.gseq (p + n) := by
    rw [hY, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc rt (q.gseq n) * (irt (q.gseq n) * q.gseq (p + n) * irt (q.gseq n)) * rt (q.gseq n)
        = (rt (q.gseq n) * irt (q.gseq n)) * q.gseq (p + n) *
            (irt (q.gseq n) * rt (q.gseq n)) := by noncomm_ring
      _ = _ := by rw [rt_mul_irt hLBn, irt_mul_rt hLBn, one_mul, mul_one]
  have hYsa : IsSelfAdjoint Y := ((q.gTilt hS).Pseg 0 n).sa (q.gseq_props hS p).1.1.isSelfAdjoint
  have hY0 : 0 ≤ Y := ((q.gTilt hS).Pseg 0 n).map_nonneg (q.gseq_props hS p).1.1
  -- lower bound `α ≥ D⁻²`
  have hαlo : (Dc K ^ 2)⁻¹ ≤ α := by
    have h1 : sc (Dc K ^ 2)⁻¹ ≤ Y := by
      have := ((q.gTilt hS).Pseg 0 n).mono (q.gseq_LB hS p).le
      rwa [PMap.map_sc, Tilt.Pseg_one, ← sc_eq_smul] at this
    have h2 := conj_le h1 (rt (q.gseq n))
    rw [conj_sc_eq, star_rt, rt_mul_rt hgn.1.1, hZ] at h2
    have h3 := norm_mono (smul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hgn.1.1) h2
    rwa [norm_smul_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), norm_smul_of_nonneg hα.le,
      hgn.2, hgp.2, mul_one, mul_one] at h3
  -- the oscillation gives a near-centre
  suffices H : ∀ ε > 0, ‖q.gseq (p + n) - q.gseq n‖ ≤ Dc K ^ 2 * (osc Y + 2 * ε) by
    apply le_of_forall_pos_lt_add
    intro δ hδ
    have hε : 0 < δ / (4 * Dc K ^ 2) := by positivity
    have := H _ hε
    have e : Dc K ^ 2 * (osc Y + 2 * (δ / (4 * Dc K ^ 2))) = Dc K ^ 2 * osc Y + δ / 2 := by
      field_simp; ring
    linarith
  intro ε hε
  obtain ⟨t0, ht0⟩ := exists_center hYsa hε
  set δ := osc Y / 2 + ε
  -- WLOG the centre is nonnegative
  obtain ⟨t, ht, hYt⟩ : ∃ t : ℝ, 0 ≤ t ∧ ‖Y - sc t‖ ≤ δ := by
    by_cases h : 0 ≤ t0
    · exact ⟨t0, h, ht0⟩
    · refine ⟨0, le_rfl, le_trans ?_ ht0⟩
      rw [sc_zero, sub_zero]
      apply norm_mono hY0
      have : (0 : 𝔄) ≤ - sc t0 := by rw [← sc_neg]; exact sc_nonneg (by linarith)
      calc Y = Y + 0 := by rw [add_zero]
        _ ≤ Y + -sc t0 := add_le_add le_rfl this
        _ = Y - sc t0 := by abel
  -- conjugate by `√g_n`
  have hrt : ‖rt (q.gseq n)‖ ^ 2 ≤ 1 := norm_rt_sq_le hgn.1.1 (q.gseq_le hS n) zero_le_one
  have hsc : rt (q.gseq n) * sc t * rt (q.gseq n) = t • q.gseq n := by
    have := conj_sc_eq (rt (q.gseq n)) t
    rwa [star_rt, rt_mul_rt hgn.1.1] at this
  have hconj : ‖α • q.gseq (p + n) - t • q.gseq n‖ ≤ δ := by
    have e : α • q.gseq (p + n) - t • q.gseq n =
        star (rt (q.gseq n)) * (Y - sc t) * rt (q.gseq n) := by
      rw [star_rt, mul_sub, sub_mul, hZ, hsc]
    rw [e]
    refine le_trans (norm_conj_le _ _) ?_
    have := norm_nonneg (Y - sc t)
    nlinarith
  have hat : |α - t| ≤ δ := by
    have := abs_norm_sub_norm_le (α • q.gseq (p + n)) (t • q.gseq n)
    rw [norm_smul_of_nonneg hα.le, norm_smul_of_nonneg ht, hgp.2, hgn.2, mul_one, mul_one] at this
    linarith
  have e : q.gseq (p + n) - q.gseq n =
      α⁻¹ • ((α • q.gseq (p + n) - t • q.gseq n) + (t - α) • q.gseq n) := by
    rw [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, smul_smul, sub_smul,
      smul_sub, smul_smul, smul_smul]
    rw [show α⁻¹ * α = 1 from inv_mul_cancel₀ hα.ne', one_smul]
    abel
  rw [e, norm_smul_of_nonneg (inv_nonneg.mpr hα.le)]
  have h1 : ‖(α • q.gseq (p + n) - t • q.gseq n) + (t - α) • q.gseq n‖ ≤ 2 * δ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_smul, hgn.2, mul_one, Real.norm_eq_abs, abs_sub_comm]
    linarith
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hYt
  have h2 : α⁻¹ ≤ Dc K ^ 2 := by
    rw [inv_le_comm₀ hα (by positivity)]; exact hαlo
  calc α⁻¹ * ‖_‖ ≤ Dc K ^ 2 * (2 * δ) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = Dc K ^ 2 * (osc Y + 2 * ε) := by simp only [δ]; ring


/-- The threshold hypothesis for the iterate family (later discharged from the QBP rates). -/
def Thresh : Prop :=
  2 * (q.gTilt hS).Eerr + 2 * (q.gTilt hS).gam (N - ℓ - 1) < (q.gTilt hS).d

/-- **The iterates are Cauchy.** -/
theorem gseq_cauchy (hTH : q.Thresh hS) : CauchySeq q.gseq := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hA := hS.tail.one_le_A hS.K1
  have hD := Dc_pos hS.K1
  have hη : Tendsto (fun k => Aseq K Ξ N k - 1) atTop (𝓝 0) := by
    simpa using (hS.tail.A_tendsto hN hS.K1).sub_const 1
  have hdec := (q.gTilt hS).osc_decay hS hTH _ hη (Set.range q.gseq) (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨hc, hn⟩ := q.gseq_props hS p
    refine ⟨hc.1.isSelfAdjoint, ?_, fun k => ?_⟩
    · have := osc_le_two_norm hc.1.isSelfAdjoint; rwa [hn, mul_one] at this
    · have := Cone.loc hA hc k; rwa [hn, mul_one] at this)
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n0, hn0⟩ := hdec (ε / (2 * Dc K ^ 2)) (by positivity)
  refine ⟨n0, fun m hm => ?_⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [dist_eq_norm]
  calc ‖q.gseq (p + n0) - q.gseq n0‖
      ≤ Dc K ^ 2 * osc ((q.gTilt hS).Pseg 0 n0 (q.gseq p)) := q.gseq_close hS n0 p
    _ ≤ Dc K ^ 2 * (ε / (2 * Dc K ^ 2)) :=
        mul_le_mul_of_nonneg_left (hn0 n0 le_rfl _ ⟨p, rfl⟩) (by positivity)
    _ < ε := by field_simp; linarith

end QBPType

/-- Positive maps are continuous. -/
lemma PMap.continuous (f : PMap 𝔄) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f.toLin (2 * ‖f 1‖) (fun X => f.norm_le X)

namespace QBPType

variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K)

/-- The Perron–Frobenius vector `h = lim g_n`. -/
def hvec : 𝔄 := limUnder atTop q.gseq

/-- `μ = ‖L h‖`. -/
def mu : ℝ := ‖q.M q.hvec‖

include hS

lemma gseq_tendsto (hTH : q.Thresh hS) : Tendsto q.gseq atTop (𝓝 q.hvec) :=
  (q.gseq_cauchy hS hTH).tendsto_limUnder

/-- Properties of `h` and `μ`, and the eigenvalue equation `L h = μ h`. -/
theorem hvec_spec (hTH : q.Thresh hS) :
    q.hvec ∈ Cone C (Aseq K Ξ N) ∧ ‖q.hvec‖ = 1 ∧ LB (Dc K ^ 2)⁻¹ q.hvec ∧ q.hvec ≤ sc 1 ∧
    C.Z N / (K ^ 2 * Dc K ^ 2) ≤ q.mu ∧ q.mu ≤ K ^ 2 * C.Z N ∧
    q.M q.hvec = q.mu • q.hvec := by
  have hA := hS.tail.one_le_A hS.K1
  have ht := q.gseq_tendsto hS hTH
  have hcone : q.hvec ∈ Cone C (Aseq K Ξ N) :=
    (Cone.isClosed (C := C) hA).mem_of_tendsto ht
      (Eventually.of_forall fun n => (q.gseq_props hS n).1)
  have hnorm : ‖q.hvec‖ = 1 :=
    tendsto_nhds_unique (ht.norm) (by simp [fun n => (q.gseq_props hS n).2])
  have hMt : Tendsto (fun n => q.M (q.gseq n)) atTop (𝓝 (q.M q.hvec)) :=
    (q.M.continuous.tendsto _).comp ht
  have hlt : Tendsto q.lseq atTop (𝓝 q.mu) := hMt.norm
  have hlo : C.Z N / (K ^ 2 * Dc K ^ 2) ≤ q.mu :=
    ge_of_tendsto' hlt fun n => (q.lseq_bounds hS n).1
  have hhi : q.mu ≤ K ^ 2 * C.Z N :=
    le_of_tendsto' hlt fun n => (q.lseq_bounds hS n).2
  have hmu : 0 < q.mu := by
    have hZ := C.Z_pos N
    have hK : 0 < K := by linarith [hS.K1]
    have hD := Dc_pos hS.K1
    exact lt_of_lt_of_le (by positivity) hlo
  have hD := Dc_pos hS.K1
  refine ⟨hcone, hnorm, ⟨by positivity, hcone.1.isSelfAdjoint, ?_⟩, ?_, hlo, hhi, ?_⟩
  · refine le_trans (sc_le_sc ?_) (Cone.low hA hcone)
    rw [hnorm]
    have hA0 : Aseq K Ξ N 0 ≤ Dc K := hS.tail.A_le_D 0
    have hA0p : 0 < Aseq K Ξ N 0 := hS.tail.A_pos hS.K1 0
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hA0p.le hA0 2)
  · have := le_sc_norm hcone.1.isSelfAdjoint; rwa [hnorm] at this
  · -- `g_{n+1} = λ_n⁻¹ L g_n → μ⁻¹ L h`
    have h1 : Tendsto (fun n => q.gseq (n + 1)) atTop (𝓝 ((q.mu)⁻¹ • q.M q.hvec)) := by
      have := (hlt.inv₀ hmu.ne').smul hMt
      refine this.congr fun n => ?_
      rfl
    have h2 : Tendsto (fun n => q.gseq (n + 1)) atTop (𝓝 q.hvec) := ht.comp (tendsto_add_atTop_nat 1)
    have e := tendsto_nhds_unique h2 h1
    calc q.M q.hvec = q.mu • ((q.mu)⁻¹ • q.M q.hvec) := by
          rw [smul_smul, mul_inv_cancel₀ hmu.ne', one_smul]
      _ = q.mu • q.hvec := by rw [← e]

end QBPType

end QTO
