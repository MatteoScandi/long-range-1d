import QTO.Main
import QTO.Admissible
import QTO.DecayRates2
import QTO.DecayRates3

open Filter Topology Finset Real

namespace Publication

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-! ### Explicit correlation decay rates (conditional on `Standing`, `Thresh`, and smallness) -/

/-- **Theorem 7, exponential rate** (`QTO.QBPType.decay_exp`). -/
theorem theorem7_rate_exponential
    {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    {c₀ ν : ℝ} (hν : 0 < ν) (hΞ : ∀ x : ℕ, Ξ x = c₀ * Real.exp (-(ν * x)))
    (hρs : 2 * (QTO.Dc K ^ 2) ^ 2 * Real.exp (-(ν * N)) ≤ q.q0 hS hTH / 2)
    (hq1 : q.qexp hS hTH < 1) :
    ∃ Cst ν' : ℝ, 0 < ν' ∧ ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * Real.exp (-(ν' * r)) :=
  q.decay_exp hS hTH hν hΞ hρs hq1

/-- **Theorem 7, sharp algebraic rate with logarithmic factor** (`QTO.QBPType.decay_algLog_sharp`). -/
theorem theorem7_rate_algebraic
    {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    {α : ℝ} (hα : 2 < α)
    (hΞ : ∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))) +
      (Real.log (Real.exp 1 + x) / (1 + x)) ^ (α - 1))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ (α - 2) < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ,
      q.Δ hS hTH r ≤ Cst * (Real.log (Real.exp 1 + r) ^ (α - 1) * (1 + r : ℝ) ^ (-(α - 2))) :=
  q.decay_algLog_sharp hS hTH hα hΞ hsmall

/-- **Theorem 7, two-body algebraic rate** (`QTO.QBPType.decay_twoBody`). -/
theorem theorem7_rate_twoBody
    {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    {α : ℝ} (hα : 2 < α)
    (hΞ : ∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ (α - 2) < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (1 + r : ℝ) ^ (-(α - 2)) :=
  q.decay_twoBody hS hTH hα hΞ hsmall

/-! ### Lifted certificates: automatic summability, admissibility, and rate smallness -/

/-- Any nonnegative profile bounded by `c₀ e^{-νx}` (`ν > 0`) is summable. -/
theorem summable_of_exp_profile {Ξ : ℕ → ℝ} {c₀ ν : ℝ} (h0 : ∀ x, 0 ≤ Ξ x)
    (hν : 0 < ν) (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * Real.exp (-(ν * x))) :
    Summable Ξ := by
  have hc0 : 0 ≤ c₀ := by
    have h := le_trans (h0 0) (hΞ 0)
    simpa using h
  have hgeom : Summable (fun x : ℕ => c₀ * (Real.exp (-ν)) ^ x) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left c₀
  refine hgeom.of_nonneg_of_le h0 fun x => ?_
  refine (hΞ x).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- Any nonnegative profile bounded by `c₀ (1+x)^{-(p+1)}` (`p > 0`) is summable. -/
theorem summable_of_rpow_profile {Ξ : ℕ → ℝ} {c₀ p : ℝ} (h0 : ∀ x, 0 ≤ Ξ x)
    (hp : 0 < p) (hc : 0 ≤ c₀) (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * (1 + x : ℝ) ^ (-(p + 1))) :
    Summable Ξ := by
  set f : ℕ → ℝ := fun j => c₀ * (1 + (0 : ℕ) + j : ℝ) ^ (-(p + 1))
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg hc (rpow_nonneg (by positivity) _)
  have hfs : ∀ n, ∑ j ∈ range n, f j ≤ c₀ * ((1 + 1 / p) * (1 + (0 : ℕ) : ℝ) ^ (-p)) := by
    intro n; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (QTO.sum_rpow_le hp 0 n) hc
  have hsf : Summable f := summable_of_sum_range_le hf0 hfs
  refine hsf.of_nonneg_of_le h0 fun j => ?_
  simpa [f] using hΞ j

/-- Progression tail `Ssum Ξ N (N - ℓ - 1)` is bounded by the full tail `∑' j, Ξ (ℓ + j)`
whenever `2ℓ + 1 ≤ N`. -/
lemma Ssum_sub_le_tailSum {Ξ : ℕ → ℝ} (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞs : Summable Ξ)
    {ℓ N : ℕ} (hN : 2 * ℓ + 1 ≤ N) :
    QTO.Ssum Ξ N (N - ℓ - 1) ≤ ∑' j, Ξ (ℓ + j) := by
  have hNpos : 0 < N := by omega
  have hinj : Function.Injective (fun s : ℕ => N - ℓ - 1 - ℓ + s * N) := fun a b hab => by
    simp only at hab
    exact Nat.eq_of_mul_eq_mul_right hNpos (by omega : a * N = b * N)
  have hs' : Summable (fun j => Ξ (ℓ + j)) := by
    have := (summable_nat_add_iff ℓ).mpr hΞs; simpa [add_comm] using this
  unfold QTO.Ssum
  calc ∑' s, Ξ (N - ℓ - 1 + s * N) = ∑' s, Ξ (ℓ + (N - ℓ - 1 - ℓ + s * N)) := by
        congr 1; ext s; congr 1; omega
    _ ≤ ∑' j, Ξ (ℓ + j) :=
        (hs'.comp_injective hinj).tsum_le_tsum_of_inj _ hinj
          (fun _ _ => hΞ0 _) (fun _ => le_rfl) hs'

/-- Upper bound on `q₀` in terms of `Ξ ℓ` and `Ssum Ξ N (N - ℓ - 1)`. -/
lemma q0_le_of_standing {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) :
    q.q0 hS hTH ≤ 1 - 1 / (K ^ 4 * QTO.Dc K ^ 2) +
      2 * (K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1))) := by
  have hD := QTO.Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  have hd : (q.hTilt hS hTH).d = 1 / (K ^ 4 * QTO.Dc K ^ 2) := q.gTilt_d hS
  have hE : (q.hTilt hS hTH).Eerr =
      K ^ 2 * QTO.Dc K ^ 4 * (Ξ ℓ + K ^ 2 * QTO.Dc K * (QTO.Aseq K Ξ N (N - ℓ - 1) - 1)) :=
    q.gTilt_Eerr hS
  have hA := hS.tail.A_sub_one_le hS.K1 (N - ℓ - 1)
  unfold QTO.QBPType.q0
  rw [hd, hE]
  have h1 : K ^ 2 * QTO.Dc K * (QTO.Aseq K Ξ N (N - ℓ - 1) - 1) ≤
      K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1) := by
    calc K ^ 2 * QTO.Dc K * (QTO.Aseq K Ξ N (N - ℓ - 1) - 1)
        ≤ K ^ 2 * QTO.Dc K * (QTO.Dc K * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1) := by ring
  have h2 : K ^ 2 * QTO.Dc K ^ 4 * (Ξ ℓ + K ^ 2 * QTO.Dc K * (QTO.Aseq K Ξ N (N - ℓ - 1) - 1)) ≤
      K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **Automatic algebraic rate smallness (`hsmall`) and admissibility for large `ℓ`**.
For any nonnegative, antitone, summable `Ξ`, `1 ≤ K`, and `0 ≤ R`, there exists `ℓ₀` such that
for all `ℓ ≥ ℓ₀`, `N ≥ 2ℓ + 1`, and `q : QTO.QBPType C N ℓ K Ξ`, both admissibility (`Standing`,
`Thresh`) and the algebraic rate smallness condition
`q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * R < 1` hold automatically. -/
theorem eventually_small_alg {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K R : ℝ}
    (hK : 1 ≤ K) (hR : 0 ≤ R) (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞa : Antitone Ξ) (hΞs : Summable Ξ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1,
      ∃ hS : QTO.Standing Ξ N ℓ K, ∀ q : QTO.QBPType C N ℓ K Ξ,
        ∃ hTH : q.Thresh hS,
          q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * R < 1 := by
  have hD := QTO.Dc_pos hK
  have hc := QTO.cc_pos hK
  have hK0 : 0 < K := by linarith
  have hcG : 0 ≤ QTO.QBPType.cG K := by unfold QTO.QBPType.cG; positivity
  have htail_t : Tendsto (fun k => ∑' j, Ξ (k + j)) atTop (𝓝 0) := by
    have := tendsto_sum_nat_add Ξ; simpa [add_comm] using this
  have hΞt : Tendsto Ξ atTop (𝓝 0) := hΞs.tendsto_atTop_zero
  set errFn : ℕ → ℝ := fun ℓ =>
    2 * (K ^ 2 * QTO.Dc K ^ 4 *
      (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))) +
    2 * (QTO.QBPType.cG K * ∑' j, Ξ (ℓ + j)) * R
  have herr_t : Tendsto errFn atTop (𝓝 0) := by
    have h1 : Tendsto (fun ℓ => Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))
        atTop (𝓝 0) := by
      simpa using hΞt.add (htail_t.const_mul (K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K))
    have h2 : Tendsto (fun ℓ => 2 * (K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j)))) atTop (𝓝 0) := by
      simpa using (h1.const_mul (K ^ 2 * QTO.Dc K ^ 4)).const_mul 2
    have h3 : Tendsto (fun ℓ => 2 * (QTO.QBPType.cG K * ∑' j, Ξ (ℓ + j)) * R) atTop (𝓝 0) := by
      simpa using ((htail_t.const_mul (QTO.QBPType.cG K)).const_mul 2).mul_const R
    simpa [errFn] using h2.add h3
  have ev_adm := QTO.eventually_admissible (C := C) hK hΞ0 hΞa hΞs
  have ev_err := herr_t.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K ^ 4 * QTO.Dc K ^ 2)))
  obtain ⟨ℓ₀, hℓ₀⟩ := (ev_adm.and ev_err).exists_forall_of_atTop
  refine ⟨ℓ₀, fun ℓ hℓ N hN => ?_⟩
  obtain ⟨hadm, herr⟩ := hℓ₀ ℓ hℓ
  obtain ⟨hS, hTH⟩ := hadm N hN
  refine ⟨hS, fun q => ⟨hTH q, ?_⟩⟩
  have hSsum := Ssum_sub_le_tailSum hΞ0 hΞs hN
  have hq0 := q0_le_of_standing q hS (hTH q)
  have hgam := q.gam_le hS (hTH q) (N - ℓ - 1)
  have h1 : K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1) ≤
      K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j) :=
    mul_le_mul_of_nonneg_left hSsum (by positivity)
  have h2 : 2 * (K ^ 2 * QTO.Dc K ^ 4 *
      (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1))) ≤
      2 * (K ^ 2 * QTO.Dc K ^ 4 *
      (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
  have h3 : 2 * (q.hTilt hS (hTH q)).gam (N - ℓ - 1) * R ≤
      2 * (QTO.QBPType.cG K * ∑' j, Ξ (ℓ + j)) * R := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hR
    exact le_trans hgam (mul_le_mul_of_nonneg_left hSsum hcG)
  dsimp [errFn] at herr
  linarith

/-- **Automatic exponential rate smallness (`hρs` and `hq1`) and admissibility for large `ℓ`**. -/
theorem eventually_small_exp {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K ν : ℝ}
    (hK : 1 ≤ K) (hν : 0 < ν) (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞa : Antitone Ξ) (hΞs : Summable Ξ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1,
      ∃ hS : QTO.Standing Ξ N ℓ K, ∀ q : QTO.QBPType C N ℓ K Ξ,
        ∃ hTH : q.Thresh hS,
          2 * (QTO.Dc K ^ 2) ^ 2 * Real.exp (-(ν * N)) ≤ q.q0 hS hTH / 2 ∧
          q.qexp hS hTH < 1 := by
  have hD := QTO.Dc_pos hK
  have hc := QTO.cc_pos hK
  have hK0 : 0 < K := by linarith
  have hcG : 0 ≤ QTO.QBPType.cG K := by unfold QTO.QBPType.cG; positivity
  have hC0 : 0 ≤ QTO.QBPType.C0 K := by unfold QTO.QBPType.C0; positivity
  set Cbar : ℝ := QTO.QBPType.C0 K / (2 * QTO.Dc K ^ 2) + 2 * QTO.QBPType.cG K / (15 / 16)
  have hCbar : 0 ≤ Cbar := by simp only [Cbar]; positivity
  have htail_t : Tendsto (fun k => ∑' j, Ξ (k + j)) atTop (𝓝 0) := by
    have := tendsto_sum_nat_add Ξ; simpa [add_comm] using this
  have hΞt : Tendsto Ξ atTop (𝓝 0) := hΞs.tendsto_atTop_zero
  set errFn : ℕ → ℝ := fun ℓ =>
    2 * (K ^ 2 * QTO.Dc K ^ 4 *
      (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))) +
    2 * Cbar * ∑' j, Ξ (ℓ + j)
  have herr_t : Tendsto errFn atTop (𝓝 0) := by
    have h1 : Tendsto (fun ℓ => Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))
        atTop (𝓝 0) := by
      simpa using hΞt.add (htail_t.const_mul (K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K))
    have h2 : Tendsto (fun ℓ => 2 * (K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j)))) atTop (𝓝 0) := by
      simpa using (h1.const_mul (K ^ 2 * QTO.Dc K ^ 4)).const_mul 2
    have h3 : Tendsto (fun ℓ => 2 * Cbar * ∑' j, Ξ (ℓ + j)) atTop (𝓝 0) := by
      simpa using htail_t.const_mul (2 * Cbar)
    simpa [errFn] using h2.add h3
  have hexp_t : Tendsto (fun ℓ : ℕ => 2 * (QTO.Dc K ^ 2) ^ 2 * Real.exp (-(ν * (ℓ : ℝ))))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun ℓ : ℕ => ν * (ℓ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hν
    have hex : Tendsto (fun ℓ : ℕ => Real.exp (-(ν * (ℓ : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
    simpa using hex.const_mul (2 * (QTO.Dc K ^ 2) ^ 2)
  have ev_adm := QTO.eventually_admissible (C := C) hK hΞ0 hΞa hΞs
  have ev_err := herr_t.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (K ^ 4 * QTO.Dc K ^ 2)))
  have ev_exp := hexp_t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 15 / 32))
  obtain ⟨ℓ₀, hℓ₀⟩ := ((ev_adm.and ev_err).and ev_exp).exists_forall_of_atTop
  refine ⟨ℓ₀, fun ℓ hℓ N hN => ?_⟩
  obtain ⟨⟨hadm, herr⟩, hexp⟩ := hℓ₀ ℓ hℓ
  obtain ⟨hS, hTH⟩ := hadm N hN
  refine ⟨hS, fun q => ⟨hTH q, ?_, ?_⟩⟩
  · have hq015 := (q.q0_bounds hS (hTH q)).1
    have hNle : (ℓ : ℝ) ≤ N := by exact_mod_cast (show ℓ ≤ N by omega)
    have hexpN : Real.exp (-(ν * N)) ≤ Real.exp (-(ν * (ℓ : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : 2 * (QTO.Dc K ^ 2) ^ 2 * Real.exp (-(ν * N)) ≤
        2 * (QTO.Dc K ^ 2) ^ 2 * Real.exp (-(ν * (ℓ : ℝ))) :=
      mul_le_mul_of_nonneg_left hexpN (by positivity)
    linarith [hexp.le]
  · have hq015 := (q.q0_bounds hS (hTH q)).1
    have hSsum := Ssum_sub_le_tailSum hΞ0 hΞs hN
    have hq0 := q0_le_of_standing q hS (hTH q)
    have hCexp : q.Cexp hS (hTH q) ≤ Cbar := by
      unfold QTO.QBPType.Cexp Cbar
      gcongr
    have hS0 := hS.tail.S_nonneg (N - ℓ - 1)
    have h1 : K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1) ≤
        K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j) :=
      mul_le_mul_of_nonneg_left hSsum (by positivity)
    have h2 : 2 * (K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * QTO.Ssum Ξ N (N - ℓ - 1))) ≤
        2 * (K ^ 2 * QTO.Dc K ^ 4 *
        (Ξ ℓ + K ^ 2 * QTO.Dc K ^ 2 * QTO.cc K * ∑' j, Ξ (ℓ + j))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
    have h3 : 2 * q.Cexp hS (hTH q) * QTO.Ssum Ξ N (N - ℓ - 1) ≤
        2 * Cbar * ∑' j, Ξ (ℓ + j) := by
      calc 2 * q.Cexp hS (hTH q) * QTO.Ssum Ξ N (N - ℓ - 1)
          ≤ 2 * Cbar * QTO.Ssum Ξ N (N - ℓ - 1) := by gcongr
        _ ≤ 2 * Cbar * ∑' j, Ξ (ℓ + j) := mul_le_mul_of_nonneg_left hSsum (by positivity)
    unfold QTO.QBPType.qexp
    dsimp [errFn] at herr
    linarith

/-- **Lifted Theorem 7, exponential rate** (without assuming `Standing`, `Thresh`, `Summable`,
`hρs`, or `hq1`): for any `c₀ ≥ 0`, `ν > 0`, `K ≥ 1`, and `Ξ(x) = c₀ e^{-νx}`, for all large
`ℓ` and `N ≥ 2ℓ + 1`, `Standing` and `Thresh` hold and `Δ(r) ≤ C e^{-ν' r}` with `ν' > 0`. -/
theorem theorem7_rate_exponential_unconditional
    {C : QTO.Chain 𝔄} {K c₀ ν : ℝ} {Ξ : ℕ → ℝ}
    (hK : 1 ≤ K) (hc₀ : 0 ≤ c₀) (hν : 0 < ν)
    (hΞ : ∀ x : ℕ, Ξ x = c₀ * Real.exp (-(ν * x))) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1, ∀ (q : QTO.QBPType C N ℓ K Ξ),
      ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) (Cst ν' : ℝ),
        0 < ν' ∧ ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * Real.exp (-(ν' * r)) := by
  have h0 : ∀ x, 0 ≤ Ξ x := fun x => by rw [hΞ x]; positivity
  have hanti : Antitone Ξ := fun a b hab => by
    rw [hΞ a, hΞ b]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    nlinarith
  have hsum : Summable Ξ :=
    summable_of_exp_profile h0 hν (fun x => le_of_eq (hΞ x))
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_small_exp (C := C) hK hν h0 hanti hsum
  refine ⟨ℓ₀, fun ℓ hℓ N hN q => ?_⟩
  obtain ⟨hS, hq⟩ := hℓ₀ ℓ hℓ N hN
  obtain ⟨hTH, hρs, hq1⟩ := hq q
  obtain ⟨Cst, ν', hν', hrate⟩ := q.decay_exp hS hTH hν hΞ hρs hq1
  exact ⟨hS, hTH, Cst, ν', hν', hrate⟩

/-- **Lifted Theorem 7, sharp algebraic rate** (without assuming `Standing`, `Thresh`, or `hsmall`):
for any nonnegative, antitone, summable `Ξ` satisfying the manuscript's algebraic bound (`α > 2`),
for all large `ℓ` and `N ≥ 2ℓ + 1`, `Standing` and `Thresh` hold and
`Δ(r) ≤ C log^{α-1}(e+r) (1+r)^{-(α-2)}`. -/
theorem theorem7_rate_algebraic_unconditional
    {C : QTO.Chain 𝔄} {K α : ℝ} {Ξ : ℕ → ℝ}
    (hK : 1 ≤ K) (hα : 2 < α) (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞa : Antitone Ξ) (hΞs : Summable Ξ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1,
      (∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))) +
        (Real.log (Real.exp 1 + x) / (1 + x)) ^ (α - 1)) →
      ∀ (q : QTO.QBPType C N ℓ K Ξ),
        ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) (Cst : ℝ),
          ∀ r : ℕ,
            q.Δ hS hTH r ≤
              Cst * (Real.log (Real.exp 1 + r) ^ (α - 1) * (1 + r : ℝ) ^ (-(α - 2))) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_small_alg (C := C) (R := 2 ^ (α - 2)) hK (by positivity)
    hΞ0 hΞa hΞs
  refine ⟨ℓ₀, fun ℓ hℓ N hN hΞ q => ?_⟩
  obtain ⟨hS, hq⟩ := hℓ₀ ℓ hℓ N hN
  obtain ⟨hTH, hsmall⟩ := hq q
  obtain ⟨Cst, hrate⟩ := q.decay_algLog_sharp hS hTH hα hΞ hsmall
  exact ⟨hS, hTH, Cst, hrate⟩

/-- **Lifted Theorem 7, two-body algebraic rate** (without assuming `Standing`, `Thresh`,
`Summable`, or `hsmall`). -/
theorem theorem7_rate_twoBody_unconditional
    {C : QTO.Chain 𝔄} {K α : ℝ} {Ξ : ℕ → ℝ}
    (hK : 1 ≤ K) (hα : 2 < α) (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞa : Antitone Ξ) (hΞs : Summable Ξ) :
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1,
      (∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2)))) →
      ∀ (q : QTO.QBPType C N ℓ K Ξ),
        ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) (Cst : ℝ),
          ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (1 + r : ℝ) ^ (-(α - 2)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_small_alg (C := C) (R := 2 ^ (α - 2)) hK (by positivity)
    hΞ0 hΞa hΞs
  refine ⟨ℓ₀, fun ℓ hℓ N hN hΞ q => ?_⟩
  obtain ⟨hS, hq⟩ := hℓ₀ ℓ hℓ N hN
  obtain ⟨hTH, hsmall⟩ := hq q
  obtain ⟨Cst, hrate⟩ := q.decay_twoBody hS hTH hα hΞ hsmall
  exact ⟨hS, hTH, Cst, hrate⟩

end Publication
