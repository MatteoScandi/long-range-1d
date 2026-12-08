import QTO.DecayCorr
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rates for the decay of correlations

We bound the forgetting coefficient `η_N` quantitatively, which turns the correlation profile
`Δ(r) = min{6, 3c₁ S_N(⌊r/2⌋) + 6 η_N(⌊r/2N⌋ − 1)}` into explicit rates.

Both arguments of the manuscript are certified. After `⌊b/N⌋ + 1` steps every tilted observable
lies in the class `𝒳_C(r) = {osc ≤ r, ‖·‖_k ≤ C r S_N(k)}` with `r = 2D²` (`tilt_class`).

* **Exponential regime** (`forget_exp`). If `S_N(k+N) ≤ ρ S_N(k)` with `ρ` small, one step of `P`
  maps `𝒳_C(r)` into `𝒳_C(q r)`, so `η_N(n) ≤ 4D² qⁿ`.
* **Algebraic regime** (`forget_alg`). The spectral diameters satisfy
  `O(n+1) ≤ q₀ O(n) + 2γ(m) O(⌊n/2⌋) + e(n)` with `e(n) ≲ S_N(⌈n/2⌉N)`. If `S_N(⌈n/2⌉N) ≤ c g(n)`
  for a doubling profile `g` with `g(n+1)/g(n) → 1`, then `η_N(n) ≤ C g(n)`
  (abstract lemma `rate_recursion`, a one-step version of the doubling argument).

Concrete profiles (`DecayRates2.lean`): `Ξ(x) = c₀e^{-νx}` gives `Δ(r) ≤ C e^{-ν'r}`, and
`Ξ(x) ≤ c₀(1+x)^{-(p+1)}` gives `Δ(r) ≤ C (1+r)^{-p}`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-- **Recursion lemma** (doubling argument). Let `O(n+1) ≤ q O(n) + a O(⌊n/2⌋) + E g(n)` with
`O ≤ B₀`, `g > 0`, `g(⌊n/2⌋) ≤ D₂ g(n)`, and `θ g(n) ≤ g(n+1)` for `n ≥ n₁`, where
`q + a D₂ < θ`. Then `O(n) ≤ C g(n)` with an explicit `C`. -/
theorem rate_recursion (O g : ℕ → ℝ) {q a E D₂ θ B₀ : ℝ} (n₁ : ℕ) (hg : ∀ n, 0 < g n)
    (hdbl : ∀ n, g (n / 2) ≤ D₂ * g n) (hratio : ∀ n, n₁ ≤ n → θ * g n ≤ g (n + 1))
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hθ : q + a * D₂ < θ) (hE : 0 ≤ E) (hB : 0 ≤ B₀)
    (hO : ∀ n, O n ≤ B₀) (hrec : ∀ n, O (n + 1) ≤ q * O n + a * O (n / 2) + E * g n) :
    ∀ n, O n ≤ (B₀ * ∑ i ∈ range (n₁ + 1), (g i)⁻¹ + E / (θ - q - a * D₂)) * g n := by
  set C := B₀ * ∑ i ∈ range (n₁ + 1), (g i)⁻¹ + E / (θ - q - a * D₂)
  have hgap : 0 < θ - q - a * D₂ := by linarith
  have hsum0 : 0 ≤ ∑ i ∈ range (n₁ + 1), (g i)⁻¹ := sum_nonneg fun i _ => (inv_pos.mpr (hg i)).le
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg hB hsum0) (div_nonneg hE hgap.le)
  have hCE : E ≤ C * (θ - q - a * D₂) := by
    have : E / (θ - q - a * D₂) ≤ C := le_add_of_nonneg_left (mul_nonneg hB hsum0)
    rwa [div_le_iff₀ hgap] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n ≤ n₁
  · have h1 : (g n)⁻¹ ≤ ∑ i ∈ range (n₁ + 1), (g i)⁻¹ :=
      single_le_sum (f := fun i => (g i)⁻¹) (fun i _ => (inv_pos.mpr (hg i)).le)
        (mem_range.mpr (by omega))
    have h2 : B₀ ≤ C * g n := by
      have : B₀ * (g n)⁻¹ ≤ C := le_trans (mul_le_mul_of_nonneg_left h1 hB)
        (le_add_of_nonneg_right (div_nonneg hE hgap.le))
      rwa [← div_eq_mul_inv, div_le_iff₀ (hg n)] at this
    exact le_trans (hO n) h2
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h1 := ih n' (by omega)
    have h2 := ih (n' / 2) (by omega)
    have h3 := hdbl n'
    have h4 := hratio n' (by omega)
    have hgn := hg n'
    calc O (n' + 1) ≤ q * O n' + a * O (n' / 2) + E * g n' := hrec n'
      _ ≤ q * (C * g n') + a * (C * (D₂ * g n')) + E * g n' := by
          gcongr
          exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hC0)
      _ = (C * (q + a * D₂) + E) * g n' := by ring
      _ ≤ (C * θ) * g n' := by gcongr; nlinarith
      _ = C * (θ * g n') := by ring
      _ ≤ C * g (n' + 1) := mul_le_mul_of_nonneg_left h4 hC0

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- `A_k − 1 ≤ D c S_N(k)`. -/
lemma TailFn.A_sub_one_le {Ξ : ℕ → ℝ} {N : ℕ} (hΞ : TailFn Ξ N) {K : ℝ} (hK : 1 ≤ K) (k : ℕ) :
    Aseq K Ξ N k - 1 ≤ Dc K * cc K * Ssum Ξ N k := by
  have hD1 := one_le_Dc hK
  have hD4 : 4 ≤ Dc K := by unfold Dc; nlinarith [one_le_pow₀ (n := 4) hK]
  have hc := cc_pos hK
  have hS := hΞ.S_nonneg k
  set y := cc K * Ssum Ξ N k
  have hy : 0 ≤ y := by positivity
  by_cases h : Real.exp y ≤ Dc K
  · have hA : Aseq K Ξ N k = Real.exp y := min_eq_right h
    rw [hA]
    have := exp_sub_one_le_mul_exp y
    calc Real.exp y - 1 ≤ y * Real.exp y := this
      _ ≤ y * Dc K := mul_le_mul_of_nonneg_left h hy
      _ = Dc K * cc K * Ssum Ξ N k := by simp only [y]; ring
  · push Not at h
    have hA : Aseq K Ξ N k = Dc K := min_eq_left h.le
    rw [hA]
    have hy1 : 1 ≤ y := by
      by_contra hlt
      push Not at hlt
      have : Real.exp y < Real.exp 1 := Real.exp_lt_exp.mpr hlt
      have he : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_three; linarith
      linarith
    calc Dc K - 1 ≤ Dc K * 1 := by linarith
      _ ≤ Dc K * y := mul_le_mul_of_nonneg_left hy1 (by linarith)
      _ = Dc K * cc K * Ssum Ξ N k := by simp only [y]; ring

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- The constant `c_γ = D⁶(5Dc + 8K²D²)` with `γ(k) ≤ c_γ S_N(k)`. -/
def cG (K : ℝ) : ℝ := Dc K ^ 6 * (5 * (Dc K * cc K) + 8 * (K ^ 2 * Dc K ^ 2))

/-- The class constant `C₀ = 2D² c_γ + 4D⁹ c`. -/
def C0 (K : ℝ) : ℝ := 2 * Dc K ^ 2 * cG K + 4 * Dc K ^ 9 * cc K

omit hTH in
lemma cG_pos : 0 < cG K := by
  have := Dc_pos hS.K1; have := cc_pos hS.K1; have : 0 < K := by linarith [hS.K1]
  unfold cG; positivity

omit hTH in
lemma C0_pos : 0 < C0 K := by
  have := Dc_pos hS.K1; have := cc_pos hS.K1; have := cG_pos hS
  unfold C0; positivity

/-- `γ(k) ≤ c_γ S_N(k)` for the stationary family. -/
lemma gam_le (k : ℕ) : (q.hTilt hS hTH).gam k ≤ cG K * Ssum Ξ N k := by
  have hD := Dc_pos hS.K1
  have hA := hS.tail.A_sub_one_le hS.K1 k
  have hS0 := hS.tail.S_nonneg k
  have e : (q.hTilt hS hTH).gam k =
      Dc K ^ 6 * (5 * (Aseq K Ξ N k - 1) + 8 * K ^ 2 * Dc K ^ 2 * Ssum Ξ N k) := by
    have hK : 0 < K := by linarith [hS.K1]
    simp only [Tilt.gam, Tilt.B, hTilt]
    field_simp
  rw [e]; unfold cG
  have : 5 * (Aseq K Ξ N k - 1) ≤ 5 * (Dc K * cc K * Ssum Ξ N k) := by linarith
  calc Dc K ^ 6 * (5 * (Aseq K Ξ N k - 1) + 8 * K ^ 2 * Dc K ^ 2 * Ssum Ξ N k)
      ≤ Dc K ^ 6 * (5 * (Dc K * cc K * Ssum Ξ N k) + 8 * K ^ 2 * Dc K ^ 2 * Ssum Ξ N k) := by
        gcongr
    _ = _ := by ring

/-- **The tilted observables after `⌊b/N⌋+1` steps lie in a common class.** -/
lemma tilt_class {b j0 : ℕ} (hb : b ≤ j0 * N) {X : 𝔄} (hX : X ∈ C.loc (I1 b))
    (hsa : IsSelfAdjoint X) (hn : ‖X‖ ≤ 1) :
    IsSelfAdjoint ((q.hTilt hS hTH).Pseg 0 j0 (q.tiltObs X)) ∧
    osc ((q.hTilt hS hTH).Pseg 0 j0 (q.tiltObs X)) ≤ 2 * Dc K ^ 2 ∧
    ∀ k, C.lnorm k ((q.hTilt hS hTH).Pseg 0 j0 (q.tiltObs X)) ≤ C0 K * Ssum Ξ N k := by
  set T := q.hTilt hS hTH
  have hD := Dc_pos hS.K1
  have hA := hS.tail.one_le_A hS.K1
  have hB : T.B = Dc K ^ 2 := q.hTilt_B hS hTH
  have hZ := q.tiltObs_sa hS hTH hsa
  have hW := (T.Pseg 0 j0).sa hZ
  have hnZ : ‖q.tiltObs X‖ ≤ Dc K ^ 2 :=
    le_trans (q.norm_tiltObs_le hS hTH X) (by nlinarith [norm_nonneg X])
  have hoZ : osc (q.tiltObs X) ≤ 2 * Dc K ^ 2 := le_trans (osc_le_two_norm hZ) (by linarith)
  refine ⟨hW, le_trans (T.osc_Pseg_le 0 j0 hZ) hoZ, fun k => ?_⟩
  have ht := T.tails hS 0 j0 k hZ
  have hl := q.lnorm_tiltObs hS hTH (k' := k + j0 * N) (by omega) hX
  have hSk : Ssum Ξ N (k + j0 * N) ≤ Ssum Ξ N k := hS.tail.S_anti (by omega)
  have hA1 := hS.tail.A_sub_one_le hS.K1 (k + j0 * N)
  have hg := q.gam_le hS hTH k
  have hg0 := T.gam_nonneg hS k
  have hc := cc_pos hS.K1
  have hS0 := hS.tail.S_nonneg k
  have hS0' := hS.tail.S_nonneg (k + j0 * N)
  have hAk1 := hA (k + j0 * N)
  have hl' : C.lnorm (k + j0 * N) (q.tiltObs X) ≤ 2 * Dc K ^ 4 * (Dc K * cc K * Ssum Ξ N k) := by
    calc C.lnorm (k + j0 * N) (q.tiltObs X)
        ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N (k + j0 * N) - 1) * ‖X‖ := hl
      _ ≤ 2 * Dc K ^ 4 * (Aseq K Ξ N (k + j0 * N) - 1) * 1 := by gcongr
      _ ≤ 2 * Dc K ^ 4 * (Dc K * cc K * Ssum Ξ N k) := by
          rw [mul_one]; apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans hA1 (mul_le_mul_of_nonneg_left hSk (by positivity))
  have hg' : T.gam k * osc (q.tiltObs X) ≤ (cG K * Ssum Ξ N k) * (2 * Dc K ^ 2) :=
    mul_le_mul hg hoZ (osc_nonneg _ hZ) (by have := cG_pos hS (K := K); positivity)
  calc C.lnorm k (T.Pseg 0 j0 (q.tiltObs X))
      ≤ T.gam k * osc (q.tiltObs X) + 2 * T.B ^ 2 * C.lnorm (k + j0 * N) (q.tiltObs X) := ht
    _ ≤ (cG K * Ssum Ξ N k) * (2 * Dc K ^ 2) +
        2 * (Dc K ^ 2) ^ 2 * (2 * Dc K ^ 4 * (Dc K * cc K * Ssum Ξ N k)) := by
        rw [hB]
        exact add_le_add hg' (mul_le_mul_of_nonneg_left hl' (by positivity))
    _ = C0 K * Ssum Ξ N k := by unfold C0; ring

/-- From spectral-diameter bounds on tilted observables to the forgetting coefficient. -/
lemma forget_le_of_osc {n : ℕ} {β : ℝ}
    (hβ : ∀ (b j0 : ℕ), b ≤ j0 * N → ∀ X : 𝔄, X ∈ C.loc (I1 b) → IsSelfAdjoint X → ‖X‖ ≤ 1 →
      ∀ j, j0 + n ≤ j → osc ((q.hTilt hS hTH).Pseg 0 j (q.tiltObs X)) ≤ β) :
    q.forget hS hTH n ≤ 2 * β := by
  apply csSup_le (q.forgetSet_nonempty hS hTH n)
  rintro e ⟨b, j0, j, X, hb, hj, hX, hnX, rfl⟩
  obtain ⟨a, c, ha, hc, hsa, hsc, hna, hnc, rfl⟩ := q.re_im_loc hS hTH hX
  have h1 := le_trans (q.forget_le_osc hS hTH hsa j) (hβ b j0 hb a ha hsa (le_trans hna hnX) j hj)
  have h2 := le_trans (q.forget_le_osc hS hTH hsc j) (hβ b j0 hb c hc hsc (le_trans hnc hnX) j hj)
  have hr : q.rhoH hS hTH (a + Complex.I • c) =
      q.rhoH hS hTH a + Complex.I * q.rhoH hS hTH c := by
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

/-- The contraction factor `q₀ = 1 − d + 2𝖤`. -/
def q0 : ℝ := 1 - (q.hTilt hS hTH).d + 2 * (q.hTilt hS hTH).Eerr

lemma q0_bounds : 15 / 16 ≤ q.q0 hS hTH ∧ q.q0 hS hTH < 1 := by
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  have hd : (q.hTilt hS hTH).d = 1 / (K ^ 4 * Dc K ^ 2) := q.gTilt_d hS
  have hE := (q.hTilt hS hTH).Eerr_nonneg hS
  have hTH' := q.hTilt_Thr hS hTH
  have hg := (q.hTilt hS hTH).gam_nonneg hS (N - ℓ - 1)
  have hd16 : 1 / (K ^ 4 * Dc K ^ 2) ≤ 1 / 16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hS.K1
    have hD4 : 4 ≤ Dc K := by unfold Dc; nlinarith
    nlinarith
  unfold q0; unfold Tilt.Thr at hTH'
  constructor <;> linarith


/-! ### Exponential regime -/

/-- The class constant `C = C₀/(2D²) + 2c_γ/q₀` of the exponential argument. -/
def Cexp : ℝ := C0 K / (2 * Dc K ^ 2) + 2 * cG K / q.q0 hS hTH

/-- The contraction rate `q = q₀ + 2C S_N(m)` on the class `𝒳_C`. -/
def qexp : ℝ := q.q0 hS hTH + 2 * q.Cexp hS hTH * Ssum Ξ N (N - ℓ - 1)

lemma Cexp_pos : 0 < q.Cexp hS hTH := by
  have := (q.q0_bounds hS hTH).1
  have := C0_pos hS (K := K); have := cG_pos hS (K := K); have := Dc_pos hS.K1
  unfold Cexp; positivity

/-- One step of `P` maps `𝒳_C(r)` into `𝒳_C(q r)`. -/
lemma exp_step {ρ : ℝ} (hρ : ∀ k, Ssum Ξ N (k + N) ≤ ρ * Ssum Ξ N k)
    (hρs : 2 * (Dc K ^ 2) ^ 2 * ρ ≤ q.q0 hS hTH / 2) {Q : 𝔄} (hQ : IsSelfAdjoint Q) {r : ℝ}
    (hr : 0 ≤ r) (hosc : osc Q ≤ r) (hl : ∀ k, C.lnorm k Q ≤ q.Cexp hS hTH * r * Ssum Ξ N k) :
    osc ((q.hTilt hS hTH).P 0 Q) ≤ q.qexp hS hTH * r ∧
    ∀ k, C.lnorm k ((q.hTilt hS hTH).P 0 Q) ≤ q.Cexp hS hTH * (q.qexp hS hTH * r) * Ssum Ξ N k := by
  set T := q.hTilt hS hTH
  have hB : T.B = Dc K ^ 2 := q.hTilt_B hS hTH
  obtain ⟨hq15, -⟩ := q.q0_bounds hS hTH
  have hC := q.Cexp_pos hS hTH
  have hcG := cG_pos hS (K := K)
  have hSm := hS.tail.S_nonneg (N - ℓ - 1)
  have hq0e : q.q0 hS hTH ≤ q.qexp hS hTH := by
    unfold qexp; have : 0 ≤ 2 * q.Cexp hS hTH * Ssum Ξ N (N - ℓ - 1) := by positivity
    linarith
  constructor
  · have h := T.contraction hS 0 hQ
    calc osc (T.P 0 Q) ≤ (1 - T.d + 2 * T.Eerr) * osc Q + 2 * C.lnorm (N - ℓ - 1) Q := h
      _ ≤ q.q0 hS hTH * r + 2 * (q.Cexp hS hTH * r * Ssum Ξ N (N - ℓ - 1)) := by
          unfold q0
          have : 0 ≤ 1 - T.d + 2 * T.Eerr := by
            have := (q.q0_bounds hS hTH).1; unfold q0 at this; linarith
          gcongr
          exact hl _
      _ = q.qexp hS hTH * r := by unfold qexp; ring
  · intro k
    have ht := T.tails hS 0 1 k hQ
    have e : T.Pseg 0 1 Q = T.P 0 Q := rfl
    rw [e, one_mul, hB] at ht
    have hg := q.gam_le hS hTH k
    have hSk := hS.tail.S_nonneg k
    have h1 : C.lnorm (k + N) Q ≤ q.Cexp hS hTH * r * (ρ * Ssum Ξ N k) :=
      le_trans (hl (k + N)) (mul_le_mul_of_nonneg_left (hρ k) (by positivity))
    have hcGq : cG K ≤ q.Cexp hS hTH * q.q0 hS hTH / 2 := by
      have hq0 : 0 < q.q0 hS hTH := by linarith
      have : 2 * cG K / q.q0 hS hTH ≤ q.Cexp hS hTH := by
        unfold Cexp; have := C0_pos hS (K := K); have := Dc_pos hS.K1
        have : 0 ≤ C0 K / (2 * Dc K ^ 2) := by positivity
        linarith
      rw [div_le_iff₀ hq0] at this; linarith
    have hg0 := T.gam_nonneg hS k
    have hoQ := osc_nonneg Q hQ
    have t1 : T.gam k * osc Q ≤ cG K * Ssum Ξ N k * r :=
      mul_le_mul hg hosc hoQ (by positivity)
    have t2 : 2 * (Dc K ^ 2) ^ 2 * C.lnorm (k + N) Q ≤
        q.Cexp hS hTH * r * Ssum Ξ N k * (2 * (Dc K ^ 2) ^ 2 * ρ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * (Dc K ^ 2) ^ 2)
      linarith [show 2 * (Dc K ^ 2) ^ 2 * (q.Cexp hS hTH * r * (ρ * Ssum Ξ N k)) =
        q.Cexp hS hTH * r * Ssum Ξ N k * (2 * (Dc K ^ 2) ^ 2 * ρ) by ring]
    have t3 : q.Cexp hS hTH * r * Ssum Ξ N k * (2 * (Dc K ^ 2) ^ 2 * ρ) ≤
        q.Cexp hS hTH * r * Ssum Ξ N k * (q.q0 hS hTH / 2) :=
      mul_le_mul_of_nonneg_left hρs (by positivity)
    have t4 : cG K * Ssum Ξ N k * r ≤ q.Cexp hS hTH * q.q0 hS hTH / 2 * Ssum Ξ N k * r := by
      gcongr
    have t5 : q.Cexp hS hTH * q.q0 hS hTH * r * Ssum Ξ N k ≤
        q.Cexp hS hTH * (q.qexp hS hTH * r) * Ssum Ξ N k := by
      have : q.Cexp hS hTH * q.q0 hS hTH * r ≤ q.Cexp hS hTH * (q.qexp hS hTH * r) := by
        rw [← mul_assoc]; gcongr
      gcongr
    calc C.lnorm k (T.P 0 Q) ≤ T.gam k * osc Q + 2 * (Dc K ^ 2) ^ 2 * C.lnorm (k + N) Q := ht
      _ ≤ q.Cexp hS hTH * q.q0 hS hTH * r * Ssum Ξ N k := by nlinarith
      _ ≤ _ := t5

/-- Iteration: `P^n 𝒳_C(r) ⊆ 𝒳_C(qⁿ r)`. -/
lemma exp_iter {ρ : ℝ} (hρ : ∀ k, Ssum Ξ N (k + N) ≤ ρ * Ssum Ξ N k)
    (hρs : 2 * (Dc K ^ 2) ^ 2 * ρ ≤ q.q0 hS hTH / 2) (n : ℕ) :
    ∀ (Q : 𝔄) (r : ℝ), IsSelfAdjoint Q → 0 ≤ r → osc Q ≤ r →
      (∀ k, C.lnorm k Q ≤ q.Cexp hS hTH * r * Ssum Ξ N k) →
      osc ((q.hTilt hS hTH).Pseg 0 n Q) ≤ q.qexp hS hTH ^ n * r := by
  have hq0 : 0 ≤ q.qexp hS hTH := by
    have := (q.q0_bounds hS hTH).1
    have := q.Cexp_pos hS hTH; have := hS.tail.S_nonneg (N - ℓ - 1)
    unfold qexp; positivity
  induction n with
  | zero => intro Q r _ _ h _; rw [pow_zero, one_mul]; exact h
  | succ n ih =>
    intro Q r hQ hr hosc hl
    obtain ⟨h1, h2⟩ := q.exp_step hS hTH hρ hρs hQ hr hosc hl
    rw [Tilt.Pseg_succ, q.hTilt_Pseg hS hTH n 1, pow_succ, mul_assoc]
    have h := ih _ _ (((q.hTilt hS hTH).P 0).sa hQ) (mul_nonneg hq0 hr) h1 h2
    calc _ ≤ q.qexp hS hTH ^ n * (q.qexp hS hTH * r) := h
      _ = _ := by ring

/-- **Exponential forgetting.** If `S_N(k+N) ≤ ρ S_N(k)` for all `k`, with `2D⁴ρ ≤ q₀/2`, and
`q = q₀ + 2C S_N(m) < 1`, then `η_N(n) ≤ 4D² qⁿ`. -/
theorem forget_exp {ρ : ℝ} (hρ : ∀ k, Ssum Ξ N (k + N) ≤ ρ * Ssum Ξ N k)
    (hρs : 2 * (Dc K ^ 2) ^ 2 * ρ ≤ q.q0 hS hTH / 2) (hq1 : q.qexp hS hTH < 1) (n : ℕ) :
    q.forget hS hTH n ≤ 4 * Dc K ^ 2 * q.qexp hS hTH ^ n := by
  have hD := Dc_pos hS.K1
  have hq0 : 0 ≤ q.qexp hS hTH := by
    have := (q.q0_bounds hS hTH).1
    have := q.Cexp_pos hS hTH; have := hS.tail.S_nonneg (N - ℓ - 1)
    unfold qexp; positivity
  have h := q.forget_le_of_osc hS hTH (n := n) (β := 2 * Dc K ^ 2 * q.qexp hS hTH ^ n)
    (fun b j0 hb X hX hsa hn j hj => by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hj
      obtain ⟨hW, hoW, hlW⟩ := q.tilt_class hS hTH hb hX hsa hn
      rw [show j0 + n + m' = j0 + (n + m') by ring, Tilt.Pseg_add, zero_add,
        q.hTilt_Pseg hS hTH (n + m') j0]
      have hcl : ∀ k, C.lnorm k ((q.hTilt hS hTH).Pseg 0 j0 (q.tiltObs X)) ≤
          q.Cexp hS hTH * (2 * Dc K ^ 2) * Ssum Ξ N k := by
        intro k
        refine le_trans (hlW k) (mul_le_mul_of_nonneg_right ?_ (hS.tail.S_nonneg k))
        have : C0 K / (2 * Dc K ^ 2) ≤ q.Cexp hS hTH := by
          unfold Cexp; have := cG_pos hS (K := K); have := (q.q0_bounds hS hTH).1
          have : 0 ≤ 2 * cG K / q.q0 hS hTH := by positivity
          linarith
        rw [div_le_iff₀ (by positivity)] at this; linarith
      have := q.exp_iter hS hTH hρ hρs (n + m') _ _ hW (by positivity) hoW hcl
      refine le_trans this ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (by omega)) (by positivity))
  linarith

/-! ### Algebraic regime -/

/-- **Algebraic forgetting.** Let `g > 0` be doubling, with `θ g(n) ≤ g(n+1)` for
`n ≥ n₁`, where `q₀ + 2γ(m) D₂ < θ`, and suppose `S_N(⌈n/2⌉N) ≤ c_S g(n)`. Then
`η_N(n) ≤ C g(n)` with an explicit `C`. -/
theorem forget_alg (g : ℕ → ℝ) {D₂ θ cS : ℝ} (n₁ : ℕ) (hg : ∀ n, 0 < g n)
    (hdbl : ∀ n, g (n / 2) ≤ D₂ * g n) (hratio : ∀ n, n₁ ≤ n → θ * g n ≤ g (n + 1))
    (hθ : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * D₂ < θ) (hcS : 0 ≤ cS)
    (hdom : ∀ n, Ssum Ξ N ((n - n / 2) * N) ≤ cS * g n) :
    ∃ Calg : ℝ, 0 ≤ Calg ∧ ∀ n, q.forget hS hTH n ≤ 2 * Calg * g n := by
  set T := q.hTilt hS hTH
  have hD := Dc_pos hS.K1
  have hB : T.B = Dc K ^ 2 := q.hTilt_B hS hTH
  obtain ⟨hq15, -⟩ := q.q0_bounds hS hTH
  have hcG := cG_pos hS (K := K)
  have hC0 := C0_pos hS (K := K)
  set m := N - ℓ - 1
  set E := 4 * (Dc K ^ 2) ^ 2 * (2 * Dc K ^ 2 * cG K + 2 * (Dc K ^ 2) ^ 2 * C0 K) * cS
  have hE : 0 ≤ E := by positivity
  have hgm := T.gam_nonneg hS m
  set Calg := 2 * Dc K ^ 2 * ∑ i ∈ range (n₁ + 1), (g i)⁻¹ +
    E / (θ - q.q0 hS hTH - 2 * T.gam m * D₂)
  -- the rate for every class element
  have hrate : ∀ (b j0 : ℕ), b ≤ j0 * N → ∀ X : 𝔄, X ∈ C.loc (I1 b) → IsSelfAdjoint X →
      ‖X‖ ≤ 1 → ∀ n, osc (T.Pseg 0 n (T.Pseg 0 j0 (q.tiltObs X))) ≤ Calg * g n := by
    intro b j0 hb X hX hsa hn
    obtain ⟨hW, hoW, hlW⟩ := q.tilt_class hS hTH hb hX hsa hn
    set Q := T.Pseg 0 j0 (q.tiltObs X)
    apply rate_recursion (fun n => osc (T.Pseg 0 n Q)) g n₁ hg hdbl hratio (by linarith)
      (by positivity) hθ hE (by positivity)
    · intro n; exact le_trans (T.osc_Pseg_le 0 n hW) hoW
    · intro n
      have h := T.osc_step hS n hW
      have hS1 : Ssum Ξ N (m + (n - n / 2) * N) ≤ Ssum Ξ N ((n - n / 2) * N) :=
        hS.tail.S_anti (by omega)
      have hS2 : Ssum Ξ N (m + n * N) ≤ Ssum Ξ N ((n - n / 2) * N) :=
        hS.tail.S_anti (by
          have : (n - n / 2) * N ≤ n * N := Nat.mul_le_mul_right _ (by omega)
          omega)
      have hga := q.gam_le hS hTH (m + (n - n / 2) * N)
      have hl := hlW (m + n * N)
      have hd := hdom n
      have hgn := hg n
      have hoQ := osc_nonneg Q hW
      have hS0 := hS.tail.S_nonneg (m + (n - n / 2) * N)
      have hS0' := hS.tail.S_nonneg (m + n * N)
      have hgam0 := T.gam_nonneg hS (m + (n - n / 2) * N)
      have e1 : T.gam (m + (n - n / 2) * N) * osc Q ≤ (cG K * (cS * g n)) * (2 * Dc K ^ 2) :=
        mul_le_mul (le_trans hga (mul_le_mul_of_nonneg_left (le_trans hS1 hd) hcG.le)) hoW hoQ
          (by positivity)
      have e2 : C.lnorm (m + n * N) Q ≤ C0 K * (cS * g n) :=
        le_trans hl (mul_le_mul_of_nonneg_left (le_trans hS2 hd) hC0.le)
      have hB2 : T.B ^ 2 = (Dc K ^ 2) ^ 2 := by rw [hB]
      calc osc (T.Pseg 0 (n + 1) Q)
          ≤ (1 - T.d + 2 * T.Eerr) * osc (T.Pseg 0 n Q) + 2 * T.gam m * osc (T.Pseg 0 (n / 2) Q) +
            4 * T.B ^ 2 * (T.gam (m + (n - n / 2) * N) * osc Q +
              2 * T.B ^ 2 * C.lnorm (m + n * N) Q) := h
        _ ≤ q.q0 hS hTH * osc (T.Pseg 0 n Q) + 2 * T.gam m * osc (T.Pseg 0 (n / 2) Q) +
            E * g n := by
            unfold q0
            rw [hB2]
            have : 4 * (Dc K ^ 2) ^ 2 * (T.gam (m + (n - n / 2) * N) * osc Q +
                2 * (Dc K ^ 2) ^ 2 * C.lnorm (m + n * N) Q) ≤
                4 * (Dc K ^ 2) ^ 2 * ((cG K * (cS * g n)) * (2 * Dc K ^ 2) +
                2 * (Dc K ^ 2) ^ 2 * (C0 K * (cS * g n))) := by gcongr
            have e : 4 * (Dc K ^ 2) ^ 2 * ((cG K * (cS * g n)) * (2 * Dc K ^ 2) +
                2 * (Dc K ^ 2) ^ 2 * (C0 K * (cS * g n))) = E * g n := by simp only [E]; ring
            linarith
  have hgap : 0 < θ - q.q0 hS hTH - 2 * T.gam m * D₂ := by linarith
  have hsum0 : 0 ≤ ∑ i ∈ range (n₁ + 1), (g i)⁻¹ := sum_nonneg fun i _ => (inv_pos.mpr (hg i)).le
  have hCalg : 0 ≤ Calg := by positivity
  refine ⟨Calg, hCalg, fun n => ?_⟩
  rw [mul_assoc]
  apply q.forget_le_of_osc hS hTH
  intro b j0 hb X hX hsa hn j hj
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j0 + n + m' = j0 + (n + m') by ring, Tilt.Pseg_add, zero_add,
    q.hTilt_Pseg hS hTH (n + m') j0]
  obtain ⟨hW, -, -⟩ := q.tilt_class hS hTH hb hX hsa hn
  rw [Tilt.Pseg_add, zero_add, q.hTilt_Pseg hS hTH m' n]
  exact le_trans ((q.hTilt hS hTH).osc_Pseg_le 0 m' (((q.hTilt hS hTH).Pseg 0 n).sa hW))
    (hrate b j0 hb X hX hsa hn n)

end QBPType

end QTO
