/-
# Theorem `thm:analyticity`: assembly

The section's argument, as certified here, runs as follows.

1. **Block decomposition** (Lemma partFDecomp):
   `Z_n(z, λ) = P(z,λ)ⁿ · Q(z,λ) · Ξ_n(z, λ)`.  `P = 𝒵_A 𝒵_B q` and `Q = 𝒵_B` are
   finite-block quantities, and `Ξ_n` is a hard-core polymer gas.  Its combinatorial core is
   certified in `StarComp` (Lemma starComp and Eq. (320)).  The tensor-product bookkeeping
   that identifies the weights, Eq. (weightCl), is taken as the input
   `BlockRepresentation.factor`.
2. **Lemma KP** (`Polymer.KP_criterion`).  Assume the activity bound (374) and the per-block
   smallness of Eq. (381).  The latter is obtained from Lemma oneSpacer
   (`OneSpacer.oneSpacer_limit`) by the parameter choice `Params.choose`.  Then `Ξ_n` is
   zero-free and has a holomorphic logarithm with `|log Ξ_n| ≤ (3/2) C · #blocks`
   (`Polymer.log_bound`, via the Kotecký–Preiss theorem `KP.exists_log`).
3. **Real limit** (`Fekete.free_energy_real`).
4. **Vitali–Porter.**  This replaces the notes' "Montel + identity theorem".  It is the only
   external analytic input, because Mathlib has no Montel theorem for holomorphic functions.
   It is stated as the hypothesis `VitaliPorter U Uᵣ`.

`analyticity` (below) assembles 1–4.  The holomorphic logarithms `ℓ_n` of `Z_n` are
normalised to be real on the real slice `Uᵣ`.  This is the meaningful reading of "principal
branch": the principal `Log Z_n` need not be holomorphic on a fixed disc for large `n`.  Then
`ℓ_n / n → f` locally uniformly on `U`, `f` is holomorphic, and `f = φ` on `Uᵣ`.  The free
energy of the notes is `F_z = f(z,λ) / (-z (L+M))`.
-/
import Analytic.Polymer
import Analytic.Fekete
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Filter Topology Complex Finset

namespace Analytic.Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Vitali–Porter theorem** on `U` with uniqueness set `Uᵣ` (classical; not in Mathlib).
A uniformly bounded sequence of holomorphic functions that converges on `Uᵣ` converges
locally uniformly on `U` to a holomorphic function.  For an open polydisc `U` around a real
point and its real slice `Uᵣ`, this is the theorem the notes invoke as "Montel + identity
theorem". -/
def VitaliPorter (U Uᵣ : Set E) : Prop :=
  ∀ (G : ℕ → E → ℂ) (B : ℝ), (∀ n, DifferentiableOn ℂ (G n) U) → (∀ n, ∀ z ∈ U, ‖G n z‖ ≤ B) →
    (∀ x ∈ Uᵣ, ∃ c, Tendsto (fun n => G n x) atTop (𝓝 c)) →
    ∃ g, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn G g atTop U

/-- The output of Lemma partFDecomp, together with the hypotheses of Lemma KP, on the
parameter set `U` (a polydisc `|z-β₀| < r_β`, `|λᵢ| < r_λ`). -/
structure BlockRepresentation (U : Set E) {V Ed : Type*} [DecidableEq V] [DecidableEq Ed]
    (sp : Ed → Finset V) where
  /-- partition functions `Z_n(z, λ)` of the chains with `n` A-blocks -/
  Z : ℕ → E → ℂ
  /-- `P = 𝒵_A 𝒵_B q` and `Q = 𝒵_B` -/
  P : E → ℂ
  Q : E → ℂ
  hP : DifferentiableOn ℂ P U
  hQ : DifferentiableOn ℂ Q U
  /-- `r_β` small enough that `P, Q` stay away from the negative axis (continuity at `β₀`) -/
  P_slit : ∀ z ∈ U, P z ∈ slitPlane
  Q_slit : ∀ z ∈ U, Q z ∈ slitPlane
  KPQ : ℝ
  logP_le : ∀ z ∈ U, ‖log (P z)‖ ≤ KPQ
  logQ_le : ∀ z ∈ U, ‖log (Q z)‖ ≤ KPQ
  /-- hyperedges of the `n`-th chain and its polymer set -/
  𝓔 : ℕ → Finset Ed
  S : ℕ → Finset (Finset Ed)
  hS : ∀ n, S n ⊆ Polymer.Pol sp (𝓔 n)
  hsp : ∀ g, (sp g).Nonempty
  /-- the number of blocks grows linearly -/
  cb : ℝ
  blocks_le : ∀ n, ((Tree.supp sp (𝓔 n)).card : ℝ) ≤ cb * (n + 1)
  /-- polymer activities, holomorphic on `U` -/
  w : ℕ → Finset Ed → E → ℂ
  hw : ∀ n Γ, DifferentiableOn ℂ (w n Γ) U
  /-- Lemma partFDecomp -/
  factor : ∀ n, ∀ z ∈ U, Z n z = P z ^ n * Q z * KP.Xi (Polymer.Inc sp) (fun Γ => w n Γ z) (S n)
  /-- the activity bound Eq. (374) -/
  ζ : ℕ → E → Ed → ℝ
  hζ : ∀ n z g, 0 ≤ ζ n z g
  activity : ∀ n, ∀ z ∈ U, ∀ Γ ∈ Polymer.Pol sp (𝓔 n), ‖w n Γ z‖ ≤ ∏ g ∈ Γ, ζ n z g
  /-- the per-block smallness, Eq. (381) (from the parameter choice of Lemma KP) -/
  C : ℝ
  hC : 0 ≤ C
  small : ∀ n, ∀ z ∈ U, ∀ b, ∑ g ∈ (𝓔 n).filter (fun g => b ∈ sp g),
    ζ n z g * Real.exp (2 * C * (sp g).card) ≤ C

/-- A continuous function with values in `2πℤ` on a preconnected set is constant. -/
lemma const_of_int_valued {s : Set E} (hs : IsPreconnected s) {f : E → ℝ}
    (hf : ContinuousOn f s) (hint : ∀ x ∈ s, ∃ k : ℤ, f x = k) {x y : E} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  have himg : IsPreconnected (f '' s) := hs.image f hf
  -- a half-integer strictly between two attained integers would be attained
  have key : ∀ a ∈ s, ∀ b ∈ s, ∀ k m : ℤ, f a = k → f b = m → ¬ k < m := by
    intro a ha b hb k m hk hm hlt
    obtain ⟨t, ht, hft⟩ := himg.Icc_subset ⟨a, ha, hk⟩ ⟨b, hb, hm⟩
      (show ((k : ℝ) + 1 / 2) ∈ Set.Icc (k : ℝ) m from ⟨by linarith, by
        have : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
        linarith⟩)
    obtain ⟨i, hi⟩ := hint t ht
    rw [hi] at hft
    have h2 : (2 * i : ℝ) = 2 * k + 1 := by linarith
    have h2' : 2 * i = 2 * k + 1 := by exact_mod_cast h2
    omega
  obtain ⟨k, hk⟩ := hint x hx
  obtain ⟨m, hm⟩ := hint y hy
  have h1 := key x hx y hy k m hk hm
  have h2 := key y hy x hx m k hm hk
  have : k = m := by omega
  rw [hk, hm, this]

/-- **Theorem analyticity** (assembly). -/
theorem analyticity {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] {sp : Ed → Finset V}
    {U Uᵣ : Set E} (hUr : Uᵣ ⊆ U) (hUrc : IsPreconnected Uᵣ) (x₀ : E) (hx₀ : x₀ ∈ Uᵣ)
    (D : BlockRepresentation U sp)
    -- on the real slice the partition functions are positive (traces of positive operators)
    (hreal : ∀ n, ∀ x ∈ Uᵣ, 0 < (D.Z n x).re ∧ (D.Z n x).im = 0)
    -- the real free energy (Fekete), along the block volumes
    (φ : E → ℝ) (hφ : ∀ x ∈ Uᵣ, Tendsto (fun n : ℕ => Real.log (D.Z n x).re / n) atTop (𝓝 (φ x)))
    (hV : VitaliPorter U Uᵣ) :
    ∃ (ℓ : ℕ → E → ℂ) (f : E → ℂ),
      (∀ n, DifferentiableOn ℂ (ℓ n) U ∧ ∀ z ∈ U, exp (ℓ n z) = D.Z n z) ∧
      (∀ n, ∀ x ∈ Uᵣ, ℓ n x = Real.log (D.Z n x).re) ∧
      DifferentiableOn ℂ f U ∧ TendstoLocallyUniformlyOn (fun n z => ℓ n z / n) f atTop U ∧
      ∀ x ∈ Uᵣ, f x = φ x := by
  -- (a) holomorphic logarithms of the polymer gases
  have hL : ∀ n, ∃ L : E → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U,
      exp (L z) = KP.Xi (Polymer.Inc sp) (fun Γ => D.w n Γ z) (D.S n) ∧
        ‖L z‖ ≤ 3 / 2 * (D.C * (Tree.supp sp (D.𝓔 n)).card) := fun n =>
    Polymer.log_bound D.hsp (D.hζ n) D.hC (D.hw n) (D.activity n) (D.small n) (D.hS n)
  choose L hLd hL using hL
  -- (b) logarithm of `Z_n`
  set ℓ₀ : ℕ → E → ℂ := fun n z => n * log (D.P z) + log (D.Q z) + L n z
  have hℓ₀d : ∀ n, DifferentiableOn ℂ (ℓ₀ n) U := fun n =>
    (((differentiableOn_const _).mul (D.hP.clog D.P_slit)).add (D.hQ.clog D.Q_slit)).add (hLd n)
  have hℓ₀exp : ∀ n, ∀ z ∈ U, exp (ℓ₀ n z) = D.Z n z := by
    intro n z hz
    simp only [ℓ₀, exp_add, exp_nat_mul, exp_log (slitPlane_ne_zero (D.P_slit z hz)),
      exp_log (slitPlane_ne_zero (D.Q_slit z hz)), (hL n z hz).1, D.factor n z hz]
  have hℓ₀bd : ∀ n, ∀ z ∈ U, ‖ℓ₀ n z‖ ≤ n * D.KPQ + D.KPQ + 3 / 2 * (D.C * (D.cb * (n + 1))) := by
    intro n z hz
    have h1 : ‖(n : ℂ) * log (D.P z)‖ ≤ n * D.KPQ := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (D.logP_le z hz) (Nat.cast_nonneg _)
    have h3 : ‖L n z‖ ≤ 3 / 2 * (D.C * (D.cb * (n + 1))) :=
      (hL n z hz).2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (D.blocks_le n) D.hC) (by norm_num))
    calc ‖ℓ₀ n z‖ ≤ ‖(n : ℂ) * log (D.P z)‖ + ‖log (D.Q z)‖ + ‖L n z‖ := norm_add₃_le
      _ ≤ _ := add_le_add (add_le_add h1 (D.logQ_le z hz)) h3
  -- (c) on the real slice, `Im ℓ₀ ∈ 2πℤ` and `Re ℓ₀ = log Z`
  have hreal_log : ∀ n, ∀ x ∈ Uᵣ, (ℓ₀ n x).re = Real.log (D.Z n x).re ∧
      ∃ k : ℤ, (ℓ₀ n x).im / (2 * Real.pi) = k := by
    intro n x hx
    obtain ⟨hpos, him⟩ := hreal n x hx
    have hZ : D.Z n x = ((D.Z n x).re : ℂ) := Complex.ext (by simp) (by simp [him])
    have he : exp (ℓ₀ n x) = exp ((Real.log (D.Z n x).re : ℝ) : ℂ) := by
      rw [hℓ₀exp n x (hUr hx), ← ofReal_exp, Real.exp_log hpos, ← hZ]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    refine ⟨by rw [hk]; simp, k, ?_⟩
    rw [hk]
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    simp [hπ]
  -- (d) the integer is constant on the real slice; normalise
  set m : ℕ → ℝ := fun n => (ℓ₀ n x₀).im
  set ℓ : ℕ → E → ℂ := fun n z => ℓ₀ n z - (m n : ℂ) * I
  have hconst : ∀ n, ∀ x ∈ Uᵣ, (ℓ₀ n x).im = m n := by
    intro n x hx
    have hc := const_of_int_valued hUrc (f := fun y => (ℓ₀ n y).im / (2 * Real.pi))
      (((continuous_im.comp_continuousOn ((hℓ₀d n).continuousOn.mono hUr))).div_const _)
      (fun y hy => (hreal_log n y hy).2) hx hx₀
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at hc
    simpa [m] using hc
  have hℓd : ∀ n, DifferentiableOn ℂ (ℓ n) U := fun n => (hℓ₀d n).sub (differentiableOn_const _)
  have hℓexp : ∀ n, ∀ z ∈ U, exp (ℓ n z) = D.Z n z := by
    intro n z hz
    have hk : ∃ k : ℤ, m n = 2 * Real.pi * k := by
      obtain ⟨k, hk⟩ := (hreal_log n x₀ hx₀).2
      refine ⟨k, ?_⟩
      have hπ : (2 * Real.pi) ≠ 0 := by positivity
      simp only [m]; field_simp at hk; linarith
    obtain ⟨k, hk⟩ := hk
    simp only [ℓ, exp_sub, hℓ₀exp n z hz, hk]
    have : exp ((((2 * Real.pi * k : ℝ)) : ℂ) * I) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
    rw [this, div_one]
  have hℓreal : ∀ n, ∀ x ∈ Uᵣ, ℓ n x = Real.log (D.Z n x).re := by
    intro n x hx
    apply Complex.ext
    · simp [ℓ, (hreal_log n x hx).1]
    · simp [ℓ, hconst n x hx]
  -- (e) uniform bound on `ℓ_n / n`
  set B := 2 * (D.KPQ + D.KPQ + 3 / 2 * (D.C * (D.cb * 2)))
  have hKPQ : 0 ≤ D.KPQ := by
    obtain ⟨z, hz⟩ : U.Nonempty := ⟨x₀, hUr hx₀⟩
    exact (norm_nonneg _).trans (D.logQ_le z hz)
  have hcb : 0 ≤ D.C * D.cb := by
    have h0 : (0 : ℝ) ≤ D.cb := by
      have := D.blocks_le 0
      have h1 : (0 : ℝ) ≤ ((Tree.supp sp (D.𝓔 0)).card : ℝ) := Nat.cast_nonneg _
      push_cast at this
      linarith
    exact mul_nonneg D.hC h0
  have hbd : ∀ n, ∀ z ∈ U, ‖ℓ n z / n‖ ≤ B := by
    intro n z hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [B]; nlinarith
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : |m n| ≤ ‖ℓ₀ n x₀‖ := abs_im_le_norm _
    have h1 : ‖ℓ n z‖ ≤ 2 * (n * D.KPQ + D.KPQ + 3 / 2 * (D.C * (D.cb * (n + 1)))) := by
      calc ‖ℓ n z‖ ≤ ‖ℓ₀ n z‖ + ‖(m n : ℂ) * I‖ := norm_sub_le _ _
        _ = ‖ℓ₀ n z‖ + |m n| := by simp
        _ ≤ _ := by linarith [hℓ₀bd n z hz, hℓ₀bd n x₀ (hUr hx₀)]
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    simp only [B]
    nlinarith
  -- (f) convergence on the real slice
  have hconv : ∀ x ∈ Uᵣ, Tendsto (fun n => ℓ n x / n) atTop (𝓝 (φ x : ℂ)) := by
    intro x hx
    have := (continuous_ofReal.tendsto _).comp (hφ x hx)
    refine this.congr fun n => ?_
    simp [hℓreal n x hx]
  obtain ⟨f, hfd, hfconv⟩ := hV (fun n z => ℓ n z / n) B
    (fun n => ((hℓd n).mul (differentiableOn_const ((n : ℂ)⁻¹))).congr
      fun z _ => by simp [div_eq_mul_inv]) hbd fun x hx => ⟨_, hconv x hx⟩
  refine ⟨ℓ, f, fun n => ⟨hℓd n, hℓexp n⟩, hℓreal, hfd, hfconv, fun x hx => ?_⟩
  exact tendsto_nhds_unique (hfconv.tendsto_at (hUr hx)) (hconv x hx)

end Analytic.Main
