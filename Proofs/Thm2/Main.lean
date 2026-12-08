import Thm2.QuasiExp

/-!
# Theorem `nonAnalyticityT` (quasi-exponential decay), main statements

Same operator setting as `Thm1` (`QuasiLocal A`, `ham Λ F h`, `tau`), now with
`F(r) = e^{-ξ r^ε}`, `ξ > 0`, `0 < ε < 1`.  With `x = 2M|z|` and `C = C_{ξ,ε} = Γ(1/ε)/(ε ξ^{1/ε})`,
`y = 2Cx = 4MC|z|`.  The first part states everything for an abstract bound `Z ≥ ∑_{r≥1} F(r)`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm2

open Thm1

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-! ### Generating-function bounds (abstract `Z`, `ε`) -/

omit [CompleteSpace A] in
lemma real_of_enorm {a : A} {c : ℝ≥0} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖a‖ₑ ≤ (c : ℝ≥0∞) * ENNReal.ofReal r) : ‖a‖ ≤ c * r := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

lemma inv_fact_mul_T_le (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (Z x : ℝ≥0)
    (hZ : ∑' r, F (r + 1) ≤ Z) (S : Finset ℤ) (hS : S.Nonempty) (n : ℕ) :
    ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ F n S ≤
      (((n + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) * ((2 * Z * x : ℝ≥0) : ℝ≥0∞) ^ n := by
  have hs : 1 ≤ S.card := Finset.card_pos.2 hS
  refine (mul_le_mul_right (T_le_count Λ F Z hZ n S hS) _).trans (le_of_eq ?_)
  have hc : (n + S.card - 1).choose n = (n + (S.card - 1)).choose (S.card - 1) := by
    rw [show n + S.card - 1 = n + (S.card - 1) by omega, Nat.choose_symm_add]
  have hf : ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos n).ne') (ENNReal.natCast_ne_top _)
  rw [hc]
  calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
        ((2 * (Z : ℝ≥0∞)) ^ n * (n ! : ℝ≥0∞) * (((n + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞))
      = (((n ! : ℕ) : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞)) *
          ((((n + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) * (2 * (Z : ℝ≥0∞) * x) ^ n) := by
        ring
    _ = _ := by rw [hf, one_mul]; push_cast; rfl

/-- `∑ x^n T_n(S)/n! ≤ (1-2Zx)^{-|S|}`. -/
lemma T_egf_le (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (Z x : ℝ≥0) (hZ : ∑' r, F (r + 1) ≤ Z)
    (hy : 2 * Z * x < 1) (S : Finset ℤ) (hS : S.Nonempty) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ F n S ≤
      ENNReal.ofReal (1 / (1 - ((2 * Z * x : ℝ≥0) : ℝ)) ^ S.card) := by
  have hs : 1 ≤ S.card := Finset.card_pos.2 hS
  refine (ENNReal.tsum_le_tsum fun n => inv_fact_mul_T_le Λ F Z x hZ S hS n).trans (le_of_eq ?_)
  rw [tsum_choose_geom (S.card - 1) _ hy, show S.card - 1 + 1 = S.card by omega]

/-! ### Item 1: the bound on the disk -/

/-- **Theorem 6, item 1 (eq. (62), corrected).**  If `y = 4 M Z |z| < 1`, where
`Z ≥ ∑_{r≥1} F(r)`, then `‖τ_z(Q)‖ ≤ ‖Q‖ (1-y)^{-|S|}`, uniformly in the volume. -/
theorem thm6_bound_abstract (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (Z : ℝ≥0)
    (hZ : ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ Z) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ)
    (hy : 2 * Z * (2 * M * ‖z‖₊) < 1) :
    ‖tau (ham Λ F h) z Q‖ ≤ ‖Q‖ * (1 / (1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ)) ^ S.card) := by
  have key : (‖tau (ham Λ F h) z Q‖ₑ) ≤
      (‖Q‖₊ : ℝ≥0∞) * ENNReal.ofReal (1 / (1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ)) ^ S.card) := by
    have hs := tau_hasSum (ham Λ F h) z Q
    rw [← hs.tsum_eq]
    refine (enorm_tsum_le_tsum_enorm (f := fun n =>
      ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q))).trans ?_
    refine (ENNReal.tsum_le_tsum fun n => term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z n).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (T_egf_le Λ _ Z _ hZ hy S hS) _
  have hpos : (0 : ℝ) ≤ 1 / (1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ)) ^ S.card := by
    have : ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hy
    have : 0 < 1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ) := by linarith
    positivity
  simpa using real_of_enorm hpos key

/-- Uniform bound for the tail of the commutator series. -/
lemma series_tail_le (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (Z : ℝ≥0)
    (hZ : ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ Z) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * ∑' k, ((((k + (m + 1)) + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
        ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ≥0∞) ^ (k + (m + 1)) := by
  set f := fun n => ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q)
  have hs := tau_hasSum (ham Λ F h) z Q
  have htail : HasSum (fun n => f (n + (m + 1)))
      (tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m) :=
    (hasSum_nat_add_iff' (m + 1)).2 hs
  rw [← htail.tsum_eq]
  refine (enorm_tsum_le_tsum_enorm (f := fun n => f (n + (m + 1)))).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  refine (term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z _).trans ?_
  exact mul_le_mul_right (inv_fact_mul_T_le Λ _ Z _ hZ S hS _) _

/-- **Eq. (60), general support.**  For any `y ≤ y' < 1`:
`‖τ_z(Q) - D_m‖ ≤ ‖Q‖ (y/y')^{m+1} (1-y')^{-|S|}`. -/
theorem thm6_truncation (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (Z : ℝ≥0)
    (hZ : ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ Z) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ)
    (y' : ℝ≥0) (hyy : 2 * Z * (2 * M * ‖z‖₊) ≤ y') (hy' : y' < 1) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤
      ‖Q‖ * ((((2 * Z * (2 * M * ‖z‖₊)) / y' : ℝ≥0) : ℝ) ^ (m + 1) *
        (1 / (1 - (y' : ℝ)) ^ S.card)) := by
  set y : ℝ≥0 := 2 * Z * (2 * M * ‖z‖₊)
  set θ : ℝ≥0 := y / y'
  have hs : 1 ≤ S.card := Finset.card_pos.2 hS
  have hθ1 : θ ≤ 1 := by
    rcases eq_or_ne y' 0 with h0 | h0
    · simp [θ, h0]
    · exact div_le_one_of_le₀ hyy zero_le
  have hyθ : y = θ * y' := by
    rcases eq_or_ne y' 0 with h0 | h0
    · have : y = 0 := le_antisymm (h0 ▸ hyy) zero_le
      simp [θ, h0, this]
    · simp [θ, div_mul_cancel₀ _ h0]
  have key : ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * ((θ : ℝ≥0∞) ^ (m + 1) *
        ENNReal.ofReal (1 / (1 - (y' : ℝ)) ^ S.card)) := by
    refine (series_tail_le 𝔄 Λ F Z hZ h hloc M hM S hS Q hQ z m).trans (mul_le_mul_right ?_ _)
    calc ∑' k, ((((k + (m + 1)) + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
          (y : ℝ≥0∞) ^ (k + (m + 1))
        ≤ ∑' k, (θ : ℝ≥0∞) ^ (m + 1) * (((((k + (m + 1)) + (S.card - 1)).choose
            (S.card - 1) : ℕ) : ℝ≥0∞) * (y' : ℝ≥0∞) ^ (k + (m + 1))) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [hyθ, ENNReal.coe_mul, mul_pow, pow_add (θ : ℝ≥0∞) k]
          have : (θ : ℝ≥0∞) ^ k ≤ 1 := pow_le_one₀ zero_le (by exact_mod_cast hθ1)
          calc _ = (θ : ℝ≥0∞) ^ k * ((θ : ℝ≥0∞) ^ (m + 1) * (((((k + (m + 1)) + (S.card - 1)).choose
                  (S.card - 1) : ℕ) : ℝ≥0∞) * (y' : ℝ≥0∞) ^ (k + (m + 1)))) := by ring
            _ ≤ 1 * _ := mul_le_mul_left this _
            _ = _ := one_mul _
      _ = (θ : ℝ≥0∞) ^ (m + 1) * ∑' k, (((((k + (m + 1)) + (S.card - 1)).choose
            (S.card - 1) : ℕ) : ℝ≥0∞) * (y' : ℝ≥0∞) ^ (k + (m + 1))) := ENNReal.tsum_mul_left
      _ ≤ (θ : ℝ≥0∞) ^ (m + 1) * ∑' N, ((((N + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
            (y' : ℝ≥0∞) ^ N) :=
          mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (m + 1))
            (fun N => ((((N + (S.card - 1)).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
              (y' : ℝ≥0∞) ^ N))) _
      _ = _ := by rw [tsum_choose_geom _ _ hy', show S.card - 1 + 1 = S.card by omega]
  have hpos : (0 : ℝ) ≤ 1 / (1 - (y' : ℝ)) ^ S.card := by
    have : (y' : ℝ) < 1 := by exact_mod_cast hy'
    have : 0 < 1 - (y' : ℝ) := by linarith
    positivity
  rw [← ENNReal.ofReal_coe_nnreal (p := θ), ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at key
  simpa using real_of_enorm (by positivity) key

/-- **Eq. (60)–(63), single site, the paper's form**: `‖τ_z(Q) - D_m‖ ≤ ‖Q‖ y^{m+1}/(1-y)`. -/
theorem thm6_truncation_site (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (Z : ℝ≥0)
    (hZ : ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ Z) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (s : ℤ) (Q : A) (hQ : Q ∈ 𝔄.L {s}) (z : ℂ) (m : ℕ)
    (hy : 2 * Z * (2 * M * ‖z‖₊) < 1) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤
      ‖Q‖ * (((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ) ^ (m + 1) /
        (1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ))) := by
  set y : ℝ≥0 := 2 * Z * (2 * M * ‖z‖₊)
  have key := series_tail_le 𝔄 Λ F Z hZ h hloc M hM {s} (Finset.singleton_nonempty s) Q hQ z m
  simp only [Finset.card_singleton, Nat.sub_self, add_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul] at key
  have h1y : 0 < 1 - (y : ℝ) := by
    have : (y : ℝ) < 1 := by exact_mod_cast hy
    linarith
  have hgeom : ∑' k, (y : ℝ≥0∞) ^ (k + (m + 1)) =
      ENNReal.ofReal ((y : ℝ) ^ (m + 1) / (1 - (y : ℝ))) := by
    have h0 : ∑' k, (y : ℝ≥0∞) ^ k = ENNReal.ofReal (1 / (1 - (y : ℝ))) := by
      simpa using tsum_choose_geom 0 y hy
    calc ∑' k, (y : ℝ≥0∞) ^ (k + (m + 1)) = (∑' k, (y : ℝ≥0∞) ^ k) * (y : ℝ≥0∞) ^ (m + 1) := by
          rw [← ENNReal.tsum_mul_right]; simp_rw [pow_add]
      _ = _ := by
          rw [h0, ← ENNReal.ofReal_coe_nnreal (p := y), ← ENNReal.ofReal_pow (NNReal.coe_nonneg _),
            ← ENNReal.ofReal_mul (div_nonneg zero_le_one h1y.le)]
          congr 1; ring
  rw [hgeom] at key
  have hpos : (0 : ℝ) ≤ (y : ℝ) ^ (m + 1) / (1 - (y : ℝ)) :=
    div_nonneg (pow_nonneg (NNReal.coe_nonneg _) _) h1y.le
  simpa using real_of_enorm hpos key

/-- **Eq. (61), corrected**:
`‖D_m - B_m^R‖ ≤ ‖Q‖ · 2ε |S| x (1-y)^{-(|S|+1)}`, with `ε ≥ ∑_{r>R} F(r)`, `x = 2M|z|`. -/
theorem thm6_longrange_abstract (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (Z ε : ℝ≥0)
    (R : ℕ) (hZ : ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ Z)
    (hε : ∑' r, ((F (r + R + 1) : ℝ≥0) : ℝ≥0∞) ≤ ε) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ)
    (hy : 2 * Z * (2 * M * ‖z‖₊) < 1) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ ≤
      ‖Q‖ * (2 * ε * S.card * (2 * M * ‖z‖) /
        (1 - ((2 * Z * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ)) ^ (S.card + 1)) := by
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  set y : ℝ≥0 := 2 * Z * x
  have hdiff : Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m =
      ∑ n ∈ range (m + 1), ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
        ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q) := by
    simp only [Dtrunc, ← Finset.sum_sub_distrib, smul_sub]
  -- the `n`-th term
  set g : ℕ → ℝ≥0∞ := fun n => ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
    G Λ (fun r => (F r : ℝ≥0∞)) R n S
  have hterm : ∀ n, ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
      ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q)‖ₑ ≤ (‖Q‖₊ : ℝ≥0∞) * g n := by
    intro n
    rw [enorm_smul, enorm_eq_nnnorm, enorm_eq_nnnorm]
    have hc : ((‖(n ! : ℂ)⁻¹ * (Complex.I * z) ^ n‖₊ : ℝ≥0) : ℝ≥0∞) =
        ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n := by
      rw [nnnorm_mul, nnnorm_pow, nnnorm_mul, Complex.nnnorm_I, one_mul,
        nnnorm_inv, Complex.nnnorm_natCast, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.coe_inv (by exact_mod_cast (Nat.factorial_pos n).ne'), ENNReal.coe_natCast]
    rw [hc]
    calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
          (‖(ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q‖₊ : ℝ≥0∞)
        ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n * ((‖Q‖₊ : ℝ≥0∞) *
            ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * G Λ (fun r => (F r : ℝ≥0∞)) R n S) :=
          mul_le_mul_right (ad_pow_sub_le 𝔄 Λ F R h hloc M hM n S Q hQ) _
      _ = _ := by simp only [g, x]; push_cast; ring
  have hg0 : g 0 = 0 := by simp [g, G]
  have hgk : ∀ k, g (k + 1) ≤ (2 * (ε : ℝ≥0∞) * S.card * x) *
      ((((k + S.card).choose S.card : ℕ) : ℝ≥0∞) * (y : ℝ≥0∞) ^ k) := by
    intro k
    simp only [g]
    refine (mul_le_mul_right (G_le_count Λ _ R Z ε hZ hε k S hS) _).trans (le_of_eq ?_)
    have hf : (((k + 1) ! : ℕ) : ℝ≥0∞)⁻¹ * ((k + 1) ! : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos _).ne')
        (ENNReal.natCast_ne_top _)
    have hc : (k + S.card).choose k = (k + S.card).choose S.card := Nat.choose_symm_add
    rw [hc]
    calc (((k + 1) ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ (k + 1) *
          (2 * (ε : ℝ≥0∞) * S.card * (2 * (Z : ℝ≥0∞)) ^ k * ((k + 1) ! : ℝ≥0∞) *
            (((k + S.card).choose S.card : ℕ) : ℝ≥0∞))
        = ((((k + 1) ! : ℕ) : ℝ≥0∞)⁻¹ * ((k + 1) ! : ℝ≥0∞)) * ((2 * (ε : ℝ≥0∞) * S.card * x) *
            ((((k + S.card).choose S.card : ℕ) : ℝ≥0∞) * (2 * (Z : ℝ≥0∞) * x) ^ k)) := by
          ring
      _ = _ := by rw [hf, one_mul]; simp only [y]; push_cast; ring
  have key : ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * ((2 * (ε : ℝ≥0∞) * S.card * x) *
        ENNReal.ofReal (1 / (1 - (y : ℝ)) ^ (S.card + 1))) := by
    rw [hdiff]
    refine (enorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => hterm n).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    rw [Finset.sum_range_succ', hg0, add_zero]
    calc ∑ k ∈ range m, g (k + 1)
        ≤ ∑' k, g (k + 1) := ENNReal.sum_le_tsum _
      _ ≤ ∑' k, (2 * (ε : ℝ≥0∞) * S.card * x) *
            ((((k + S.card).choose S.card : ℕ) : ℝ≥0∞) * (y : ℝ≥0∞) ^ k) :=
          ENNReal.tsum_le_tsum hgk
      _ = _ := by rw [ENNReal.tsum_mul_left, tsum_choose_geom _ _ hy]
  have hpos : (0 : ℝ) ≤ 1 / (1 - (y : ℝ)) ^ (S.card + 1) := by
    have : (y : ℝ) < 1 := by exact_mod_cast hy
    have : 0 < 1 - (y : ℝ) := by linarith
    positivity
  have hx : ((2 * (ε : ℝ≥0∞) * S.card * x)) * ENNReal.ofReal (1 / (1 - (y : ℝ)) ^ (S.card + 1)) =
      ENNReal.ofReal (2 * ε * S.card * (2 * M * ‖z‖) * (1 / (1 - (y : ℝ)) ^ (S.card + 1))) := by
    have e1 : (2 * (ε : ℝ≥0∞) * S.card * x) = ((2 * ε * S.card * x : ℝ≥0) : ℝ≥0∞) := by
      push_cast; ring
    rw [e1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 1
    try (simp only [x]; push_cast; ring)
  rw [hx] at key
  have := real_of_enorm (by positivity) key
  rw [coe_nnnorm] at this
  refine this.trans (le_of_eq ?_)
  ring

/-! ### Theorem `nonAnalyticityT`, item 1: `F(r) ≤ e^{-ξ r^ε}` -/

section item1

variable {ξ ε : ℝ}

lemma hZ_Cxe (hξ : 0 < ξ) (hε : 0 < ε) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) :
    ∑' r, ((F (r + 1) : ℝ≥0) : ℝ≥0∞) ≤ (Cxe ξ ε).toNNReal := tsum_le_Cxe hξ hε F hF

lemma y_Cxe (hξ : 0 < ξ) (hε : 0 < ε) (M : ℝ≥0) (z : ℂ) :
    ((2 * (Cxe ξ ε).toNNReal * (2 * M * ‖z‖₊) : ℝ≥0) : ℝ) = 4 * M * Cxe ξ ε * ‖z‖ := by
  push_cast; rw [Real.coe_toNNReal _ (Cxe_pos hξ hε).le]; ring

/-- **Theorem `nonAnalyticityT`, item 1 (bound on the disk).**  For `F(r) ≤ e^{-ξ r^ε}` and
`4 M C_{ξ,ε} |z| < 1` (with `M = 1`: `4Γ(1/ε)|z|/(εξ^{1/ε}) < 1`):
`‖τ_z(Q)‖ ≤ ‖Q‖ (1 - 4MC_{ξ,ε}|z|)^{-|supp Q|}`, uniformly in the volume. -/
theorem nonAnalyticityT_item1 (𝔄 : QuasiLocal A) (hξ : 0 < ξ) (hε : 0 < ε) (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ)
    (hy : 4 * M * Cxe ξ ε * ‖z‖ < 1) :
    ‖tau (ham Λ F h) z Q‖ ≤ ‖Q‖ / (1 - 4 * M * Cxe ξ ε * ‖z‖) ^ S.card := by
  have hy' : 2 * (Cxe ξ ε).toNNReal * (2 * M * ‖z‖₊) < 1 := by
    rw [← NNReal.coe_lt_coe, y_Cxe hξ hε]; exact_mod_cast hy
  have := thm6_bound_abstract 𝔄 Λ F _ (hZ_Cxe hξ hε F hF) h hloc M hM S hS Q hQ z hy'
  rw [y_Cxe hξ hε] at this
  simpa [div_eq_mul_inv] using this

/-- **Eq. (`DeltaBound2`), single site, the form of the notes**:
`‖τ_z(Q) - D_m‖ ≤ ‖Q‖ y^{m+1}/(1-y) = ‖Q‖ e^{-(m+1) log(1/y)}/(1-y)`, `y = 4MC_{ξ,ε}|z|`. -/
theorem nonAnalyticityT_Delta_site (𝔄 : QuasiLocal A) (hξ : 0 < ξ) (hε : 0 < ε) (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (s : ℤ) (Q : A) (hQ : Q ∈ 𝔄.L {s}) (z : ℂ) (m : ℕ) (hy : 4 * M * Cxe ξ ε * ‖z‖ < 1) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤
      ‖Q‖ * ((4 * M * Cxe ξ ε * ‖z‖) ^ (m + 1) / (1 - 4 * M * Cxe ξ ε * ‖z‖)) := by
  have hy' : 2 * (Cxe ξ ε).toNNReal * (2 * M * ‖z‖₊) < 1 := by
    rw [← NNReal.coe_lt_coe, y_Cxe hξ hε]; exact_mod_cast hy
  have := thm6_truncation_site 𝔄 Λ F _ (hZ_Cxe hξ hε F hF) h hloc M hM s Q hQ z m hy'
  rwa [y_Cxe hξ hε] at this

/-- **Eq. (`DeltaBound2`)**, general support: there are `C₁` and `C₂ > 0`, independent of the
volume `Λ` and of `m`, with `‖Δ_m‖ = ‖τ_z(Q) - D_m‖ ≤ ‖Q‖ C₁ e^{-m C₂}`. -/
theorem nonAnalyticityT_Delta (𝔄 : QuasiLocal A) (hξ : 0 < ξ) (hε : 0 < ε)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ)
    (hy : 4 * M * Cxe ξ ε * ‖z‖ < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₂ ∧ ∀ (Λ : Finset ℤ) (m : ℕ),
      ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤ ‖Q‖ * C₁ * Real.exp (-(m * C₂)) := by
  set y : ℝ≥0 := 2 * (Cxe ξ ε).toNNReal * (2 * M * ‖z‖₊)
  have hy' : y < 1 := by
    rw [← NNReal.coe_lt_coe, y_Cxe hξ hε]; exact_mod_cast hy
  set y' : ℝ≥0 := (1 + y) / 2
  have hyy : y ≤ y' := by
    rw [← NNReal.coe_le_coe]; simp only [y']; push_cast
    have : (y : ℝ) < 1 := by exact_mod_cast hy'
    linarith
  have hy'1 : y' < 1 := by
    rw [← NNReal.coe_lt_coe]; simp only [y']; push_cast
    have : (y : ℝ) < 1 := by exact_mod_cast hy'
    linarith
  set θ : ℝ := ((y / y' : ℝ≥0) : ℝ)
  have hθ0 : 0 ≤ θ := NNReal.coe_nonneg _
  have hθ1 : θ < 1 := by
    have hy'0 : (0 : ℝ) < y' := by
      simp only [y']; push_cast; positivity
    simp only [θ]; push_cast
    rw [div_lt_one hy'0]
    simp only [y']; push_cast
    have : (y : ℝ) < 1 := by exact_mod_cast hy'
    linarith
  set θb : ℝ := max θ (1 / 2)
  have hθb0 : 0 < θb := lt_max_of_lt_right (by norm_num)
  have hθb1 : θb < 1 := max_lt hθ1 (by norm_num)
  refine ⟨1 / (1 - (y' : ℝ)) ^ S.card, -Real.log θb, ?_, fun Λ m => ?_⟩
  · exact neg_pos.2 (Real.log_neg hθb0 hθb1)
  have key := thm6_truncation 𝔄 Λ F _ (hZ_Cxe hξ hε F hF) h hloc M hM S hS Q hQ z m y' hyy hy'1
  refine key.trans ?_
  have hexp : Real.exp (-(m * -Real.log θb)) = θb ^ m := by
    rw [show -(↑m * -Real.log θb) = ↑m * Real.log θb by ring, Real.exp_nat_mul,
      Real.exp_log hθb0]
  rw [hexp]
  have hC : 0 ≤ 1 / (1 - (y' : ℝ)) ^ S.card := by
    have : (y' : ℝ) < 1 := by exact_mod_cast hy'1
    have : 0 < 1 - (y' : ℝ) := by linarith
    positivity
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (le_of_eq (mul_assoc _ _ _).symm)
  calc θ ^ (m + 1) * (1 / (1 - (y' : ℝ)) ^ S.card)
      ≤ θb ^ m * (1 / (1 - (y' : ℝ)) ^ S.card) := by
        refine mul_le_mul_of_nonneg_right ?_ hC
        calc θ ^ (m + 1) ≤ θ ^ m := pow_le_pow_of_le_one hθ0 hθ1.le (by omega)
          _ ≤ θb ^ m := pow_le_pow_left₀ hθ0 (le_max_left _ _) m
    _ = _ := by ring

/-- **Eq. (`GammaDecay2`)**: for `R ≥ 1`,
`‖Γ_m^R‖ = ‖D_m - B_m^R‖ ≤ ‖Q‖ C₃ R^{1-ε} e^{-ξ R^ε}`, with the explicit constant
`C₃ = 4M|z| |supp Q| K_{ξ,ε} / (1 - 4MC_{ξ,ε}|z|)^{|supp Q|+1}` (independent of `Λ`, `m`, `R`). -/
theorem nonAnalyticityT_Gamma (𝔄 : QuasiLocal A) (hξ : 0 < ξ) (hε : 0 < ε) (hε1 : ε < 1)
    (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε))
    (R : ℕ) (hR : 1 ≤ R) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ)
    (hy : 4 * M * Cxe ξ ε * ‖z‖ < 1) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ ≤
      ‖Q‖ * (4 * M * ‖z‖ * S.card * Kxe ξ ε / (1 - 4 * M * Cxe ξ ε * ‖z‖) ^ (S.card + 1)) *
        ((R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε)) := by
  have hy' : 2 * (Cxe ξ ε).toNNReal * (2 * M * ‖z‖₊) < 1 := by
    rw [← NNReal.coe_lt_coe, y_Cxe hξ hε]; exact_mod_cast hy
  have hε0 : 0 ≤ Kxe ξ ε * (R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε) := by
    have := Kxe_pos hξ hε; positivity
  have := thm6_longrange_abstract 𝔄 Λ F _ _ R (hZ_Cxe hξ hε F hF)
    (tsum_tail_le hξ hε hε1 F hF R hR) h hloc M hM S hS Q hQ z m hy'
  rw [y_Cxe hξ hε, Real.coe_toNNReal _ hε0] at this
  refine this.trans (le_of_eq ?_)
  ring

end item1

/-! ### Theorem `nonAnalyticityT`, item 2: `F(r) ≥ e^{-ξ r^ε}` -/

section item2

variable {ξ ε : ℝ}

/-- **Eq. (`65`)**: with `n_k = 2^k - 1` and any volume `Λ ⊇ {0, …, n_k}`,
`T_{n_k}(0) ≥ n_k! · 2^{-(n_k-k)} · exp(-ξ c_ε ((n_k+1) - (n_k+1)^ε))`. -/
theorem nonAnalyticityT_eq65 (hε1 : ε < 1) (F : ℕ → ℝ≥0∞)
    (hF : ∀ r : ℕ, 1 ≤ r → ENNReal.ofReal (Real.exp (-ξ * (r : ℝ) ^ ε)) ≤ F r)
    (k : ℕ) (Λ : Finset ℤ) (hΛ : Finset.Ico (0 : ℤ) (2 ^ k) ⊆ Λ) :
    ENNReal.ofReal (((2 ^ k - 1) ! : ℕ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ (2 ^ k - 1)) *
      Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)))
      ≤ T Λ F (2 ^ k - 1) {0} := by
  rw [← wq_eq_nk]
  have hD := D_lower_gen (F := F) (wq ξ ε) wq_zero (fun _ => wq_nonneg _) (fun j => by
    rw [wq_succ hε1, ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (hF (2 ^ j) Nat.one_le_two_pow) _) k
  have h0 : ({0} : Finset ℤ) ⊆ Λ := by
    rw [Finset.singleton_subset_iff]; exact hΛ (by simp)
  exact hD.trans (Lp_le_T Λ _ hΛ _ {0} h0)

/-- **Theorem `nonAnalyticityT`, item 2.**  If `F(r) ≥ e^{-ξ r^ε}`, the volume-uniform cluster
generating function `sup_L ∑_n x^n T_n^{[-L,L]}(0)/n!` is infinite for every `x ≥ 2 e^{ξ c_ε}`:
`𝒯_{ξ,ε}` is not entire in the thermodynamic limit, and its radius is `R_𝒯 ≤ 2 e^{ξ c_ε}`. -/
theorem nonAnalyticityT_item2 (hξ : 0 < ξ) (hε1 : ε < 1) (F : ℕ → ℝ≥0∞)
    (hF : ∀ r : ℕ, 1 ≤ r → ENNReal.ofReal (Real.exp (-ξ * (r : ℝ) ^ ε)) ≤ F r)
    (x : ℝ≥0) (hx : 2 * Real.exp (ξ * cε ε) ≤ x) :
    ⨆ L : ℕ, ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
      T (Finset.Icc (-(L : ℤ)) L) F n {0} = ⊤ := by
  set a : ℝ := ξ * cε ε
  have ha : 0 ≤ a := (mul_pos hξ (cε_pos hε1)).le
  -- the lower bound for each `k`
  have hk : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * Real.exp (-a)) ≤
      ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
        T (Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ)) F n {0} := by
    intro k
    set N := 2 ^ k - 1 with hN
    set Λ : Finset ℤ := Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ)
    have hΩ : Finset.Ico (0 : ℤ) (2 ^ k) ⊆ Λ := by
      intro t ht
      simp only [Finset.mem_Ico] at ht
      simp only [Λ, Finset.mem_Icc]
      push_cast
      constructor <;> linarith
    have hT := nonAnalyticityT_eq65 hε1 F hF k Λ hΩ
    rw [← hN] at hT
    have hN1 : ((N : ℝ) + 1) = (2 : ℝ) ^ k := by
      rw [hN, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    set w : ℝ := Real.exp (-ξ * cε ε * (((N : ℝ) + 1) - ((N : ℝ) + 1) ^ ε))
    have hw : Real.exp (-(a * (N + 1))) ≤ w := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ ((N : ℝ) + 1) ^ ε := by positivity
      simp only [a]; nlinarith
    have hxN : Real.exp (a * N) ≤ ((x : ℝ) / 2) ^ N := by
      rw [show a * N = N * a by ring, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ N
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith
    have hreal : (2 : ℝ) ^ k * Real.exp (-a) ≤ (x : ℝ) ^ N * ((2 : ℝ) ^ k / (2 : ℝ) ^ N) * w := by
      have e1 : (x : ℝ) ^ N * ((2 : ℝ) ^ k / (2 : ℝ) ^ N) * w = (2 : ℝ) ^ k * (((x : ℝ) / 2) ^ N * w) := by
        rw [div_pow]; field_simp
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc Real.exp (-a) = Real.exp (a * N) * Real.exp (-(a * (N + 1))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ ((x : ℝ) / 2) ^ N * w := by
            gcongr
    refine le_trans ?_ (ENNReal.le_tsum N)
    calc ENNReal.ofReal ((2 : ℝ) ^ k * Real.exp (-a))
        ≤ ENNReal.ofReal ((x : ℝ) ^ N * ((2 : ℝ) ^ k / (2 : ℝ) ^ N) * w) := ENNReal.ofReal_le_ofReal hreal
      _ = ((N ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ N *
            ENNReal.ofReal (((N ! : ℕ) : ℝ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ N) * w) := by
          have hf : ((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((N ! : ℕ) : ℝ≥0∞) = 1 :=
            ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.factorial_pos N).ne')
              (ENNReal.natCast_ne_top _)
          have hY : 0 ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ N * w := by positivity
          calc ENNReal.ofReal ((x : ℝ) ^ N * ((2 : ℝ) ^ k / (2 : ℝ) ^ N) * w)
              = ENNReal.ofReal ((x : ℝ) ^ N * ((2 : ℝ) ^ k / (2 : ℝ) ^ N * w)) := by rw [mul_assoc]
            _ = (x : ℝ≥0∞) ^ N * ENNReal.ofReal ((2 : ℝ) ^ k / (2 : ℝ) ^ N * w) := by
                rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
                  ENNReal.ofReal_coe_nnreal]
            _ = (((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((N ! : ℕ) : ℝ≥0∞)) *
                  ((x : ℝ≥0∞) ^ N * ENNReal.ofReal ((2 : ℝ) ^ k / (2 : ℝ) ^ N * w)) := by
                rw [hf, one_mul]
            _ = _ := by
                rw [mul_assoc (((N ! : ℕ) : ℝ)), ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
                ring
      _ ≤ ((N ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ N * T Λ F N {0} :=
          mul_le_mul_right hT _
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨k, hkr⟩ := pow_unbounded_of_one_lt ((r : ℝ) * Real.exp a) (by norm_num : (1 : ℝ) < 2)
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k * Real.exp (-a)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        exact hkr.le
    _ ≤ _ := hk k
    _ ≤ _ := le_iSup (fun L : ℕ => ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
        T (Finset.Icc (-(L : ℤ)) L) F n {0}) (2 ^ k)

/-- Complement to item 2: for `2 C_{ξ,ε} x < 1` the same volume-uniform generating function is
finite, so `(2C_{ξ,ε})^{-1} ≤ R_𝒯 ≤ 2e^{ξc_ε}`. -/
theorem nonAnalyticityT_item2_lower (hξ : 0 < ξ) (hε : 0 < ε) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) (x : ℝ≥0)
    (hx : 2 * Cxe ξ ε * x < 1) :
    ⨆ L : ℕ, ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
      T (Finset.Icc (-(L : ℤ)) L) (fun r => (F r : ℝ≥0∞)) n {0} < ⊤ := by
  have hy : 2 * (Cxe ξ ε).toNNReal * x < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast; rw [Real.coe_toNNReal _ (Cxe_pos hξ hε).le]; exact hx
  refine lt_of_le_of_lt (iSup_le fun L => T_egf_le _ _ _ x (hZ_Cxe hξ hε F hF) hy {0}
    (Finset.singleton_nonempty 0)) ENNReal.ofReal_lt_top

end item2

end

end Thm2
