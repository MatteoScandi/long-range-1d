import QTO.DecayRates

/-!
# Explicit correlation rates

* **Algebraic decay.** `Ξ(x) ≤ c₀ (1+x)^{-(p+1)}` with `p > 0` gives
  `S_N(k) ≤ c₀ (1 + 1/p)(1+k)^{-p}`, and then `Δ(r) ≤ C (1+r)^{-p}` (`decay_alg`). For two-body
  interactions `Ξ(x) ≤ N(1+x)^{-(α-1)}`, so `p = α − 2` (`decay_twoBody`).
* **Exponential decay.** `Ξ(x) = c₀ e^{-νx}` gives `S_N(k+N) = e^{-νN} S_N(k)`, and then
  `Δ(r) ≤ C e^{-ν' r}` with `ν' = min{ν/2, log(1/q)/(2N)}` (`decay_exp`).

Each regime needs an explicit smallness condition, as in the manuscript ("`N` large enough"):
* `2γ(m) 2^p < 1 − q₀` (algebraic);
* `2D⁴ e^{-νN} ≤ q₀/2` and `q = q₀ + 2C S_N(m) < 1` (exponential).
-/

open Set Filter Topology Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-! ### Elementary power sums -/

/-- `a^{-(p+1)} ≤ ((a−1)^{-p} − a^{-p})/p` for `a ≥ 2`, `p > 0`. -/
lemma rpow_neg_succ_le {p a : ℝ} (hp : 0 < p) (ha : 2 ≤ a) :
    a ^ (-(p + 1)) ≤ ((a - 1) ^ (-p) - a ^ (-p)) / p := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  -- `(a−1)^{-p} = a^{-p} (a/(a−1))^p`
  have e1 : (a - 1) ^ (-p) = a ^ (-p) * (a / (a - 1)) ^ p := by
    rw [div_rpow ha0.le ha1.le, rpow_neg ha0.le, rpow_neg ha1.le]
    field_simp
  -- `(a/(a−1))^p ≥ 1 + p/a`
  have hy : 0 < a / (a - 1) := div_pos ha0 ha1
  have e2 : 1 + p / a ≤ (a / (a - 1)) ^ p := by
    rw [rpow_def_of_pos hy]
    have hlog : 1 / a ≤ log (a / (a - 1)) := by
      have := one_sub_inv_le_log_of_pos hy
      have e : 1 - (a / (a - 1))⁻¹ = 1 / a := by field_simp; ring
      linarith
    have := add_one_le_exp (log (a / (a - 1)) * p)
    have : p / a ≤ log (a / (a - 1)) * p := by
      rw [div_eq_mul_one_div, mul_comm p]; exact mul_le_mul_of_nonneg_right hlog hp.le
    linarith
  have e3 : a ^ (-(p + 1)) = a ^ (-p) / a := by
    rw [show -(p + 1) = -p - 1 by ring, rpow_sub_one ha0.ne']
  rw [e1, e3, le_div_iff₀ hp]
  have hap : 0 < a ^ (-p) := rpow_pos_of_pos ha0 _
  have : a ^ (-p) * (1 + p / a) ≤ a ^ (-p) * (a / (a - 1)) ^ p := mul_le_mul_of_nonneg_left e2 hap.le
  have e4 : a ^ (-p) / a * p = a ^ (-p) * (1 + p / a) - a ^ (-p) := by field_simp; ring
  linarith

/-- Partial sums: `Σ_{j<n} (1+k+j)^{-(p+1)} ≤ (1 + 1/p)(1+k)^{-p}`. -/
lemma sum_rpow_le {p : ℝ} (hp : 0 < p) (k n : ℕ) :
    ∑ j ∈ range n, (1 + k + j : ℝ) ^ (-(p + 1)) ≤ (1 + 1 / p) * (1 + k : ℝ) ^ (-p) := by
  have hk1 : (1 : ℝ) ≤ 1 + k := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hk0 : (0 : ℝ) < 1 + k := by linarith
  have hfirst : (1 + k : ℝ) ^ (-(p + 1)) ≤ (1 + k : ℝ) ^ (-p) :=
    rpow_le_rpow_of_exponent_le hk1 (by linarith)
  -- telescoping bound for the tail
  have htail : ∀ n, ∑ j ∈ range n, (1 + k + (j + 1 : ℕ) : ℝ) ^ (-(p + 1)) ≤
      ((1 + k : ℝ) ^ (-p) - (1 + k + n : ℝ) ^ (-p)) / p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h := rpow_neg_succ_le hp (a := 1 + k + (n + 1 : ℕ)) (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have e : (1 + k + (n + 1 : ℕ) : ℝ) - 1 = 1 + k + n := by push_cast; ring
      rw [e] at h
      calc _ ≤ ((1 + k : ℝ) ^ (-p) - (1 + k + n : ℝ) ^ (-p)) / p +
            ((1 + k + n : ℝ) ^ (-p) - (1 + k + (n + 1 : ℕ) : ℝ) ^ (-p)) / p := add_le_add ih h
        _ = _ := by push_cast; ring
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    have h1 := htail n
    have h2 : 0 ≤ (1 + k + n : ℝ) ^ (-p) := rpow_nonneg (by positivity) _
    simp only [Nat.cast_zero, add_zero]
    have e : (∑ j ∈ range n, (1 + k + ((j + 1 : ℕ) : ℝ) : ℝ) ^ (-(p + 1))) =
        ∑ j ∈ range n, (1 + k + (j + 1 : ℕ) : ℝ) ^ (-(p + 1)) := rfl
    calc ∑ j ∈ range n, (1 + k + ((j + 1 : ℕ) : ℝ)) ^ (-(p + 1)) + (1 + k : ℝ) ^ (-(p + 1))
        ≤ ((1 + k : ℝ) ^ (-p) - (1 + k + n : ℝ) ^ (-p)) / p + (1 + k : ℝ) ^ (-p) :=
          add_le_add h1 hfirst
      _ ≤ (1 + k : ℝ) ^ (-p) / p + (1 + k : ℝ) ^ (-p) := by
          gcongr; linarith
      _ = (1 + 1 / p) * (1 + k : ℝ) ^ (-p) := by field_simp; ring

/-- **Tail sums along progressions.** If `0 ≤ Ξ(x) ≤ c₀(1+x)^{-(p+1)}`, then
`S_N(k) ≤ c₀ (1 + 1/p) (1+k)^{-p}`. -/
theorem Ssum_le_rpow {Ξ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (h0 : ∀ x, 0 ≤ Ξ x) {c₀ p : ℝ}
    (hp : 0 < p) (hc : 0 ≤ c₀) (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * (1 + x : ℝ) ^ (-(p + 1))) (k : ℕ) :
    Ssum Ξ N k ≤ c₀ * (1 + 1 / p) * (1 + k : ℝ) ^ (-p) := by
  set f : ℕ → ℝ := fun j => c₀ * (1 + k + j : ℝ) ^ (-(p + 1))
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg hc (rpow_nonneg (by positivity) _)
  have hfs : ∀ n, ∑ j ∈ range n, f j ≤ c₀ * ((1 + 1 / p) * (1 + k : ℝ) ^ (-p)) := by
    intro n; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_rpow_le hp k n) hc
  have hsf : Summable f := summable_of_sum_range_le hf0 hfs
  have hle : ∀ j, Ξ (k + j) ≤ f j := fun j => by
    have := hΞ (k + j); simp only [f]; push_cast at this; rwa [← add_assoc] at this
  have hsΞ : Summable fun j => Ξ (k + j) := hsf.of_nonneg_of_le (fun j => h0 _) hle
  have hinj : Function.Injective (fun s : ℕ => s * N) := fun a b h =>
    Nat.eq_of_mul_eq_mul_right hN h
  unfold Ssum
  calc ∑' s, Ξ (k + s * N) ≤ ∑' j, Ξ (k + j) :=
        (hsΞ.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ => h0 _) (fun _ => le_rfl) hsΞ
    _ ≤ ∑' j, f j := hsΞ.tsum_le_tsum hle hsf
    _ ≤ c₀ * ((1 + 1 / p) * (1 + k : ℝ) ^ (-p)) := Real.tsum_le_of_sum_range_le hf0 hfs
    _ = _ := by ring

/-! ### The power profile `g(n) = (1+n)^{-p}` -/

lemma pow_profile_pos {p : ℝ} (n : ℕ) : 0 < (1 + n : ℝ) ^ (-p) := rpow_pos_of_pos (by positivity) _

lemma pow_profile_anti {p : ℝ} (hp : 0 < p) : Antitone fun n : ℕ => (1 + n : ℝ) ^ (-p) := by
  intro a b h
  exact rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (by omega : 1 + a ≤ 1 + b))
    (by linarith)

/-- `(1+x)^{-p} ≤ 2^p (1+y)^{-p}` whenever `1 + y ≤ 2(1+x)`. -/
lemma pow_profile_shift {p x y : ℝ} (_hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 1 + y ≤ 2 * (1 + x)) :
    (1 + x) ^ (-p) ≤ 2 ^ p * (1 + y) ^ (-p) := by
  have h1 : (2 * (1 + x)) ^ (-p) ≤ (1 + y) ^ (-p) := rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  rw [mul_rpow (by norm_num) (by positivity), rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h1
  have h2 : (0 : ℝ) < 2 ^ p := rpow_pos_of_pos (by norm_num) _
  calc (1 + x) ^ (-p) = 2 ^ p * ((2 ^ p)⁻¹ * (1 + x) ^ (-p)) := by field_simp
    _ ≤ 2 ^ p * (1 + y) ^ (-p) := mul_le_mul_of_nonneg_left h1 h2.le

lemma pow_profile_dbl {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (1 + (n / 2 : ℕ) : ℝ) ^ (-p) ≤ 2 ^ p * (1 + n : ℝ) ^ (-p) :=
  pow_profile_shift hp (by positivity) (by positivity) (by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    have : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast this
    linarith)

/-- `θ (1+n)^{-p} ≤ (2+n)^{-p}` for all large `n`, for any `θ < 1`. -/
lemma pow_profile_ratio {p θ : ℝ} (_hp : 0 < p) (hθ : θ < 1) :
    ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → θ * (1 + n : ℝ) ^ (-p) ≤ (1 + (n + 1 : ℕ) : ℝ) ^ (-p) := by
  -- `((1+n)/(2+n))^p → 1`
  have ht : Tendsto (fun n : ℕ => ((1 + n : ℝ) / (2 + n)) ^ p) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 + n : ℝ) / (2 + n)) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      field_simp; ring
    simpa using h1.rpow_const (Or.inl one_ne_zero)
  obtain ⟨n₁, hn₁⟩ := (ht.eventually (lt_mem_nhds hθ)).exists_forall_of_atTop
  refine ⟨n₁, fun n hn => ?_⟩
  have h := (hn₁ n hn).le
  have hpos : (0 : ℝ) < 1 + n := by positivity
  have e : (1 + (n + 1 : ℕ) : ℝ) ^ (-p) = ((1 + n : ℝ) / (2 + n)) ^ p * (1 + n : ℝ) ^ (-p) := by
    rw [div_rpow hpos.le (by positivity), rpow_neg hpos.le, rpow_neg (by positivity)]
    push_cast
    rw [show (1 + ((n : ℝ) + 1)) = 2 + n by ring]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h (pow_profile_pos n).le


/-- `(1+x)^{-p} ≤ L^p (1+y)^{-p}` whenever `1 + y ≤ L(1+x)`. -/
lemma pow_profile_shiftL {p x y L : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L)
    (h : 1 + y ≤ L * (1 + x)) : (1 + x) ^ (-p) ≤ L ^ p * (1 + y) ^ (-p) := by
  have h1 : (L * (1 + x)) ^ (-p) ≤ (1 + y) ^ (-p) :=
    rpow_le_rpow_of_nonpos (by positivity) h (by linarith)
  rw [mul_rpow hL.le (by positivity), rpow_neg hL.le] at h1
  have h2 : (0 : ℝ) < L ^ p := rpow_pos_of_pos hL _
  calc (1 + x) ^ (-p) = L ^ p * ((L ^ p)⁻¹ * (1 + x) ^ (-p)) := by field_simp
    _ ≤ L ^ p * (1 + y) ^ (-p) := mul_le_mul_of_nonneg_left h1 h2.le

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

lemma Δ_le_six (r : ℕ) : q.Δ hS hTH r ≤ 6 := by
  unfold Δ; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

lemma Δ_le_main {r : ℕ} (hr : 2 * N ≤ r) :
    q.Δ hS hTH r ≤ 3 * (32 * K ^ 2 * Dc K ^ 6) * Ssum Ξ N (r / 2) +
      6 * q.forget hS hTH (r / (2 * N) - 1) := by
  unfold Δ; simp only [hr, ↓reduceIte]; exact min_le_right _ _

/-- **Thm. decayCorr, algebraic rate.** If `Ξ(x) ≤ c₀(1+x)^{-(p+1)}` with `p > 0` and
`q₀ + 2γ(m) 2^p < 1`, then `Δ(r) ≤ C (1+r)^{-p}`. -/
theorem decay_alg {c₀ p : ℝ} (hp : 0 < p) (hc : 0 ≤ c₀)
    (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * (1 + x : ℝ) ^ (-(p + 1)))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (1 + r : ℝ) ^ (-p) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set g : ℕ → ℝ := fun n => (1 + n : ℝ) ^ (-p)
  set θ := (q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p + 1) / 2
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have hθ : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p < θ := by
    simp only [θ]; linarith
  obtain ⟨n₁, hn₁⟩ := pow_profile_ratio hp hθ1
  set cS := c₀ * (1 + 1 / p) * 2 ^ p
  have hcS : 0 ≤ cS := by positivity
  have hSb := Ssum_le_rpow hN hS.tail.nonneg hp hc hΞ
  have hdom : ∀ n, Ssum Ξ N ((n - n / 2) * N) ≤ cS * g n := by
    intro n
    refine le_trans (hSb _) ?_
    have hsh : (1 + ((n - n / 2) * N : ℕ) : ℝ) ^ (-p) ≤ 2 ^ p * (1 + n : ℝ) ^ (-p) := by
      apply pow_profile_shift hp (by positivity) (by positivity)
      have h1 : n ≤ 2 * ((n - n / 2) * N) := by
        have : n - n / 2 ≤ (n - n / 2) * N := Nat.le_mul_of_pos_right _ hN
        omega
      have : (n : ℝ) ≤ 2 * ((n - n / 2) * N : ℕ) := by exact_mod_cast h1
      linarith
    calc c₀ * (1 + 1 / p) * (1 + ((n - n / 2) * N : ℕ) : ℝ) ^ (-p)
        ≤ c₀ * (1 + 1 / p) * (2 ^ p * (1 + n : ℝ) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hsh (by positivity)
      _ = cS * g n := by simp only [cS, g]; ring
  obtain ⟨Calg, hCalg, hf⟩ := q.forget_alg hS hTH g n₁ (fun n => pow_profile_pos n)
    (pow_profile_dbl hp) hn₁ hθ hcS hdom
  set c₁ := 32 * K ^ 2 * Dc K ^ 6
  have hc₁ : 0 ≤ c₁ := by positivity
  refine ⟨6 * (1 + 2 * N : ℝ) ^ p + 3 * c₁ * (c₀ * (1 + 1 / p) * 2 ^ p) +
    6 * (2 * Calg) * (4 * N : ℝ) ^ p, fun r => ?_⟩
  have hgr : 0 < (1 + r : ℝ) ^ (-p) := pow_profile_pos r
  have hA : 0 ≤ 6 * (1 + 2 * N : ℝ) ^ p := by positivity
  have hB : 0 ≤ 3 * c₁ * (c₀ * (1 + 1 / p) * 2 ^ p) := by positivity
  have hC : 0 ≤ 6 * (2 * Calg) * (4 * N : ℝ) ^ p := by positivity
  by_cases hr : 2 * N ≤ r
  · have hmain := q.Δ_le_main hS hTH hr
    set t := r / (2 * N)
    have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    -- the `S_N` term
    have hS1 : Ssum Ξ N (r / 2) ≤ c₀ * (1 + 1 / p) * 2 ^ p * (1 + r : ℝ) ^ (-p) := by
      refine le_trans (hSb _) ?_
      have := pow_profile_dbl hp r
      calc c₀ * (1 + 1 / p) * (1 + (r / 2 : ℕ) : ℝ) ^ (-p)
          ≤ c₀ * (1 + 1 / p) * (2 ^ p * (1 + r : ℝ) ^ (-p)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    -- the forgetting term
    have hF : q.forget hS hTH (t - 1) ≤ 2 * Calg * ((4 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p)) := by
      refine le_trans (hf (t - 1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply pow_profile_shiftL hp (by positivity) (by positivity) (by positivity)
      have hlt : r < (t + 1) * (2 * N) := by
        have h1 := Nat.div_add_mod r (2 * N)
        have h2 := Nat.mod_lt r (show 0 < 2 * N by omega)
        simp only [t]; nlinarith
      have hlt' : r + 1 ≤ 4 * N * t := by nlinarith
      have e : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub ht1]; simp
      rw [e]
      have : ((r + 1 : ℕ) : ℝ) ≤ ((4 * N * t : ℕ) : ℝ) := by exact_mod_cast hlt'
      push_cast at this
      linarith
    calc q.Δ hS hTH r ≤ 3 * c₁ * Ssum Ξ N (r / 2) + 6 * q.forget hS hTH (t - 1) := hmain
      _ ≤ 3 * c₁ * (c₀ * (1 + 1 / p) * 2 ^ p * (1 + r : ℝ) ^ (-p)) +
          6 * (2 * Calg * ((4 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p))) := by gcongr
      _ = (3 * c₁ * (c₀ * (1 + 1 / p) * 2 ^ p) + 6 * (2 * Calg) * (4 * N : ℝ) ^ p) *
            (1 + r : ℝ) ^ (-p) := by ring
      _ ≤ _ := by gcongr; linarith
  · push Not at hr
    have h6 := q.Δ_le_six hS hTH r
    have hrr : (1 + r : ℝ) ≤ 1 + 2 * N := by
      have : (r : ℝ) ≤ 2 * N := by exact_mod_cast hr.le
      linarith
    have h1 : (1 + 2 * N : ℝ) ^ (-p) ≤ (1 + r : ℝ) ^ (-p) :=
      rpow_le_rpow_of_nonpos (by positivity) hrr (by linarith)
    have h2 : (1 + 2 * N : ℝ) ^ p * (1 + 2 * N : ℝ) ^ (-p) = 1 := by
      rw [← rpow_add (by positivity)]; simp
    calc q.Δ hS hTH r ≤ 6 := h6
      _ = 6 * ((1 + 2 * N : ℝ) ^ p * (1 + 2 * N : ℝ) ^ (-p)) := by rw [h2, mul_one]
      _ ≤ 6 * ((1 + 2 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p)) := by gcongr
      _ = 6 * (1 + 2 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **Two-body interactions:** `Ξ(x) ≤ N(1+x)^{-(α-1)}` gives `Δ(r) ≤ C (1+r)^{-(α-2)}`. -/
theorem decay_twoBody {α : ℝ} (hα : 2 < α)
    (hΞ : ∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ (α - 2) < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (1 + r : ℝ) ^ (-(α - 2)) :=
  q.decay_alg hS hTH (c₀ := N) (p := α - 2) (by linarith) (by positivity)
    (fun x => le_trans (hΞ x) (by
      rw [show -(α - 2 + 1) = -(α - 1) by ring]; exact min_le_left _ _)) hsmall

/-- **Thm. decayCorr, exponential rate.** If `Ξ(x) = c₀ e^{-νx}`, `2D⁴e^{-νN} ≤ q₀/2` and
`q = q₀ + 2C S_N(m) < 1`, then `Δ(r) ≤ C' e^{-ν' r}` with `ν' = min{ν/2, log(1/q)/(2N)}`. -/
theorem decay_exp {c₀ ν : ℝ} (hν : 0 < ν) (hΞ : ∀ x : ℕ, Ξ x = c₀ * exp (-(ν * x)))
    (hρs : 2 * (Dc K ^ 2) ^ 2 * exp (-(ν * N)) ≤ q.q0 hS hTH / 2) (hq1 : q.qexp hS hTH < 1) :
    ∃ Cst ν' : ℝ, 0 < ν' ∧ ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * exp (-(ν' * r)) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  -- `S_N(k) = e^{-νk} S_N(0)` and `S_N(k+N) = e^{-νN} S_N(k)`
  have hfac : ∀ k, Ssum Ξ N k = exp (-(ν * k)) * Ssum Ξ N 0 := by
    intro k
    unfold Ssum
    rw [← tsum_mul_left]
    congr 1; ext s
    rw [hΞ, hΞ]; push_cast
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  have hρ : ∀ k, Ssum Ξ N (k + N) ≤ exp (-(ν * N)) * Ssum Ξ N k := by
    intro k
    rw [hfac (k + N), hfac k]; push_cast
    rw [← mul_assoc, ← exp_add]; apply le_of_eq; congr 2; ring
  have hf := q.forget_exp hS hTH hρ hρs hq1
  -- rates
  have hq0 : 0 < q.qexp hS hTH := by
    have := (q.q0_bounds hS hTH).1
    have := q.Cexp_pos hS hTH; have := hS.tail.S_nonneg (N - ℓ - 1)
    unfold qexp; positivity
  set lam := -log (q.qexp hS hTH)
  have hlam : 0 < lam := by simp only [lam]; linarith [log_neg hq0 hq1]
  have hpow : ∀ n : ℕ, q.qexp hS hTH ^ n = exp (-(lam * n)) := by
    intro n
    rw [← exp_log (pow_pos hq0 n), log_pow]; simp only [lam]; ring_nf
  set ν' := min (ν / 2) (lam / (2 * N))
  have hν' : 0 < ν' := lt_min (by linarith) (by positivity)
  set c₁ := 32 * K ^ 2 * Dc K ^ 6
  have hS00 := hS.tail.S_nonneg 0
  refine ⟨6 * exp (ν' * (2 * N)) + 3 * c₁ * Ssum Ξ N 0 * exp (ν / 2) +
    6 * (4 * Dc K ^ 2) * exp (2 * lam), ν', hν', fun r => ?_⟩
  have hA : 0 ≤ 6 * exp (ν' * (2 * N)) := by positivity
  have hB : 0 ≤ 3 * c₁ * Ssum Ξ N 0 * exp (ν / 2) := by positivity
  have hC : 0 ≤ 6 * (4 * Dc K ^ 2) * exp (2 * lam) := by positivity
  have he : 0 < exp (-(ν' * r)) := exp_pos _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hr : 2 * N ≤ r
  · have hmain := q.Δ_le_main hS hTH hr
    set t := r / (2 * N)
    have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    -- the `S_N` term
    have hS1 : Ssum Ξ N (r / 2) ≤ Ssum Ξ N 0 * exp (ν / 2) * exp (-(ν' * r)) := by
      rw [hfac]
      have h2 : (r : ℝ) ≤ 2 * (r / 2 : ℕ) + 1 := by
        have : r ≤ 2 * (r / 2) + 1 := by omega
        exact_mod_cast this
      have : exp (-(ν * (r / 2 : ℕ))) ≤ exp (ν / 2) * exp (-(ν' * r)) := by
        rw [← exp_add]; apply exp_le_exp.mpr
        have : ν' ≤ ν / 2 := min_le_left _ _
        nlinarith
      calc exp (-(ν * (r / 2 : ℕ))) * Ssum Ξ N 0 ≤ exp (ν / 2) * exp (-(ν' * r)) * Ssum Ξ N 0 :=
            mul_le_mul_of_nonneg_right this hS00
        _ = _ := by ring
    -- the forgetting term
    have hF : q.forget hS hTH (t - 1) ≤ 4 * Dc K ^ 2 * (exp (2 * lam) * exp (-(ν' * r))) := by
      refine le_trans (hf (t - 1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hpow, ← exp_add]
      apply exp_le_exp.mpr
      have hlt : r < (t + 1) * (2 * N) := by
        have h1 := Nat.div_add_mod r (2 * N)
        have h2 := Nat.mod_lt r (show 0 < 2 * N by omega)
        simp only [t]; nlinarith
      have hlt' : (r : ℝ) < (t + 1) * (2 * N) := by exact_mod_cast hlt
      have e : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub ht1]; simp
      rw [e]
      have hν2 : ν' * (2 * N) ≤ lam := by
        have : ν' ≤ lam / (2 * N) := min_le_right _ _
        rwa [le_div_iff₀ (by positivity)] at this
      -- `ν' r ≤ ν'(t+1)2N ≤ lam(t+1)`
      have : ν' * r ≤ lam * (t + 1) := by
        calc ν' * r ≤ ν' * ((t + 1) * (2 * N)) := by gcongr
          _ = (ν' * (2 * N)) * (t + 1) := by ring
          _ ≤ lam * (t + 1) := by gcongr
      linarith
    calc q.Δ hS hTH r ≤ 3 * c₁ * Ssum Ξ N (r / 2) + 6 * q.forget hS hTH (t - 1) := hmain
      _ ≤ 3 * c₁ * (Ssum Ξ N 0 * exp (ν / 2) * exp (-(ν' * r))) +
          6 * (4 * Dc K ^ 2 * (exp (2 * lam) * exp (-(ν' * r)))) := by gcongr
      _ = (3 * c₁ * Ssum Ξ N 0 * exp (ν / 2) + 6 * (4 * Dc K ^ 2) * exp (2 * lam)) *
            exp (-(ν' * r)) := by ring
      _ ≤ _ := by gcongr; linarith
  · push Not at hr
    have hrr : (r : ℝ) ≤ 2 * N := by exact_mod_cast hr.le
    have h1 : 1 ≤ exp (ν' * (2 * N)) * exp (-(ν' * r)) := by
      rw [← exp_add]; apply one_le_exp; nlinarith
    calc q.Δ hS hTH r ≤ 6 := q.Δ_le_six hS hTH r
      _ ≤ 6 * (exp (ν' * (2 * N)) * exp (-(ν' * r))) := by linarith
      _ = 6 * exp (ν' * (2 * N)) * exp (-(ν' * r)) := by ring
      _ ≤ _ := by gcongr; linarith


/-- **General algebraic interactions** (with the logarithmic Lieb–Robinson correction):
`Ξ(x) ≤ min{N(1+x)^{-(α-1)}, (1+x)^{-(α-2)}} + (log(e+x)/(1+x))^{α-1}` gives
`Δ(r) ≤ C_ε (1+r)^{-(α-2-ε)}` for every `0 < ε < α − 2`. -/
theorem decay_algLog {α ε : ℝ} (_hα : 2 < α) (hε : 0 < ε) (hεα : ε < α - 2)
    (hΞ : ∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))) +
      (log (exp 1 + x) / (1 + x)) ^ (α - 1))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ (α - 2 - ε) < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (1 + r : ℝ) ^ (-(α - 2 - ε)) := by
  set δ := ε / (α - 1)
  have hα1 : 0 < α - 1 := by linarith
  have hδ : 0 < δ := div_pos hε hα1
  set c₀ := (N : ℝ) + (3 ^ δ / δ) ^ (α - 1)
  have hc₀ : 0 ≤ c₀ := by positivity
  apply q.decay_alg hS hTH (c₀ := c₀) (p := α - 2 - ε) (by linarith) hc₀ _ hsmall
  intro x
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hx1' : (0 : ℝ) < 1 + x := by linarith
  have ee : -(α - 2 - ε + 1) = -(α - 1 - ε) := by ring
  rw [ee]
  -- the power part
  have h1 : (N : ℝ) * (1 + x : ℝ) ^ (-(α - 1)) ≤ N * (1 + x : ℝ) ^ (-(α - 1 - ε)) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)
  -- the logarithmic part
  have he : (1 : ℝ) ≤ exp 1 + x := by linarith [add_one_le_exp (1 : ℝ)]
  have he3 : exp 1 + x ≤ 3 * (1 + x) := by linarith [exp_one_lt_d9]
  have hL0 : 0 ≤ log (exp 1 + x) := log_nonneg he
  have hL : log (exp 1 + x) ≤ 3 ^ δ / δ * (1 + x) ^ δ := by
    have := log_le_rpow_div (by linarith : (0:ℝ) ≤ exp 1 + x) hδ
    refine le_trans this ?_
    have : (exp 1 + x) ^ δ ≤ (3 * (1 + x)) ^ δ := rpow_le_rpow (by linarith) he3 hδ.le
    rw [mul_rpow (by norm_num) hx1'.le] at this
    calc (exp 1 + x) ^ δ / δ ≤ 3 ^ δ * (1 + x) ^ δ / δ := by gcongr
      _ = _ := by ring
  have h2 : (log (exp 1 + x) / (1 + x)) ^ (α - 1) ≤ (3 ^ δ / δ) ^ (α - 1) * (1 + x) ^ (-(α - 1 - ε)) := by
    have hq : log (exp 1 + x) / (1 + x) ≤ 3 ^ δ / δ * (1 + x) ^ (δ - 1) := by
      rw [div_le_iff₀ hx1', rpow_sub_one hx1'.ne']
      calc log (exp 1 + x) ≤ 3 ^ δ / δ * (1 + x) ^ δ := hL
        _ = 3 ^ δ / δ * ((1 + x) ^ δ / (1 + x)) * (1 + x) := by field_simp
    have := rpow_le_rpow (div_nonneg hL0 hx1'.le) hq hα1.le
    refine le_trans this (le_of_eq ?_)
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hx1'.le]
    congr 2
    simp only [δ]; field_simp; ring
  calc Ξ x ≤ _ := hΞ x
    _ ≤ N * (1 + x : ℝ) ^ (-(α - 1 - ε)) + (3 ^ δ / δ) ^ (α - 1) * (1 + x) ^ (-(α - 1 - ε)) :=
        add_le_add (le_trans (min_le_left _ _) h1) h2
    _ = c₀ * (1 + x : ℝ) ^ (-(α - 1 - ε)) := by simp only [c₀]; ring

end QBPType

end QTO
