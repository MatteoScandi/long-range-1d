import QTO.DecayRates2

/-!
# The sharp logarithmic rate

For `Ξ(x) ≤ c₀ log^s(e+x) (1+x)^{-(p+1)}` (`s ≥ 0`, `p > 0`) we prove

  `S_N(k) ≤ C log^s(e+k) (1+k)^{-p}`                      (`Ssum_le_logpow`)
  `Δ(r)  ≤ C log^s(e+r) (1+r)^{-p}`                        (`decay_logalg`)

and hence, for the general algebraic Lieb–Robinson profile of the manuscript,
`Δ(r) ≤ C log^{α-1}(e+r) (1+r)^{-(α-2)}` (`decay_algLog_sharp`).

The log-weighted tail sum reduces to the pure-power one by a single inequality:
for `x ≥ k` and `δ > 0`,

  `log(e+x) ≤ (1 + 1/δ) log(e+k) ((1+x)/(1+k))^δ`,

since `(e+x)/(e+k) ≤ (1+x)/(1+k)`, `log y ≤ y^δ/δ` and `log(e+k) ≥ 1`. With `δ s < p`, the extra
factor `(1+x)^{δs}` is absorbed into the power, and the prefactor `(1+k)^{-δs}` restores the
exponent `-p`.
-/

open Set Filter Topology Finset Real

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-- `log(e+x) ≥ 1` for `x ≥ 0`. -/
lemma one_le_log_e_add {x : ℝ} (hx : 0 ≤ x) : 1 ≤ log (exp 1 + x) := by
  have := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ exp 1 + x)
  rwa [log_exp] at this

/-- **Key inequality.** `log(e+x) ≤ (1+1/δ) log(e+k) ((1+x)/(1+k))^δ` for `0 ≤ k ≤ x`. -/
lemma log_e_add_le {k x δ : ℝ} (hk : 0 ≤ k) (hkx : k ≤ x) (hδ : 0 < δ) :
    log (exp 1 + x) ≤ (1 + 1 / δ) * log (exp 1 + k) * ((1 + x) / (1 + k)) ^ δ := by
  have he := exp_pos (1 : ℝ)
  have he1 : 1 < exp (1 : ℝ) := by have := add_one_lt_exp (one_ne_zero (α := ℝ)); linarith
  have hk1 : 0 < 1 + k := by linarith
  have hu1 : 1 ≤ (1 + x) / (1 + k) := by rw [le_div_iff₀ hk1]; linarith
  have hL := one_le_log_e_add hk
  -- `(e+x)/(e+k) ≤ (1+x)/(1+k)`
  have hrat : (exp 1 + x) / (exp 1 + k) ≤ (1 + x) / (1 + k) := by
    rw [div_le_div_iff₀ (by linarith) hk1]; nlinarith
  have h1 : log (exp 1 + x) = log (exp 1 + k) + log ((exp 1 + x) / (exp 1 + k)) := by
    rw [log_div (by linarith) (by linarith)]; ring
  have h2 : log ((exp 1 + x) / (exp 1 + k)) ≤ ((1 + x) / (1 + k)) ^ δ / δ :=
    le_trans (log_le_log (div_pos (by linarith) (by linarith)) hrat)
      (log_le_rpow_div (by linarith) hδ)
  have hu : 1 ≤ ((1 + x) / (1 + k)) ^ δ := one_le_rpow hu1 hδ.le
  rw [h1]
  calc log (exp 1 + k) + log ((exp 1 + x) / (exp 1 + k))
      ≤ log (exp 1 + k) * ((1 + x) / (1 + k)) ^ δ + ((1 + x) / (1 + k)) ^ δ / δ * log (exp 1 + k) := by
        have : log (exp 1 + k) ≤ log (exp 1 + k) * ((1 + x) / (1 + k)) ^ δ := by nlinarith
        have : ((1 + x) / (1 + k)) ^ δ / δ ≤ ((1 + x) / (1 + k)) ^ δ / δ * log (exp 1 + k) := by
          have : 0 ≤ ((1 + x) / (1 + k)) ^ δ / δ := by positivity
          nlinarith
        linarith
    _ = (1 + 1 / δ) * log (exp 1 + k) * ((1 + x) / (1 + k)) ^ δ := by field_simp

/-- **Log-weighted tail sums.** If `0 ≤ Ξ(x) ≤ c₀ log^s(e+x)(1+x)^{-(p+1)}` with `s ≥ 0`, `p > 0`,
then `S_N(k) ≤ c₀ C_{s,p} log^s(e+k)(1+k)^{-p}`, where `δ = p/(2(s+1))`, `p' = p − δs` and
`C_{s,p} = (1+1/δ)^s (1 + 1/p')`. -/
theorem Ssum_le_logpow {Ξ : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (h0 : ∀ x, 0 ≤ Ξ x) {c₀ p s : ℝ}
    (hp : 0 < p) (hs : 0 ≤ s) (hc : 0 ≤ c₀)
    (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * log (exp 1 + x) ^ s * (1 + x : ℝ) ^ (-(p + 1))) (k : ℕ) :
    Ssum Ξ N k ≤ c₀ * ((1 + 1 / (p / (2 * (s + 1)))) ^ s * (1 + 1 / (p - p / (2 * (s + 1)) * s))) *
      (log (exp 1 + k) ^ s * (1 + k : ℝ) ^ (-p)) := by
  set δ := p / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  have hδs : δ * s ≤ p / 2 := by
    simp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set p' := p - δ * s
  have hp' : 0 < p' := by simp only [p']; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1 : (0 : ℝ) < 1 + k := by linarith
  set Lk := log (exp 1 + k)
  have hLk : 1 ≤ Lk := one_le_log_e_add hk0
  set c₁ := c₀ * (1 + 1 / δ) ^ s * Lk ^ s * (1 + k : ℝ) ^ (-(δ * s))
  have hc₁ : 0 ≤ c₁ := by positivity
  -- pointwise bound on the progression's tail
  have hpt : ∀ j : ℕ, Ξ (k + j) ≤ c₁ * (1 + k + j : ℝ) ^ (-(p' + 1)) := by
    intro j
    have hx0 : (0 : ℝ) ≤ (k + j : ℕ) := Nat.cast_nonneg _
    have hx1 : (0 : ℝ) < 1 + (k + j : ℕ) := by linarith
    have hkx : (k : ℝ) ≤ (k + j : ℕ) := by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have hlog := log_e_add_le hk0 hkx hδ
    have hL0 : 0 ≤ log (exp 1 + ((k + j : ℕ) : ℝ)) := by linarith [one_le_log_e_add hx0]
    have hpow : log (exp 1 + ((k + j : ℕ) : ℝ)) ^ s ≤
        (1 + 1 / δ) ^ s * Lk ^ s * ((1 + ((k + j : ℕ) : ℝ)) ^ (δ * s) * (1 + k : ℝ) ^ (-(δ * s))) := by
      refine le_trans (rpow_le_rpow hL0 hlog hs) (le_of_eq ?_)
      rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by linarith),
        div_rpow hx1.le hk1.le, div_rpow (rpow_nonneg hx1.le _) (rpow_nonneg hk1.le _),
        ← rpow_mul hx1.le, ← rpow_mul hk1.le, rpow_neg hk1.le, div_eq_mul_inv]
      rfl
    have e : (1 + ((k + j : ℕ) : ℝ)) ^ (δ * s) * (1 + ((k + j : ℕ) : ℝ)) ^ (-(p + 1)) =
        (1 + k + j : ℝ) ^ (-(p' + 1)) := by
      rw [← rpow_add hx1]; push_cast
      rw [show (1 + ((k : ℝ) + j)) = 1 + k + j by ring,
        show δ * s + -(p + 1) = -(p' + 1) by simp only [p']; ring]
    calc Ξ (k + j) ≤ c₀ * log (exp 1 + ((k + j : ℕ) : ℝ)) ^ s * (1 + ((k + j : ℕ) : ℝ)) ^ (-(p + 1)) :=
          hΞ (k + j)
      _ ≤ c₀ * ((1 + 1 / δ) ^ s * Lk ^ s *
            ((1 + ((k + j : ℕ) : ℝ)) ^ (δ * s) * (1 + k : ℝ) ^ (-(δ * s)))) *
            (1 + ((k + j : ℕ) : ℝ)) ^ (-(p + 1)) := by gcongr
      _ = c₁ * ((1 + ((k + j : ℕ) : ℝ)) ^ (δ * s) * (1 + ((k + j : ℕ) : ℝ)) ^ (-(p + 1))) := by
          simp only [c₁]; ring
      _ = c₁ * (1 + k + j : ℝ) ^ (-(p' + 1)) := by rw [e]
  -- sum along the progression
  set f : ℕ → ℝ := fun j => c₁ * (1 + k + j : ℝ) ^ (-(p' + 1))
  have hf0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg hc₁ (rpow_nonneg (by positivity) _)
  have hfs : ∀ n, ∑ j ∈ range n, f j ≤ c₁ * ((1 + 1 / p') * (1 + k : ℝ) ^ (-p')) := by
    intro n; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_rpow_le hp' k n) hc₁
  have hsf : Summable f := summable_of_sum_range_le hf0 hfs
  have hsΞ : Summable fun j => Ξ (k + j) := hsf.of_nonneg_of_le (fun j => h0 _) hpt
  have hinj : Function.Injective (fun s : ℕ => s * N) := fun a b h =>
    Nat.eq_of_mul_eq_mul_right hN h
  have hsum : Ssum Ξ N k ≤ c₁ * ((1 + 1 / p') * (1 + k : ℝ) ^ (-p')) := by
    unfold Ssum
    calc ∑' t, Ξ (k + t * N) ≤ ∑' j, Ξ (k + j) :=
          (hsΞ.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ => h0 _) (fun _ => le_rfl) hsΞ
      _ ≤ ∑' j, f j := hsΞ.tsum_le_tsum hpt hsf
      _ ≤ _ := Real.tsum_le_of_sum_range_le hf0 hfs
  refine le_trans hsum (le_of_eq ?_)
  have e2 : (1 + k : ℝ) ^ (-(δ * s)) * (1 + k : ℝ) ^ (-p') = (1 + k : ℝ) ^ (-p) := by
    rw [← rpow_add hk1]; congr 1; simp only [p']; ring
  simp only [c₁]
  calc c₀ * (1 + 1 / δ) ^ s * Lk ^ s * (1 + k : ℝ) ^ (-(δ * s)) * ((1 + 1 / p') * (1 + k : ℝ) ^ (-p'))
      = c₀ * ((1 + 1 / δ) ^ s * (1 + 1 / p')) *
          (Lk ^ s * ((1 + k : ℝ) ^ (-(δ * s)) * (1 + k : ℝ) ^ (-p'))) := by ring
    _ = _ := by rw [e2]

/-! ### The profile `g(n) = log^s(e+n)(1+n)^{-p}` -/

lemma log_profile_mono {s : ℝ} (hs : 0 ≤ s) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    log (exp 1 + x) ^ s ≤ log (exp 1 + y) ^ s :=
  rpow_le_rpow (by linarith [one_le_log_e_add hx])
    (log_le_log (by linarith [exp_pos (1 : ℝ)]) (by linarith)) hs

lemma log_profile_pos (s : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 < log (exp 1 + x) ^ s :=
  rpow_pos_of_pos (by linarith [one_le_log_e_add hx]) _

lemma one_le_log_profile {s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ log (exp 1 + x) ^ s :=
  one_le_rpow (one_le_log_e_add hx) hs

/-- `log(e + aN) ≤ (1 + log N) log(e + a)` for `N ≥ 1`. -/
lemma log_e_add_mul_le {a : ℝ} (ha : 0 ≤ a) {N : ℝ} (hN : 1 ≤ N) :
    log (exp 1 + a * N) ≤ (1 + log N) * log (exp 1 + a) := by
  have he := exp_pos (1 : ℝ)
  have h1 : exp 1 + a * N ≤ N * (exp 1 + a) := by nlinarith
  have hL := one_le_log_e_add ha
  have hlN : 0 ≤ log N := log_nonneg hN
  calc log (exp 1 + a * N) ≤ log (N * (exp 1 + a)) := log_le_log (by positivity) h1
    _ = log N + log (exp 1 + a) := log_mul (by linarith) (by linarith)
    _ ≤ log N * log (exp 1 + a) + log (exp 1 + a) := by nlinarith
    _ = (1 + log N) * log (exp 1 + a) := by ring

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- **Thm. decayCorr, logarithmic algebraic rate.** If
`Ξ(x) ≤ c₀ log^s(e+x)(1+x)^{-(p+1)}` (`s ≥ 0`, `p > 0`) and `q₀ + 2γ(m) 2^p < 1`, then
`Δ(r) ≤ C log^s(e+r) (1+r)^{-p}`. -/
theorem decay_logalg {c₀ p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hc : 0 ≤ c₀)
    (hΞ : ∀ x : ℕ, Ξ x ≤ c₀ * log (exp 1 + x) ^ s * (1 + x : ℝ) ^ (-(p + 1)))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ, q.Δ hS hTH r ≤ Cst * (log (exp 1 + r) ^ s * (1 + r : ℝ) ^ (-p)) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set L : ℝ → ℝ := fun x => log (exp 1 + x) ^ s
  set g : ℕ → ℝ := fun n => L n * (1 + n : ℝ) ^ (-p)
  have hgpos : ∀ n, 0 < g n := fun n =>
    mul_pos (log_profile_pos s (Nat.cast_nonneg n)) (pow_profile_pos n)
  -- doubling and ratio
  have hdbl : ∀ n, g (n / 2) ≤ 2 ^ p * g n := by
    intro n
    have h1 : L (n / 2 : ℕ) ≤ L n :=
      log_profile_mono hs (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self n 2)
    have h2 := pow_profile_dbl hp n
    have hL0 := log_profile_pos s (Nat.cast_nonneg (n / 2))
    calc g (n / 2) = L (n / 2 : ℕ) * (1 + (n / 2 : ℕ) : ℝ) ^ (-p) := rfl
      _ ≤ L n * (2 ^ p * (1 + n : ℝ) ^ (-p)) :=
          mul_le_mul h1 h2 (pow_profile_pos _).le (log_profile_pos s (Nat.cast_nonneg n)).le
      _ = 2 ^ p * g n := by simp only [g]; ring
  set θ := (q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p + 1) / 2
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have hθ : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ p < θ := by
    simp only [θ]; linarith
  have hθ0 : 0 ≤ θ := by
    have := (q.q0_bounds hS hTH).1; have := (q.hTilt hS hTH).gam_nonneg hS (N - ℓ - 1)
    have : (0 : ℝ) ≤ 2 ^ p := by positivity
    simp only [θ]; nlinarith
  obtain ⟨n₁, hn₁⟩ := pow_profile_ratio hp hθ1
  have hratio : ∀ n, n₁ ≤ n → θ * g n ≤ g (n + 1) := by
    intro n hn
    have h1 : L n ≤ L (n + 1 : ℕ) := log_profile_mono hs (Nat.cast_nonneg _) (by push_cast; linarith)
    have hL0 := log_profile_pos s (Nat.cast_nonneg n)
    calc θ * g n = L n * (θ * (1 + n : ℝ) ^ (-p)) := by simp only [g]; ring
      _ ≤ L (n + 1 : ℕ) * (1 + (n + 1 : ℕ) : ℝ) ^ (-p) :=
          mul_le_mul h1 (hn₁ n hn) (mul_nonneg hθ0 (pow_profile_pos n).le)
            (log_profile_pos s (Nat.cast_nonneg _)).le
      _ = g (n + 1) := rfl
  -- domination of the tails
  set cT := c₀ * ((1 + 1 / (p / (2 * (s + 1)))) ^ s * (1 + 1 / (p - p / (2 * (s + 1)) * s)))
  have hcT : 0 ≤ cT := by
    have hδ : 0 < p / (2 * (s + 1)) := by positivity
    have hδs : p / (2 * (s + 1)) * s ≤ p / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : 0 < p - p / (2 * (s + 1)) * s := by linarith
    positivity
  have hSb := Ssum_le_logpow hN hS.tail.nonneg hp hs hc hΞ
  set cS := cT * ((1 + log N) ^ s * 2 ^ p)
  have hcS : 0 ≤ cS := by have := log_nonneg hN1; positivity
  have hdom : ∀ n, Ssum Ξ N ((n - n / 2) * N) ≤ cS * g n := by
    intro n
    refine le_trans (hSb _) ?_
    set a : ℕ := n - n / 2
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have han : (a : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (n / 2)
    -- the logarithm
    have hlog : L ((a * N : ℕ) : ℝ) ≤ (1 + log N) ^ s * L n := by
      have h1 := log_e_add_mul_le ha0 hN1
      have h2 : log (exp 1 + ((a * N : ℕ) : ℝ)) ≤ (1 + log N) * log (exp 1 + n) := by
        push_cast
        refine le_trans h1 (mul_le_mul_of_nonneg_left
          (log_le_log (by linarith [exp_pos (1 : ℝ)]) (by linarith)) (by linarith [log_nonneg hN1]))
      have := rpow_le_rpow (by linarith [one_le_log_e_add (Nat.cast_nonneg (a * N) : (0:ℝ) ≤ _)])
        h2 hs
      rwa [mul_rpow (by linarith [log_nonneg hN1]) (by linarith [one_le_log_e_add (Nat.cast_nonneg n : (0:ℝ) ≤ n)])] at this
    -- the power
    have hpow : (1 + ((a * N : ℕ) : ℝ)) ^ (-p) ≤ 2 ^ p * (1 + n : ℝ) ^ (-p) := by
      apply pow_profile_shift hp (by positivity) (by positivity)
      have h1 : n ≤ 2 * (a * N) := by
        have : a ≤ a * N := Nat.le_mul_of_pos_right _ hN
        have ha : a = n - n / 2 := rfl
        omega
      have : (n : ℝ) ≤ 2 * ((a * N : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hL0 := log_profile_pos s (Nat.cast_nonneg (a * N))
    calc cT * (L ((a * N : ℕ) : ℝ) * (1 + ((a * N : ℕ) : ℝ)) ^ (-p))
        ≤ cT * (((1 + log N) ^ s * L n) * (2 ^ p * (1 + n : ℝ) ^ (-p))) := by
          apply mul_le_mul_of_nonneg_left _ hcT
          exact mul_le_mul hlog hpow (pow_profile_pos _).le
            (by have := log_nonneg hN1; have := log_profile_pos s (Nat.cast_nonneg n); positivity)
      _ = cS * g n := by simp only [cS, g]; ring
  obtain ⟨Calg, hCalg, hf⟩ := q.forget_alg hS hTH g n₁ hgpos hdbl hratio hθ hcS hdom
  set c₁ := 32 * K ^ 2 * Dc K ^ 6
  have hc₁ : 0 ≤ c₁ := by positivity
  refine ⟨6 * (1 + 2 * N : ℝ) ^ p + 3 * c₁ * (cT * 2 ^ p) + 6 * (2 * Calg) * (4 * N : ℝ) ^ p,
    fun r => ?_⟩
  have hLr := one_le_log_profile hs (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  have hgr : 0 < (1 + r : ℝ) ^ (-p) := pow_profile_pos r
  have hA : 0 ≤ 6 * (1 + 2 * N : ℝ) ^ p := by positivity
  have hB : 0 ≤ 3 * c₁ * (cT * 2 ^ p) := by positivity
  have hC : 0 ≤ 6 * (2 * Calg) * (4 * N : ℝ) ^ p := by positivity
  have hG : 0 < L r * (1 + r : ℝ) ^ (-p) := mul_pos (by linarith) hgr
  by_cases hr : 2 * N ≤ r
  · have hmain := q.Δ_le_main hS hTH hr
    set t := r / (2 * N)
    have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    -- the `S_N` term
    have hS1 : Ssum Ξ N (r / 2) ≤ cT * 2 ^ p * (L r * (1 + r : ℝ) ^ (-p)) := by
      refine le_trans (hSb _) ?_
      have h1 : L (r / 2 : ℕ) ≤ L r :=
        log_profile_mono hs (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self r 2)
      have h2 := pow_profile_dbl hp r
      calc cT * (L (r / 2 : ℕ) * (1 + (r / 2 : ℕ) : ℝ) ^ (-p))
          ≤ cT * (L r * (2 ^ p * (1 + r : ℝ) ^ (-p))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (pow_profile_pos _).le (by linarith)) hcT
        _ = _ := by ring
    -- the forgetting term
    have hF : q.forget hS hTH (t - 1) ≤
        2 * Calg * ((4 * N : ℝ) ^ p * (L r * (1 + r : ℝ) ^ (-p))) := by
      refine le_trans (hf (t - 1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hlt : r < (t + 1) * (2 * N) := by
        have h1 := Nat.div_add_mod r (2 * N)
        have h2 := Nat.mod_lt r (show 0 < 2 * N by omega)
        simp only [t]; nlinarith
      have hlt' : r + 1 ≤ 4 * N * t := by nlinarith
      have htr : t - 1 ≤ r := by
        have : t ≤ r := Nat.div_le_self r (2 * N)
        omega
      have hL1 : L ((t - 1 : ℕ) : ℝ) ≤ L r :=
        log_profile_mono hs (Nat.cast_nonneg _) (by exact_mod_cast htr)
      have hP : (1 + ((t - 1 : ℕ) : ℝ)) ^ (-p) ≤ (4 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p) := by
        apply pow_profile_shiftL hp (by positivity) (by positivity) (by positivity)
        have e : ((t - 1 : ℕ) : ℝ) = t - 1 := by rw [Nat.cast_sub ht1]; simp
        rw [e]
        have : ((r + 1 : ℕ) : ℝ) ≤ ((4 * N * t : ℕ) : ℝ) := by exact_mod_cast hlt'
        push_cast at this
        linarith
      calc g (t - 1) = L ((t - 1 : ℕ) : ℝ) * (1 + ((t - 1 : ℕ) : ℝ)) ^ (-p) := rfl
        _ ≤ L r * ((4 * N : ℝ) ^ p * (1 + r : ℝ) ^ (-p)) :=
            mul_le_mul hL1 hP (pow_profile_pos _).le (by linarith)
        _ = _ := by ring
    calc q.Δ hS hTH r ≤ 3 * c₁ * Ssum Ξ N (r / 2) + 6 * q.forget hS hTH (t - 1) := hmain
      _ ≤ 3 * c₁ * (cT * 2 ^ p * (L r * (1 + r : ℝ) ^ (-p))) +
          6 * (2 * Calg * ((4 * N : ℝ) ^ p * (L r * (1 + r : ℝ) ^ (-p)))) := by gcongr
      _ = (3 * c₁ * (cT * 2 ^ p) + 6 * (2 * Calg) * (4 * N : ℝ) ^ p) *
            (L r * (1 + r : ℝ) ^ (-p)) := by ring
      _ ≤ _ := by gcongr; linarith
  · push Not at hr
    have hrr : (1 + r : ℝ) ≤ 1 + 2 * N := by
      have : (r : ℝ) ≤ 2 * N := by exact_mod_cast hr.le
      linarith
    have h1 : (1 + 2 * N : ℝ) ^ (-p) ≤ (1 + r : ℝ) ^ (-p) :=
      rpow_le_rpow_of_nonpos (by positivity) hrr (by linarith)
    have h2 : (1 + 2 * N : ℝ) ^ p * (1 + 2 * N : ℝ) ^ (-p) = 1 := by
      rw [← rpow_add (by positivity)]; simp
    calc q.Δ hS hTH r ≤ 6 := q.Δ_le_six hS hTH r
      _ = 6 * ((1 + 2 * N : ℝ) ^ p * (1 + 2 * N : ℝ) ^ (-p)) := by rw [h2, mul_one]
      _ ≤ 6 * ((1 + 2 * N : ℝ) ^ p * (L r * (1 + r : ℝ) ^ (-p))) := by
          gcongr
          calc (1 + 2 * N : ℝ) ^ (-p) ≤ (1 + r : ℝ) ^ (-p) := h1
            _ ≤ L r * (1 + r : ℝ) ^ (-p) := le_mul_of_one_le_left hgr.le hLr
      _ = 6 * (1 + 2 * N : ℝ) ^ p * (L r * (1 + r : ℝ) ^ (-p)) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **General algebraic interactions, sharp rate.** For the Lieb–Robinson profile of the
manuscript, `Ξ(x) ≤ min{N(1+x)^{-(α-1)}, (1+x)^{-(α-2)}} + (log(e+x)/(1+x))^{α-1}` with `α > 2`,
`Δ(r) ≤ C log^{α-1}(e+r) (1+r)^{-(α-2)}`. -/
theorem decay_algLog_sharp {α : ℝ} (hα : 2 < α)
    (hΞ : ∀ x : ℕ, Ξ x ≤ min (N * (1 + x : ℝ) ^ (-(α - 1))) ((1 + x : ℝ) ^ (-(α - 2))) +
      (log (exp 1 + x) / (1 + x)) ^ (α - 1))
    (hsmall : q.q0 hS hTH + 2 * (q.hTilt hS hTH).gam (N - ℓ - 1) * 2 ^ (α - 2) < 1) :
    ∃ Cst : ℝ, ∀ r : ℕ,
      q.Δ hS hTH r ≤ Cst * (log (exp 1 + r) ^ (α - 1) * (1 + r : ℝ) ^ (-(α - 2))) := by
  have hα1 : 0 ≤ α - 1 := by linarith
  apply q.decay_logalg hS hTH (c₀ := N + 1) (p := α - 2) (s := α - 1) (by linarith) hα1
    (by positivity) _ hsmall
  intro x
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx1 : (0 : ℝ) < 1 + x := by linarith
  have hL : 1 ≤ log (exp 1 + x) ^ (α - 1) := one_le_log_profile hα1 hx0
  have ee : -(α - 2 + 1) = -(α - 1) := by ring
  rw [ee]
  have hP : 0 ≤ (1 + x : ℝ) ^ (-(α - 1)) := rpow_nonneg hx1.le _
  have h1 : (N : ℝ) * (1 + x : ℝ) ^ (-(α - 1)) ≤
      N * log (exp 1 + x) ^ (α - 1) * (1 + x : ℝ) ^ (-(α - 1)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hP hL) (by positivity)
  have h2 : (log (exp 1 + x) / (1 + x)) ^ (α - 1) =
      log (exp 1 + x) ^ (α - 1) * (1 + x : ℝ) ^ (-(α - 1)) := by
    rw [div_rpow (by linarith [one_le_log_e_add hx0]) hx1.le, rpow_neg hx1.le, div_eq_mul_inv]
  calc Ξ x ≤ _ := hΞ x
    _ ≤ N * log (exp 1 + x) ^ (α - 1) * (1 + x : ℝ) ^ (-(α - 1)) +
        log (exp 1 + x) ^ (α - 1) * (1 + x : ℝ) ^ (-(α - 1)) :=
        add_le_add (le_trans (min_le_left _ _) h1) (le_of_eq h2)
    _ = (N + 1) * log (exp 1 + x) ^ (α - 1) * (1 + x : ℝ) ^ (-(α - 1)) := by ring

end QBPType

end QTO
