import TwoBody.Kernel

/-!
# The reproducibility estimate

For the weights `ω(a,b,m) = (1+m) Fd(min(|a-y|,|b-y|) - n_m)`, the long-range pieces satisfy
`∑_{(i,m) meeting Λ2(a,b,n_{m_X})} ‖Φ i‖ cw_m ω(p_i,q_i,m) ≤ (κ/2) ω(a,b,m_X)`,
with `κ/2 = 10 L₀ Λ₀ Q_c ∑_m cw_m (1+m)^{α+3}` and `Λ₀ = J ⌊χ⌋^{1-α}`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale)

namespace Scale

def k0 : ℕ := ⌊P.χ⌋₊

lemma one_le_k0 : 1 ≤ P.k0 := by
  unfold k0; exact Nat.le_floor (by simpa using P.one_le_χ)

lemma k0_le_χ : (P.k0 : ℝ) ≤ P.χ := Nat.floor_le P.χ_pos.le

lemma k0_le_L0 : (P.k0 : ℝ) ≤ P.L0 := le_trans P.k0_le_χ P.χ_le_L0

def Λ0 : ℝ := P.J * (P.k0 : ℝ) ^ (1 - P.α)

lemma Λ0_nonneg : 0 ≤ P.Λ0 := by unfold Λ0; have := P.hJ; positivity

def lam : ℝ := 2 * P.Λ0 / (P.α - 1)

lemma lam_nonneg : 0 ≤ P.lam := by
  unfold lam
  have := P.Λ0_nonneg
  have : 0 < P.α - 1 := by linarith [P.hα]
  positivity

lemma L0_pow_le : P.J * P.L0 ^ (1 - P.α) ≤ P.Λ0 := by
  unfold Λ0
  have := P.hJ
  apply mul_le_mul_of_nonneg_left _ this
  apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast P.one_le_k0) P.k0_le_L0
  linarith [P.hα]

def rho (m : ℕ) : ℝ := P.n m / P.L0

lemma rho_nonneg (m : ℕ) : 0 ≤ P.rho m := by unfold rho; have := P.L0_pos; positivity

lemma rho_le (m : ℕ) : P.rho m ≤ 1 + 2 * m := by
  unfold rho n
  have hL := P.L0_pos
  rw [div_le_iff₀ hL]
  have h1 : (P.Nχ : ℝ) ≤ 2 * P.L0 := by
    have := Nat.ceil_lt_add_one P.χ_pos.le
    unfold Nχ
    have := P.χ_le_L0; have := P.one_le_L0
    linarith
  push_cast
  have : (m : ℝ) * P.Nχ ≤ m * (2 * P.L0) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
  unfold L0 at *
  nlinarith

/-- The polynomial in `ρ` appearing in the per-site estimate. -/
def Qρ (ρ : ℝ) : ℝ :=
  2 / (P.α - 1) * (1 + 4 * ρ) ^ P.α + 2 / (P.α - 1) * (2 + ρ) ^ P.α +
    2 / (P.α - 1) * (2 ^ P.α * (1 + 6 * ρ) ^ P.α) +
      2 * 2 ^ P.α * (1 + 2 * ρ) ^ P.α * (ρ + 2 + 1 / (P.α - 1))

def Qc : ℝ :=
  12 ^ P.α * ((2 + 2 ^ P.α) * (2 / (P.α - 1)) + 2 * 2 ^ P.α * (3 + 1 / (P.α - 1)))

lemma Qρ_le (m : ℕ) : P.Qρ (P.rho m) ≤ P.Qc * (1 + m) ^ (P.α + 1) := by
  have hα1 : 0 < P.α - 1 := by linarith [P.hα]
  have hα0 : 0 ≤ P.α := by linarith [P.hα]
  have hρ0 := P.rho_nonneg m
  have hρ := P.rho_le m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set X : ℝ := 12 * (1 + m)
  have hX : ∀ c : ℝ, 0 ≤ c → c ≤ X → c ^ P.α ≤ 12 ^ P.α * (1 + m) ^ P.α := by
    intro c hc hcX
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow hc hcX hα0
  have e1 := hX (1 + 4 * P.rho m) (by positivity) (by simp only [X]; linarith)
  have e2 := hX (2 + P.rho m) (by positivity) (by simp only [X]; linarith)
  have e3 := hX (1 + 6 * P.rho m) (by positivity) (by simp only [X]; linarith)
  have e4 := hX (1 + 2 * P.rho m) (by positivity) (by simp only [X]; linarith)
  have e5 : P.rho m + 2 + 1 / (P.α - 1) ≤ (3 + 1 / (P.α - 1)) * (1 + m) := by
    have : 0 ≤ 1 / (P.α - 1) := by positivity
    nlinarith
  have hpow : (1 + (m : ℝ)) ^ (P.α + 1) = (1 + m) ^ P.α * (1 + m) := by
    rw [rpow_add (by positivity), rpow_one]
  have hm1 : (1 : ℝ) ≤ 1 + m := by linarith
  have hmα : 1 ≤ (1 + (m : ℝ)) ^ P.α := Real.one_le_rpow hm1 hα0
  unfold Qρ Qc
  rw [hpow]
  set A := (1 + (m : ℝ)) ^ P.α
  set c2 := 2 / (P.α - 1)
  have hc2 : 0 ≤ c2 := by positivity
  have h2α : 0 ≤ (2 : ℝ) ^ P.α := by positivity
  have h12 : 0 ≤ (12 : ℝ) ^ P.α := by positivity
  have t1 : c2 * (1 + 4 * P.rho m) ^ P.α ≤ c2 * (12 ^ P.α * A) * (1 + m) := by
    calc c2 * (1 + 4 * P.rho m) ^ P.α ≤ c2 * (12 ^ P.α * A) := by gcongr
      _ ≤ c2 * (12 ^ P.α * A) * (1 + m) := by
          have : 0 ≤ c2 * (12 ^ P.α * A) := by positivity
          nlinarith
  have t2 : c2 * (2 + P.rho m) ^ P.α ≤ c2 * (12 ^ P.α * A) * (1 + m) := by
    calc c2 * (2 + P.rho m) ^ P.α ≤ c2 * (12 ^ P.α * A) := by gcongr
      _ ≤ c2 * (12 ^ P.α * A) * (1 + m) := by
          have : 0 ≤ c2 * (12 ^ P.α * A) := by positivity
          nlinarith
  have t3 : c2 * (2 ^ P.α * (1 + 6 * P.rho m) ^ P.α) ≤
      c2 * 2 ^ P.α * (12 ^ P.α * A) * (1 + m) := by
    calc c2 * (2 ^ P.α * (1 + 6 * P.rho m) ^ P.α) ≤ c2 * (2 ^ P.α * (12 ^ P.α * A)) := by
          gcongr
      _ ≤ c2 * 2 ^ P.α * (12 ^ P.α * A) * (1 + m) := by
          have : 0 ≤ c2 * (2 ^ P.α * (12 ^ P.α * A)) := by positivity
          nlinarith
  have t4 : 2 * 2 ^ P.α * (1 + 2 * P.rho m) ^ P.α * (P.rho m + 2 + 1 / (P.α - 1)) ≤
      2 * 2 ^ P.α * (12 ^ P.α * A) * ((3 + 1 / (P.α - 1)) * (1 + m)) := by
    have : 0 ≤ P.rho m + 2 + 1 / (P.α - 1) := by positivity
    gcongr
  nlinarith

end Scale

namespace Model

/-- Long terms. -/
def long (i : M.ι) : Prop := P.χ < M.len i

lemma long_pos {i : M.ι} (h : M.long P i) : 0 < M.len i := lt_trans P.χ_pos h

variable (y : ℤ)

end Model

namespace Scale

variable (y : ℤ)

def δ (a b : ℤ) (m : ℕ) : ℝ := min |(a : ℝ) - y| |(b : ℝ) - y| - P.n m

def ω (a b : ℤ) (m : ℕ) : ℝ := (1 + m) * P.Fd (P.δ y a b m)

lemma ω_nonneg (a b : ℤ) (m : ℕ) : 0 ≤ P.ω y a b m := by
  unfold ω; have := P.Fd_nonneg (P.δ y a b m); positivity

/-- `ω(p,q,m) ≤ (1+m)(G(e) + G(e'))` for `{e, e'} = {p, q}`. -/
lemma ω_le (a b : ℤ) (m : ℕ) :
    P.ω y a b m ≤ (1 + m) * (P.Fd (|(a : ℝ) - y| - P.n m) + P.Fd (|(b : ℝ) - y| - P.n m)) := by
  unfold ω δ
  gcongr
  rcases min_choice |(a : ℝ) - y| |(b : ℝ) - y| with h | h
  · rw [h]; have := P.Fd_nonneg (|(b : ℝ) - y| - P.n m); linarith
  · rw [h]; have := P.Fd_nonneg (|(a : ℝ) - y| - P.n m); linarith

lemma ω_symm (a b : ℤ) (m : ℕ) : P.ω y a b m = P.ω y b a m := by
  unfold ω δ; rw [min_comm]

end Scale

namespace Model

variable (y : ℤ)

/-- The sum of `J |e - w|^{-α}` over the far endpoints of long terms through `e`. -/
lemma tailT (hJ : M.PairBound P.α P.J) (e : ℤ) (T : Finset ℤ)
    (hT : ∀ w ∈ T, P.k0 < nd e w) :
    ∑ w ∈ T, P.J * |(e : ℝ) - w| ^ (-P.α) ≤ P.lam := by
  have hα1 : 1 < P.α := by linarith [P.hα]
  calc ∑ w ∈ T, P.J * |(e : ℝ) - w| ^ (-P.α)
      = P.J * ∑ w ∈ T, (fun n : ℕ => if P.k0 < n then (n : ℝ) ^ (-P.α) else 0) (nd e w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        simp only [hT w hw, ↓reduceIte, nd_cast, abs_sub_comm]
    _ ≤ P.J * (2 * ((P.k0 : ℝ) ^ (1 - P.α) / (P.α - 1))) := by
        have := P.hJ
        gcongr
        exact sum_sites_le _ _ (fun s => nat_tail hα1 P.k0 P.one_le_k0 s) e T
    _ = P.lam := by unfold Scale.lam Scale.Λ0; ring

/-- The image of the far endpoints. -/
def farSet (e : ℤ) : Finset ℤ :=
  (univ.filter (fun i => e ∈ M.S i ∧ M.long P i)).image (fun i => M.other i e)

lemma farSet_nd (e : ℤ) : ∀ w ∈ M.farSet P e, P.k0 < nd e w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  have hi' := (Finset.mem_filter.mp hi).2
  have h := hi'.2
  unfold long at h
  rw [M.len_eq_other hi'.1, ← nd_cast] at h
  have hsym : nd (M.other i e) e = nd e (M.other i e) := by unfold nd; omega
  rw [hsym] at h
  have : (P.k0 : ℝ) < nd e (M.other i e) := lt_of_le_of_lt P.k0_le_χ h
  exact_mod_cast this

lemma lam_site (hJ : M.PairBound P.α P.J) (e : ℤ) :
    ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i), ‖M.Φ i‖ ≤ P.lam := by
  have hreg := M.regroup hJ e (M.long P) (fun i h => M.long_pos P h) (fun _ => 1)
    (fun _ => zero_le_one)
  simp only [mul_one] at hreg
  exact le_trans hreg (M.tailT P hJ e _ (M.farSet_nd P e))

/-- **Convolution bound.** -/
lemma conv_le (hJ : M.PairBound P.α P.J) (e : ℤ) (m : ℕ) :
    ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i),
        ‖M.Φ i‖ * P.Fd (|((M.other i e : ℤ) : ℝ) - y| - P.n m) ≤
      (if |(e : ℝ) - y| ≤ 2 * P.L0 then P.lam
        else P.lam * P.Fd (|(e : ℝ) - y| / 2 - P.n m) +
          P.J * (2 / |(e : ℝ) - y|) ^ P.α * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1)))) := by
  have hreg := M.regroup hJ e (M.long P) (fun i h => M.long_pos P h)
    (fun w => P.Fd (|(w : ℝ) - y| - P.n m)) (fun w => P.Fd_nonneg _)
  refine le_trans hreg ?_
  change ∑ w ∈ M.farSet P e, _ ≤ _
  set T := M.farSet P e
  have hTnd := M.farSet_nd P e
  have hJ0 := P.hJ
  have hα0 : 0 ≤ P.α := by linarith [P.hα]
  split_ifs with hd
  · calc ∑ w ∈ T, P.J * |(e : ℝ) - w| ^ (-P.α) * P.Fd (|(w : ℝ) - y| - P.n m)
        ≤ ∑ w ∈ T, P.J * |(e : ℝ) - w| ^ (-P.α) := by
          apply Finset.sum_le_sum
          intro w _
          have : 0 ≤ P.J * |(e : ℝ) - w| ^ (-P.α) := by positivity
          have := P.Fd_le_one (|(w : ℝ) - y| - P.n m)
          nlinarith
      _ ≤ P.lam := M.tailT P hJ e T hTnd
  · push Not at hd
    set d := |(e : ℝ) - y|
    have hd0 : 0 < d := by have := P.L0_pos; linarith
    rw [← Finset.sum_filter_add_sum_filter_not T (fun w : ℤ => d / 2 ≤ |((w : ℤ) : ℝ) - y|)]
    have h1 : ∑ w ∈ T.filter (fun w : ℤ => d / 2 ≤ |((w : ℤ) : ℝ) - y|),
        P.J * |(e : ℝ) - w| ^ (-P.α) * P.Fd (|(w : ℝ) - y| - P.n m) ≤
          P.lam * P.Fd (d / 2 - P.n m) := by
      calc _ ≤ ∑ w ∈ T.filter (fun w : ℤ => d / 2 ≤ |((w : ℤ) : ℝ) - y|),
            P.J * |(e : ℝ) - w| ^ (-P.α) * P.Fd (d / 2 - P.n m) := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [Finset.mem_filter] at hw
            have : 0 ≤ P.J * |(e : ℝ) - w| ^ (-P.α) := by positivity
            gcongr
            exact P.Fd_anti (by linarith [hw.2])
        _ = (∑ w ∈ T.filter (fun w : ℤ => d / 2 ≤ |((w : ℤ) : ℝ) - y|),
            P.J * |(e : ℝ) - w| ^ (-P.α)) * P.Fd (d / 2 - P.n m) := by rw [Finset.sum_mul]
        _ ≤ P.lam * P.Fd (d / 2 - P.n m) := by
            gcongr
            · exact P.Fd_nonneg _
            · exact M.tailT P hJ e _ (fun w hw => hTnd w (Finset.mem_filter.mp hw).1)
    have h2 : ∑ w ∈ T.filter (fun w : ℤ => ¬ d / 2 ≤ |((w : ℤ) : ℝ) - y|),
        P.J * |(e : ℝ) - w| ^ (-P.α) * P.Fd (|(w : ℝ) - y| - P.n m) ≤
          P.J * (2 / d) ^ P.α * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1))) := by
      calc _ ≤ ∑ w ∈ T.filter (fun w : ℤ => ¬ d / 2 ≤ |((w : ℤ) : ℝ) - y|),
            P.J * (2 / d) ^ P.α * P.Fd (|(w : ℝ) - y| - P.n m) := by
            apply Finset.sum_le_sum
            intro w hw
            simp only [Finset.mem_filter, not_le] at hw
            have hew : d / 2 < |(e : ℝ) - w| := by
              have : d ≤ |(e : ℝ) - w| + |(w : ℝ) - y| := by
                have heq : (e : ℝ) - y = ((e : ℝ) - w) + ((w : ℝ) - y) := by ring
                rw [show d = |(e : ℝ) - y| from rfl, heq]
                exact abs_add_le _ _
              linarith [hw.2]
            have hpos : 0 < |(e : ℝ) - w| := by linarith
            have : |(e : ℝ) - w| ^ (-P.α) ≤ (2 / d) ^ P.α := by
              rw [rpow_neg hpos.le, ← inv_rpow hpos.le]
              apply rpow_le_rpow (by positivity) _ hα0
              rw [inv_le_comm₀ hpos (by positivity), inv_div]; linarith
            have := P.Fd_nonneg (|(w : ℝ) - y| - P.n m)
            gcongr
        _ = P.J * (2 / d) ^ P.α * ∑ w ∈ T.filter (fun w : ℤ => ¬ d / 2 ≤ |((w : ℤ) : ℝ) - y|),
            P.Fd (|(w : ℝ) - y| - P.n m) := by rw [Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact P.sum_Fd_sites y (P.n m) _
    linarith

/-- **Per-site estimate.** If `e` is within `n_m + n_X` of a centre `c` whose distance to `y`,
reduced by `n_X`, is `≥ δX`, then `λ G(e) + Conv(e) ≤ Λ₀ Q(ρ_m) Fd(δX)`. -/
lemma per_site (hJ : M.PairBound P.α P.J) (e c : ℤ) (m mX : ℕ) (δX : ℝ)
    (hδX : δX ≤ |(c : ℝ) - y| - P.n mX) (hec : |(e : ℝ) - c| ≤ P.n m + P.n mX) :
    P.lam * P.Fd (|(e : ℝ) - y| - P.n m) +
      ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i),
        ‖M.Φ i‖ * P.Fd (|((M.other i e : ℤ) : ℝ) - y| - P.n m) ≤
      P.Λ0 * P.Qρ (P.rho m) * P.Fd δX := by
  have hα1 : 0 < P.α - 1 := by linarith [P.hα]
  have hα0 : 0 ≤ P.α := by linarith [P.hα]
  have hL := P.L0_pos
  set d := |(e : ℝ) - y|
  set ρ := P.rho m
  have hρ0 : 0 ≤ ρ := P.rho_nonneg m
  have hnm : (P.n m : ℝ) = ρ * P.L0 := by simp only [ρ, Scale.rho]; field_simp
  have hFδ := P.Fd_nonneg δX
  have hΛ0 := P.Λ0_nonneg
  have hlam : P.lam = 2 * P.Λ0 / (P.α - 1) := rfl
  -- distance relation
  have hdδ : δX - P.n m ≤ d := by
    have : |(c : ℝ) - y| ≤ |(e : ℝ) - c| + d := by
      calc |(c : ℝ) - y| = |((e : ℝ) - y) - ((e : ℝ) - c)| := by ring_nf
        _ ≤ |(e : ℝ) - y| + |(e : ℝ) - c| := abs_sub _ _
        _ = _ := by ring
    linarith
  -- G(e)
  have hG : P.Fd (d - P.n m) ≤ (1 + 4 * ρ) ^ P.α * P.Fd δX := by
    calc P.Fd (d - P.n m) ≤ P.Fd (δX - 2 * P.n m) := P.Fd_anti (by linarith)
      _ ≤ (1 + 2 * (2 * P.n m) / P.L0) ^ P.α * P.Fd δX := P.Fd_shift δX (by positivity)
      _ = (1 + 4 * ρ) ^ P.α * P.Fd δX := by
          have : 1 + 2 * (2 * (P.n m : ℝ)) / P.L0 = 1 + 4 * ρ := by rw [hnm]; field_simp; ring
          rw [this]
  have hconv := M.conv_le P y hJ e m
  have term1 : P.lam * P.Fd (d - P.n m) ≤
      P.Λ0 * (2 / (P.α - 1) * (1 + 4 * ρ) ^ P.α) * P.Fd δX := by
    rw [hlam]
    calc 2 * P.Λ0 / (P.α - 1) * P.Fd (d - P.n m)
        ≤ 2 * P.Λ0 / (P.α - 1) * ((1 + 4 * ρ) ^ P.α * P.Fd δX) := by gcongr
      _ = _ := by ring
  -- the convolution term
  have hCV : (if d ≤ 2 * P.L0 then P.lam
        else P.lam * P.Fd (d / 2 - P.n m) +
          P.J * (2 / d) ^ P.α * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1)))) ≤
      P.Λ0 * (2 / (P.α - 1) * (2 + ρ) ^ P.α + 2 / (P.α - 1) * (2 ^ P.α * (1 + 6 * ρ) ^ P.α) +
        2 * 2 ^ P.α * (1 + 2 * ρ) ^ P.α * (ρ + 2 + 1 / (P.α - 1))) * P.Fd δX := by
    have hA : 0 ≤ 2 / (P.α - 1) * (2 + ρ) ^ P.α := by positivity
    have hB : 0 ≤ 2 / (P.α - 1) * (2 ^ P.α * (1 + 6 * ρ) ^ P.α) := by positivity
    have hC : 0 ≤ 2 * 2 ^ P.α * (1 + 2 * ρ) ^ P.α * (ρ + 2 + 1 / (P.α - 1)) := by positivity
    split_ifs with hd
    · -- near: 1 ≤ (2+ρ)^α Fd(δX)
      have hlow : (P.L0 / (2 * P.L0 + P.n m)) ^ P.α ≤ P.Fd δX :=
        P.Fd_lower (by linarith) (by have : (0 : ℝ) ≤ P.n m := Nat.cast_nonneg _; linarith)
      have hone : 1 ≤ (2 + ρ) ^ P.α * P.Fd δX := by
        have he1 : (2 + ρ) ^ P.α * (P.L0 / (2 * P.L0 + P.n m)) ^ P.α = 1 := by
          rw [← mul_rpow (by positivity) (by positivity), hnm]
          have : (2 + ρ) * (P.L0 / (2 * P.L0 + ρ * P.L0)) = 1 := by field_simp
          rw [this, one_rpow]
        calc (1 : ℝ) = (2 + ρ) ^ P.α * (P.L0 / (2 * P.L0 + P.n m)) ^ P.α := he1.symm
          _ ≤ _ := by gcongr
      calc P.lam = 2 * P.Λ0 / (P.α - 1) * 1 := by rw [hlam, mul_one]
        _ ≤ 2 * P.Λ0 / (P.α - 1) * ((2 + ρ) ^ P.α * P.Fd δX) := by gcongr
        _ = P.Λ0 * (2 / (P.α - 1) * (2 + ρ) ^ P.α) * P.Fd δX := by ring
        _ ≤ _ := by
            have : 0 ≤ P.Λ0 * P.Fd δX := by positivity
            nlinarith
    · push Not at hd
      have hdL : P.L0 < d := by linarith
      have hd0 : 0 < d := by linarith
      -- first part
      have p1 : P.Fd (d / 2 - P.n m) ≤ 2 ^ P.α * (1 + 6 * ρ) ^ P.α * P.Fd δX := by
        calc P.Fd (d / 2 - P.n m) ≤ P.Fd ((δX - 3 * P.n m) / 2) := P.Fd_anti (by linarith)
          _ ≤ 2 ^ P.α * P.Fd (δX - 3 * P.n m) := P.Fd_half _
          _ ≤ 2 ^ P.α * ((1 + 2 * (3 * P.n m) / P.L0) ^ P.α * P.Fd δX) := by
              gcongr; exact P.Fd_shift δX (by positivity)
          _ = 2 ^ P.α * (1 + 6 * ρ) ^ P.α * P.Fd δX := by
              have : 1 + 2 * (3 * (P.n m : ℝ)) / P.L0 = 1 + 6 * ρ := by
                rw [hnm]; field_simp; ring
              rw [this]; ring
      -- second part
      have p2 : (2 / d) ^ P.α ≤ 2 ^ P.α * P.L0 ^ (-P.α) * ((1 + 2 * ρ) ^ P.α * P.Fd δX) := by
        have hFdd : (P.L0 / d) ^ P.α = P.Fd d := (P.Fd_of_gt hdL).symm
        have hsplit : (2 / d) ^ P.α = 2 ^ P.α * P.L0 ^ (-P.α) * (P.L0 / d) ^ P.α := by
          rw [div_rpow (by norm_num) hd0.le, div_rpow hL.le hd0.le, rpow_neg hL.le]
          field_simp
        rw [hsplit, hFdd]
        have : P.Fd d ≤ (1 + 2 * ρ) ^ P.α * P.Fd δX := by
          calc P.Fd d ≤ P.Fd (δX - P.n m) := P.Fd_anti hdδ
            _ ≤ (1 + 2 * P.n m / P.L0) ^ P.α * P.Fd δX := P.Fd_shift δX (by positivity)
            _ = _ := by rw [hnm]; field_simp
        gcongr
      have hSF : P.J * P.L0 ^ (-P.α) * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1))) ≤
          2 * P.Λ0 * (ρ + 2 + 1 / (P.α - 1)) := by
        have he2 : P.J * P.L0 ^ (-P.α) * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1))) =
            2 * (P.J * P.L0 ^ (1 - P.α)) * (ρ + 1 + 1 / P.L0 + 1 / (P.α - 1)) := by
          rw [show (1 : ℝ) - P.α = 1 + -P.α by ring, rpow_add hL, rpow_one, hnm]
          field_simp
        rw [he2]
        have h1L : 1 / P.L0 ≤ 1 := by rw [div_le_one hL]; exact P.one_le_L0
        have : 0 ≤ ρ + 1 + 1 / P.L0 + 1 / (P.α - 1) := by positivity
        calc 2 * (P.J * P.L0 ^ (1 - P.α)) * (ρ + 1 + 1 / P.L0 + 1 / (P.α - 1))
            ≤ 2 * P.Λ0 * (ρ + 1 + 1 / P.L0 + 1 / (P.α - 1)) := by
              gcongr; exact P.L0_pow_le
          _ ≤ 2 * P.Λ0 * (ρ + 2 + 1 / (P.α - 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      have hJ0 := P.hJ
      have hSFnn : 0 ≤ 2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1)) := by positivity
      calc P.lam * P.Fd (d / 2 - P.n m) + P.J * (2 / d) ^ P.α * (2 * (P.n m + P.L0 + 1 +
            P.L0 / (P.α - 1)))
          ≤ P.lam * (2 ^ P.α * (1 + 6 * ρ) ^ P.α * P.Fd δX) +
            P.J * (2 ^ P.α * P.L0 ^ (-P.α) * ((1 + 2 * ρ) ^ P.α * P.Fd δX)) *
              (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1))) := by
            gcongr
            · exact P.lam_nonneg
        _ = P.lam * (2 ^ P.α * (1 + 6 * ρ) ^ P.α * P.Fd δX) +
            2 ^ P.α * (1 + 2 * ρ) ^ P.α * P.Fd δX *
              (P.J * P.L0 ^ (-P.α) * (2 * (P.n m + P.L0 + 1 + P.L0 / (P.α - 1)))) := by ring
        _ ≤ P.lam * (2 ^ P.α * (1 + 6 * ρ) ^ P.α * P.Fd δX) +
            2 ^ P.α * (1 + 2 * ρ) ^ P.α * P.Fd δX * (2 * P.Λ0 * (ρ + 2 + 1 / (P.α - 1))) := by
            gcongr
        _ = P.Λ0 * (2 / (P.α - 1) * (2 ^ P.α * (1 + 6 * ρ) ^ P.α) +
            2 * 2 ^ P.α * (1 + 2 * ρ) ^ P.α * (ρ + 2 + 1 / (P.α - 1))) * P.Fd δX := by
            rw [hlam]; ring
        _ ≤ _ := by
            have : 0 ≤ P.Λ0 * P.Fd δX := by positivity
            nlinarith
  have hfinal : P.Λ0 * (2 / (P.α - 1) * (1 + 4 * ρ) ^ P.α) * P.Fd δX +
      P.Λ0 * (2 / (P.α - 1) * (2 + ρ) ^ P.α + 2 / (P.α - 1) * (2 ^ P.α * (1 + 6 * ρ) ^ P.α) +
        2 * 2 ^ P.α * (1 + 2 * ρ) ^ P.α * (ρ + 2 + 1 / (P.α - 1))) * P.Fd δX =
      P.Λ0 * P.Qρ ρ * P.Fd δX := by unfold Scale.Qρ; ring
  linarith

end Model

end TwoBody
