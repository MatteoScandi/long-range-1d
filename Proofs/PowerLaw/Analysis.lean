import LiebRobinson.Imports

/-!
# Real-variable estimates for the power-law bootstrap

Fix `0 < σ < 1`, `σα > 2`, `J ≥ 0`, `v ≥ 0`, and set `β = σ(α-1)`. Then `β - 1 > 1 - σ > 0`.
The trial bound is
`G(ρ, t) = min{2, 4 e^{vt - ρ^{1-σ}} + T(t) ρ^{-β}}` for `ρ ≥ 1`, and `G(0, t) = 2`,
with `T(t) = 16 t J (2L(t) + 2 + c₁/(β-1))`. Here
`L(t) = ⌈(1+2vt)^{1/(1-σ)} + (1+16tJ/(β-1))^{1/(β-1)}⌉` and `c₁ = 4 k! 2^k`, `k = ⌈β/(1-σ)⌉`.
The main facts are:
* `sum_G_le`: `∑_{n ∈ s} G(n,t) ≤ SB(t)` for every finite `s ⊆ ℕ`;
* `bootstrap`: `4 t J · SB(t) ≤ T(t)`, which is where `σα > 2` enters;
* `T_le_poly`: `T(t) ≤ C_T (1+t)^{1 + 1/(1-σ)}`.
-/

open Real Finset

noncomputable section

namespace PowerLaw

/-- Parameters of the power-law bound. -/
structure Params where
  σ : ℝ
  α : ℝ
  J : ℝ
  v : ℝ
  hσ0 : 0 < σ
  hσ1 : σ < 1
  hσα : 2 < σ * α
  hJ : 0 ≤ J
  hv : 0 ≤ v

namespace Params

variable (P : Params)

def β : ℝ := P.σ * (P.α - 1)

lemma one_sub_σ_pos : 0 < 1 - P.σ := by linarith [P.hσ1]

lemma β_sub_one_gt : 1 - P.σ < P.β - 1 := by
  unfold β; nlinarith [P.hσα]

lemma β_sub_one_pos : 0 < P.β - 1 := lt_trans P.one_sub_σ_pos P.β_sub_one_gt

lemma β_pos : 0 < P.β := by linarith [P.β_sub_one_pos]

def k : ℕ := ⌈P.β / (1 - P.σ)⌉₊

def c₁ : ℝ := 4 * (P.k.factorial : ℝ) * 2 ^ P.k

lemma c₁_nonneg : 0 ≤ P.c₁ := by unfold c₁; positivity

def L (t : ℝ) : ℕ :=
  ⌈(1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) + (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1))⌉₊

def T (t : ℝ) : ℝ := 16 * t * P.J * (2 * (P.L t : ℝ) + 2 + P.c₁ / (P.β - 1))

/-- The trial function. -/
def G (ρ : ℕ) (t : ℝ) : ℝ :=
  if ρ = 0 then 2
  else min 2 (4 * exp (P.v * t - (ρ : ℝ) ^ (1 - P.σ)) + P.T t * (ρ : ℝ) ^ (-P.β))

/-- The bound on `∑ G`. -/
def SB (t : ℝ) : ℝ :=
  2 * ((P.L t : ℝ) + 1) + (P.c₁ + P.T t) * (P.L t : ℝ) ^ (1 - P.β) / (P.β - 1)

lemma G_le_two (ρ : ℕ) (t : ℝ) : P.G ρ t ≤ 2 := by
  unfold G; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma T_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.T t := by
  unfold T
  have := P.β_sub_one_pos
  have := P.c₁_nonneg
  have := P.hJ
  positivity

lemma G_nonneg (ρ : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ P.G ρ t := by
  unfold G; split_ifs
  · norm_num
  · have := P.T_nonneg ht
    apply le_min (by norm_num)
    positivity

lemma base1_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) ≤ (P.L t : ℝ) := by
  have h1 : 0 ≤ (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) := by
    have := P.β_sub_one_pos; have := P.hJ
    positivity
  exact le_trans (by linarith) (Nat.le_ceil _)

lemma base2_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) ≤ (P.L t : ℝ) := by
  have h1 : 0 ≤ (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) := by
    have := P.hv; positivity
  exact le_trans (by linarith) (Nat.le_ceil _)

lemma one_le_rpow_of_base {b e : ℝ} (hb : 1 ≤ b) (he : 0 ≤ e) : 1 ≤ b ^ e :=
  Real.one_le_rpow hb he

lemma one_le_L {t : ℝ} (ht : 0 ≤ t) : 1 ≤ P.L t := by
  have h := P.base1_le ht
  have : 1 ≤ (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) := by
    apply Real.one_le_rpow
    · have := P.hv; nlinarith
    · have := P.one_sub_σ_pos; positivity
  exact_mod_cast le_trans this h

/-- Monotonicity of `L` and `T` in time. -/
lemma L_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : P.L s ≤ P.L t := by
  unfold L
  apply Nat.ceil_mono
  have := P.β_sub_one_pos; have := P.one_sub_σ_pos; have := P.hJ; have := P.hv
  gcongr

lemma T_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : P.T s ≤ P.T t := by
  unfold T
  have := P.β_sub_one_pos; have := P.c₁_nonneg; have := P.hJ
  have hL : (P.L s : ℝ) ≤ P.L t := by exact_mod_cast P.L_mono hs hst
  have ht0 : 0 ≤ t := le_trans hs hst
  have : 0 ≤ 16 * t * P.J := by positivity
  have : 0 ≤ 2 * (P.L s : ℝ) + 2 + P.c₁ / (P.β - 1) := by positivity
  gcongr

lemma G_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ρ : ℕ) : P.G ρ s ≤ P.G ρ t := by
  unfold G; split_ifs
  · exact le_rfl
  · have := P.hv
    have hT := P.T_mono hs hst
    gcongr

/-! ### The tail of `∑ n^{-β}` -/

/-- `γ (m+1)^{-(γ+1)} ≤ m^{-γ} - (m+1)^{-γ}` for `γ > 0`, `m ≥ 1`. -/
lemma rpow_step {γ : ℝ} (hγ : 0 < γ) {m : ℝ} (hm : 1 ≤ m) :
    γ * (m + 1) ^ (-(γ + 1)) ≤ m ^ (-γ) - (m + 1) ^ (-γ) := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < m + 1 := by linarith
  rw [rpow_def_of_pos hm0, rpow_def_of_pos ha0, rpow_def_of_pos ha0]
  set la := log (m + 1)
  set lb := log m
  have hd : exp (-la) ≤ la - lb := by
    have h := one_sub_inv_le_log_of_pos (x := (m + 1) / m) (div_pos ha0 hm0)
    rw [log_div ha0.ne' hm0.ne', inv_div] at h
    have : 1 - m / (m + 1) = exp (-la) := by
      rw [exp_neg, exp_log ha0]; field_simp; ring
    linarith
  have hexp : exp (lb * -γ) = exp (la * -γ) * exp (γ * (la - lb)) := by
    rw [← exp_add]; ring_nf
  have h1 : 1 + γ * (la - lb) ≤ exp (γ * (la - lb)) := by
    have := add_one_le_exp (γ * (la - lb)); linarith
  have h2 : exp (la * -(γ + 1)) = exp (la * -γ) * exp (-la) := by
    rw [← exp_add]; ring_nf
  rw [hexp, h2]
  have hpos : 0 < exp (la * -γ) := exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left hd (le_of_lt (mul_pos hpos hγ)),
    mul_le_mul_of_nonneg_left h1 hpos.le]

lemma tail_Ioc {γ : ℝ} (hγ : 0 < γ) (L : ℕ) (hL : 1 ≤ L) :
    ∀ M, L ≤ M → ∑ n ∈ Ioc L M, ((n : ℝ) ^ (-(γ + 1))) + (M : ℝ) ^ (-γ) / γ ≤
      (L : ℝ) ^ (-γ) / γ := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hLM ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hLM]
    rw [Finset.sum_insert (by simp)]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_trans hL hLM
    have hs := rpow_step hγ hM1
    push_cast
    have : γ * ((M : ℝ) + 1) ^ (-(γ + 1)) / γ = ((M : ℝ) + 1) ^ (-(γ + 1)) := by
      field_simp
    have e1 : ((M:ℝ) + 1) ^ (-(γ + 1)) ≤ ((M : ℝ) ^ (-γ) - ((M : ℝ) + 1) ^ (-γ)) / γ := by
      rw [le_div_iff₀ hγ]; linarith
    have e2 : ((M:ℝ) ^ (-γ) - ((M : ℝ) + 1) ^ (-γ)) / γ =
        (M : ℝ) ^ (-γ) / γ - ((M : ℝ) + 1) ^ (-γ) / γ := by ring
    linarith

lemma tail_le {γ : ℝ} (hγ : 0 < γ) (L : ℕ) (hL : 1 ≤ L) (s : Finset ℕ)
    (hs : ∀ n ∈ s, L < n) :
    ∑ n ∈ s, ((n : ℝ) ^ (-(γ + 1))) ≤ (L : ℝ) ^ (-γ) / γ := by
  set M := max L (s.sup id)
  have hsub : s ⊆ Ioc L M := by
    intro n hn
    rw [Finset.mem_Ioc]
    exact ⟨hs n hn, le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)⟩
  have h := tail_Ioc hγ L hL M (le_max_left _ _)
  have hnn : 0 ≤ (M : ℝ) ^ (-γ) / γ := by positivity
  calc ∑ n ∈ s, ((n : ℝ) ^ (-(γ + 1)))
      ≤ ∑ n ∈ Ioc L M, ((n : ℝ) ^ (-(γ + 1))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith

/-! ### The exponential tail -/

lemma exp_tail {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hn : P.L t < n) :
    4 * exp (P.v * t - (n : ℝ) ^ (1 - P.σ)) ≤ P.c₁ * (n : ℝ) ^ (-P.β) := by
  have hσ := P.one_sub_σ_pos
  have hn1 : (1 : ℝ) ≤ n := by
    have := P.one_le_L ht; exact_mod_cast le_trans this hn.le
  have hn0 : (0 : ℝ) < n := by linarith
  -- n^{1-σ} ≥ 1 + 2vt
  have hbig : 1 + 2 * P.v * t ≤ (n : ℝ) ^ (1 - P.σ) := by
    have h1 : (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) ≤ (n : ℝ) := by
      have := P.base1_le ht
      have : (P.L t : ℝ) ≤ n := by exact_mod_cast hn.le
      linarith
    have hb : 0 ≤ 1 + 2 * P.v * t := by have := P.hv; positivity
    calc 1 + 2 * P.v * t = ((1 + 2 * P.v * t) ^ (1 / (1 - P.σ))) ^ (1 - P.σ) := by
          rw [← rpow_mul hb]; field_simp; simp
      _ ≤ (n : ℝ) ^ (1 - P.σ) := by gcongr
  set y := (n : ℝ) ^ (1 - P.σ) / 2 with hy
  have hy0 : 0 < y := by have : 0 < (n : ℝ) ^ (1 - P.σ) := by positivity
                         linarith
  have hexp : P.v * t - (n : ℝ) ^ (1 - P.σ) ≤ -y := by
    have := P.hv; nlinarith
  -- e^{-y} ≤ k!/y^k
  have hfact : exp (-y) ≤ (P.k.factorial : ℝ) / y ^ P.k := by
    have h := pow_div_factorial_le_exp (x := y) hy0.le P.k
    rw [exp_neg]
    calc (exp y)⁻¹ ≤ (y ^ P.k / (P.k.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) h
      _ = (P.k.factorial : ℝ) / y ^ P.k := by rw [inv_div]
  -- y^k ≥ n^β / 2^k
  have hyk : (n : ℝ) ^ P.β / 2 ^ P.k ≤ y ^ P.k := by
    rw [hy, div_pow, ← rpow_mul_natCast hn0.le]
    gcongr
    have h := Nat.le_ceil (P.β / (1 - P.σ))
    rw [div_le_iff₀ hσ] at h
    unfold k; linarith
  have hnβ : 0 < (n : ℝ) ^ P.β := by positivity
  calc 4 * exp (P.v * t - (n : ℝ) ^ (1 - P.σ))
      ≤ 4 * exp (-y) := by gcongr
    _ ≤ 4 * ((P.k.factorial : ℝ) / y ^ P.k) := by gcongr
    _ ≤ 4 * ((P.k.factorial : ℝ) / ((n : ℝ) ^ P.β / 2 ^ P.k)) := by
        gcongr
    _ = P.c₁ * (n : ℝ) ^ (-P.β) := by
        rw [rpow_neg hn0.le, c₁]; field_simp

/-! ### The sum bound and the bootstrap -/

lemma sum_G_le {t : ℝ} (ht : 0 ≤ t) (s : Finset ℕ) : ∑ n ∈ s, P.G n t ≤ P.SB t := by
  have hγ := P.β_sub_one_pos
  have hL1 := P.one_le_L ht
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≤ P.L t)]
  have h1 : ∑ n ∈ s.filter (fun n => n ≤ P.L t), P.G n t ≤ 2 * ((P.L t : ℝ) + 1) := by
    calc ∑ n ∈ s.filter (fun n => n ≤ P.L t), P.G n t
        ≤ ∑ _n ∈ s.filter (fun n => n ≤ P.L t), (2 : ℝ) :=
          Finset.sum_le_sum (fun n _ => P.G_le_two n t)
      _ = 2 * (s.filter (fun n => n ≤ P.L t)).card := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * ((P.L t : ℝ) + 1) := by
          have : (s.filter (fun n => n ≤ P.L t)).card ≤ P.L t + 1 := by
            calc (s.filter (fun n => n ≤ P.L t)).card ≤ (range (P.L t + 1)).card := by
                  apply card_le_card
                  intro n hn
                  simp only [mem_filter] at hn
                  simp only [mem_range]; omega
              _ = P.L t + 1 := card_range _
          have : ((s.filter (fun n => n ≤ P.L t)).card : ℝ) ≤ P.L t + 1 := by exact_mod_cast this
          linarith
  have h2 : ∑ n ∈ s.filter (fun n => ¬ n ≤ P.L t), P.G n t ≤
      (P.c₁ + P.T t) * (P.L t : ℝ) ^ (1 - P.β) / (P.β - 1) := by
    have hpt : ∀ n ∈ s.filter (fun n => ¬ n ≤ P.L t),
        P.G n t ≤ (P.c₁ + P.T t) * (n : ℝ) ^ (-((P.β - 1) + 1)) := by
      intro n hn
      simp only [mem_filter, not_le] at hn
      have hn0 : n ≠ 0 := by omega
      unfold G
      simp only [hn0, ↓reduceIte]
      refine le_trans (min_le_right _ _) ?_
      have := P.exp_tail ht n hn.2
      have e : -((P.β - 1) + 1) = -P.β := by ring
      rw [e]; linarith
    have htail := tail_le hγ (P.L t) hL1 (s.filter (fun n => ¬ n ≤ P.L t))
      (fun n hn => by simp only [mem_filter, not_le] at hn; exact hn.2)
    have hcT : 0 ≤ P.c₁ + P.T t := by have := P.c₁_nonneg; have := P.T_nonneg ht; linarith
    calc ∑ n ∈ s.filter (fun n => ¬ n ≤ P.L t), P.G n t
        ≤ ∑ n ∈ s.filter (fun n => ¬ n ≤ P.L t),
            (P.c₁ + P.T t) * (n : ℝ) ^ (-((P.β - 1) + 1)) := Finset.sum_le_sum hpt
      _ = (P.c₁ + P.T t) * ∑ n ∈ s.filter (fun n => ¬ n ≤ P.L t),
            (n : ℝ) ^ (-((P.β - 1) + 1)) := by rw [Finset.mul_sum]
      _ ≤ (P.c₁ + P.T t) * ((P.L t : ℝ) ^ (-(P.β - 1)) / (P.β - 1)) := by gcongr
      _ = _ := by rw [show -(P.β - 1) = 1 - P.β by ring]; ring
  unfold SB; linarith

/-- **Bootstrap closure.** `4 t J · SB(t) ≤ T(t)`. -/
lemma bootstrap {t : ℝ} (ht : 0 ≤ t) : 4 * t * P.J * P.SB t ≤ P.T t := by
  have hγ := P.β_sub_one_pos
  have hJ := P.hJ
  have hL1 : (1 : ℝ) ≤ P.L t := by exact_mod_cast P.one_le_L ht
  set Lr : ℝ := (P.L t : ℝ)
  set X := Lr ^ (1 - P.β) with hX
  have hX0 : 0 < X := by positivity
  -- X ≤ 1
  have hX1 : X ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  -- 4tJ X/(β-1) ≤ 1/4
  have hb : 1 + 16 * t * P.J / (P.β - 1) ≤ Lr ^ (P.β - 1) := by
    have h := P.base2_le ht
    have hb0 : 0 ≤ 1 + 16 * t * P.J / (P.β - 1) := by positivity
    calc 1 + 16 * t * P.J / (P.β - 1)
        = ((1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1))) ^ (P.β - 1) := by
          rw [← rpow_mul hb0, one_div_mul_cancel hγ.ne', rpow_one]
      _ ≤ Lr ^ (P.β - 1) := by gcongr
  have hXinv : X * Lr ^ (P.β - 1) = 1 := by
    rw [hX, ← rpow_add (by linarith)]; simp
  have hsmall : 4 * t * P.J * X / (P.β - 1) ≤ 1 / 4 := by
    have hpos : 0 < Lr ^ (P.β - 1) := by positivity
    have hX' : X = 1 / Lr ^ (P.β - 1) := by field_simp; linarith
    rw [hX', div_le_iff₀ hγ]
    rw [show 4 * t * P.J * (1 / Lr ^ (P.β - 1)) = 4 * t * P.J / Lr ^ (P.β - 1) by ring,
      div_le_iff₀ hpos]
    have : 16 * t * P.J ≤ (P.β - 1) * (Lr ^ (P.β - 1) - 1) := by
      have := hb
      rw [← sub_nonneg] at this ⊢
      have e : (P.β - 1) * (Lr ^ (P.β - 1) - 1) - 16 * t * P.J =
          (P.β - 1) * (Lr ^ (P.β - 1) - (1 + 16 * t * P.J / (P.β - 1))) := by
        field_simp; ring
      rw [e]; positivity
    nlinarith
  have hc := P.c₁_nonneg
  have hT := P.T_nonneg ht
  set a := 4 * t * P.J
  have ha : 0 ≤ a := by positivity
  have hTa : P.T t = 4 * a * (2 * Lr + 2 + P.c₁ / (P.β - 1)) := by
    simp only [T, a, Lr]; ring
  unfold SB
  have e1 : a * (2 * (Lr + 1) + (P.c₁ + P.T t) * X / (P.β - 1)) =
      a * (2 * Lr + 2) + P.c₁ * (a * X / (P.β - 1)) + P.T t * (a * X / (P.β - 1)) := by ring
  have hax : a * X / (P.β - 1) ≤ 1 / 4 := by simpa [a] using hsmall
  have hax' : a * X / (P.β - 1) ≤ a / (P.β - 1) := by
    gcongr; exact le_trans (mul_le_mul_of_nonneg_left hX1 ha) (by simp)
  have : P.c₁ * (a * X / (P.β - 1)) ≤ P.c₁ * (a / (P.β - 1)) := by gcongr
  have : P.T t * (a * X / (P.β - 1)) ≤ P.T t * (1 / 4) := by gcongr
  have e2 : P.c₁ * (a / (P.β - 1)) = a * (P.c₁ / (P.β - 1)) := by ring
  change a * (2 * (Lr + 1) + (P.c₁ + P.T t) * X / (P.β - 1)) ≤ P.T t
  rw [e1]
  nlinarith

/-! ### Polynomial growth of `T` -/

def q : ℝ := 1 / (1 - P.σ)

def cL : ℝ := (1 + 2 * P.v) ^ P.q + (1 + 16 * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) + 1

def CT : ℝ := 16 * P.J * (2 * P.cL + 2 + P.c₁ / (P.β - 1))

lemma q_nonneg : 0 ≤ P.q := by unfold q; have := P.one_sub_σ_pos; positivity

lemma exp2_le_q : 1 / (P.β - 1) ≤ P.q := by
  unfold q
  exact one_div_le_one_div_of_le P.one_sub_σ_pos P.β_sub_one_gt.le

lemma L_le_poly {t : ℝ} (ht : 0 ≤ t) : (P.L t : ℝ) ≤ P.cL * (1 + t) ^ P.q := by
  have hγ := P.β_sub_one_pos
  have hJ := P.hJ; have hv := P.hv
  have hq := P.q_nonneg
  have h1t : 1 ≤ 1 + t := by linarith
  have hceil : (P.L t : ℝ) < (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) +
      (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) + 1 := by
    unfold L; apply Nat.ceil_lt_add_one; positivity
  have hA : (1 + 2 * P.v * t) ^ (1 / (1 - P.σ)) ≤ (1 + 2 * P.v) ^ P.q * (1 + t) ^ P.q := by
    rw [← mul_rpow (by positivity) (by positivity)]
    show (1 + 2 * P.v * t) ^ P.q ≤ _
    gcongr; nlinarith
  have hB : (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) ≤
      (1 + 16 * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) * (1 + t) ^ P.q := by
    calc (1 + 16 * t * P.J / (P.β - 1)) ^ (1 / (P.β - 1))
        ≤ ((1 + 16 * P.J / (P.β - 1)) * (1 + t)) ^ (1 / (P.β - 1)) := by
          gcongr
          have : 0 ≤ 16 * P.J / (P.β - 1) := by positivity
          have e : 16 * t * P.J / (P.β - 1) = t * (16 * P.J / (P.β - 1)) := by ring
          rw [e]; nlinarith
      _ = (1 + 16 * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) * (1 + t) ^ (1 / (P.β - 1)) :=
          mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1t P.exp2_le_q) (by positivity)
  have hC : (1 : ℝ) ≤ (1 + t) ^ P.q := Real.one_le_rpow h1t hq
  unfold cL; nlinarith

lemma T_le_poly {t : ℝ} (ht : 0 ≤ t) : P.T t ≤ P.CT * (1 + t) ^ (1 + P.q) := by
  have hγ := P.β_sub_one_pos
  have hJ := P.hJ
  have hq := P.q_nonneg
  have h1t : 1 ≤ 1 + t := by linarith
  have hC : (1 : ℝ) ≤ (1 + t) ^ P.q := Real.one_le_rpow h1t hq
  have hL := P.L_le_poly ht
  have hc := P.c₁_nonneg
  rw [rpow_add (by linarith), rpow_one]
  unfold T CT
  have hinner : 2 * (P.L t : ℝ) + 2 + P.c₁ / (P.β - 1) ≤
      (2 * P.cL + 2 + P.c₁ / (P.β - 1)) * (1 + t) ^ P.q := by
    have : 0 ≤ P.c₁ / (P.β - 1) := div_nonneg hc hγ.le
    nlinarith
  have h16 : 0 ≤ 16 * t * P.J := by positivity
  calc 16 * t * P.J * (2 * (P.L t : ℝ) + 2 + P.c₁ / (P.β - 1))
      ≤ 16 * t * P.J * ((2 * P.cL + 2 + P.c₁ / (P.β - 1)) * (1 + t) ^ P.q) := by gcongr
    _ ≤ 16 * (1 + t) * P.J * ((2 * P.cL + 2 + P.c₁ / (P.β - 1)) * (1 + t) ^ P.q) := by
        have : 0 ≤ (2 * P.cL + 2 + P.c₁ / (P.β - 1)) * (1 + t) ^ P.q := by
          have : 0 ≤ P.cL := by
            unfold cL
            have := P.hv
            have h1 : 0 ≤ 1 + 16 * P.J / (P.β - 1) := by
              have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hJ) hγ.le; linarith
            have : 0 ≤ (1 + 16 * P.J / (P.β - 1)) ^ (1 / (P.β - 1)) := rpow_nonneg h1 _
            have : 0 ≤ (1 + 2 * P.v) ^ P.q := rpow_nonneg (by linarith) _
            linarith
          have := div_nonneg hc hγ.le
          exact mul_nonneg (by linarith) (by positivity)
        gcongr; linarith
    _ = _ := by ring

end Params

end PowerLaw
