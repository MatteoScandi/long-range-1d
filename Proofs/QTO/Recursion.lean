import QTO.Tails
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Uniform decay of the spectral diameter

Combining the contraction (item 3) with the tails (item 4) gives, for a tilted family satisfying
the threshold `2𝖤 + 2γ(m) < d`,

  `osc(P^{(0,n+1)} Q) ≤ (1 − d + 2𝖤) osc(P^{(0,n)} Q) + 2γ(m) osc(P^{(0,⌊n/2⌋)} Q) + e_n`,

with `e_n → 0` uniformly over any class of self-adjoint `Q` with `osc Q ≤ 2` and a common tail bound
`‖Q − 𝔼_k Q‖ ≤ η(k) → 0`. A general lemma on real sequences then gives uniform decay to `0`
(this replaces the `p_∞ = 0` argument of Thm. loc3 and makes it uniform).
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-- A nonnegative antitone sequence obeying `O_{n+1} ≤ q O_n + a O_{⌊n/2⌋} + e_n` with
`q + a < 1` and `e_n → 0` tends to `0`. -/
lemma tendsto_zero_of_recursion {O e : ℕ → ℝ} {q a : ℝ} (h0 : ∀ n, 0 ≤ O n) (hanti : Antitone O)
    (hrec : ∀ n, O (n + 1) ≤ q * O n + a * O (n / 2) + e n) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hqa : q + a < 1) (he : Tendsto e atTop (𝓝 0)) : Tendsto O atTop (𝓝 0) := by
  have hbdd : BddBelow (range O) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  set L := ⨅ n, O n
  have hL : Tendsto O atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL0 : 0 ≤ L := le_ciInf h0
  have h1 : Tendsto (fun n => O (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  have h2 : Tendsto (fun n => O (n / 2)) atTop (𝓝 L) := hL.comp hdiv
  have h3 : Tendsto (fun n => q * O n + a * O (n / 2) + e n) atTop (𝓝 (q * L + a * L + 0)) :=
    ((hL.const_mul q).add (h2.const_mul a)).add he
  have hle : L ≤ q * L + a * L + 0 := le_of_tendsto_of_tendsto' h1 h3 hrec
  have : L = 0 := by nlinarith
  rwa [this] at hL

variable {Ξ : ℕ → ℝ} {N : ℕ}

/-- `Ξ(x) → 0`. -/
lemma TailFn.tendsto_zero (hΞ : TailFn Ξ N) (hN : 0 < N) : Tendsto Ξ atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℕ => Ξ (0 + s * N)) atTop (𝓝 0) := (hΞ.summ 0).tendsto_atTop_zero
  have h2 : Tendsto (fun x : ℕ => x / N) atTop atTop := Nat.tendsto_div_const_atTop hN.ne'
  have h3 : Tendsto (fun x : ℕ => Ξ (0 + (x / N) * N)) atTop (𝓝 0) := h1.comp h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
    (fun x => hΞ.nonneg x) (fun x => hΞ.anti ?_)
  simp only [zero_add]; exact Nat.div_mul_le_self x N

/-- `S_N(k) → 0`. -/
lemma TailFn.S_tendsto (hΞ : TailFn Ξ N) (hN : 0 < N) : Tendsto (Ssum Ξ N) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (f := fun k s => Ξ (k + s * N))
    (g := fun _ => (0 : ℝ)) (bound := fun s => Ξ (0 + s * N)) (hΞ.summ 0)
    (fun s => (hΞ.tendsto_zero hN).comp (tendsto_atTop_mono (fun k => Nat.le_add_right k (s * N)) tendsto_id))
    (Eventually.of_forall fun k s => by
      rw [Real.norm_of_nonneg (hΞ.nonneg _)]; exact hΞ.anti (by omega))
  simp only [tsum_zero] at this
  exact this

lemma TailFn.A_tendsto (hΞ : TailFn Ξ N) (hN : 0 < N) {K : ℝ} (hK : 1 ≤ K) :
    Tendsto (Aseq K Ξ N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => Real.exp (cc K * Ssum Ξ N k)) atTop (𝓝 1) := by
    have := ((hΞ.S_tendsto hN).const_mul (cc K)).rexp
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun k => hΞ.one_le_A hK k) (fun k => hΞ.A_le_exp k)

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace Tilt

variable {C : Chain 𝔄} {ℓ : ℕ} {K : ℝ} (T : Tilt C N ℓ K Ξ)

lemma gam_tendsto (hS : Standing Ξ N ℓ K) : Tendsto T.gam atTop (𝓝 0) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have h1 := hS.tail.A_tendsto hN hS.K1
  have h2 := hS.tail.S_tendsto hN
  have : Tendsto (fun k => T.B ^ 3 * (5 * (Aseq K Ξ N k - 1) + 8 * Ssum Ξ N k / T.Lm)) atTop
      (𝓝 (T.B ^ 3 * (5 * (1 - 1) + 8 * 0 / T.Lm))) :=
    ((((h1.sub_const 1).const_mul 5).add ((h2.const_mul 8).div_const T.Lm))).const_mul _
  simp only [sub_self, mul_zero, zero_div, add_zero] at this
  exact this

lemma Pseg_add (i a b : ℕ) (X : 𝔄) : T.Pseg i (a + b) X = T.Pseg (i + a) b (T.Pseg i a X) := by
  induction a generalizing i X with
  | zero => simp [Pseg_zero]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring, Pseg_succ, ih (i + 1), Pseg_succ]
    congr 2; ring

lemma Pseg_succ' (i j : ℕ) (X : 𝔄) : T.Pseg i (j + 1) X = T.P (i + j) (T.Pseg i j X) := by
  rw [T.Pseg_add i j 1]; rfl

lemma osc_Pseg_le (i j : ℕ) {Q : 𝔄} (hQ : IsSelfAdjoint Q) : osc (T.Pseg i j Q) ≤ osc Q :=
  (T.Pseg i j).osc_le_of_unital (T.Pseg_one i j) hQ

/-- The one-step recursion for a single `Q`. -/
lemma osc_step (hS : Standing Ξ N ℓ K) (n : ℕ) {Q : 𝔄} (hQ : IsSelfAdjoint Q) :
    osc (T.Pseg 0 (n + 1) Q) ≤ (1 - T.d + 2 * T.Eerr) * osc (T.Pseg 0 n Q) +
      2 * T.gam (N - ℓ - 1) * osc (T.Pseg 0 (n / 2) Q) +
      4 * T.B ^ 2 * (T.gam (N - ℓ - 1 + (n - n / 2) * N) * osc Q +
        2 * T.B ^ 2 * C.lnorm (N - ℓ - 1 + n * N) Q) := by
  set m := N - ℓ - 1
  set n₁ := n / 2
  set n₂ := n - n / 2
  have hn : n = n₁ + n₂ := by omega
  have hsa : ∀ j, IsSelfAdjoint (T.Pseg 0 j Q) := fun j => (T.Pseg 0 j).sa hQ
  have h1 := T.contraction hS n (hsa n)
  rw [T.Pseg_succ', zero_add]
  have h2 : C.lnorm m (T.Pseg 0 n Q) ≤ T.gam m * osc (T.Pseg 0 n₁ Q) +
      2 * T.B ^ 2 * C.lnorm (m + n₂ * N) (T.Pseg 0 n₁ Q) := by
    have := T.tails hS n₁ n₂ m (hsa n₁)
    have e := T.Pseg_add 0 n₁ n₂ Q
    rw [zero_add, ← hn] at e
    rw [e]; exact this
  have h3 := T.tails hS 0 n₁ (m + n₂ * N) hQ
  have e : m + n₂ * N + n₁ * N = m + n * N := by rw [hn]; ring
  rw [e] at h3
  have hB2 : 0 ≤ 2 * T.B ^ 2 := by positivity
  have hg := T.gam_nonneg hS m
  have := mul_le_mul_of_nonneg_left h3 hB2
  nlinarith

/-- **Uniform decay.** Under the threshold `2𝖤 + 2γ(m) < d`, the spectral diameter of
`P^{(0,n)} Q` tends to `0`, uniformly over every class of self-adjoint `Q` with `osc Q ≤ 2` and a
common tail bound `‖Q − 𝔼_k Q‖ ≤ η(k) → 0`. -/
theorem osc_decay (hS : Standing Ξ N ℓ K) (hTH : 2 * T.Eerr + 2 * T.gam (N - ℓ - 1) < T.d)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (𝒦 : Set 𝔄)
    (h𝒦 : ∀ Q ∈ 𝒦, IsSelfAdjoint Q ∧ osc Q ≤ 2 ∧ ∀ k, C.lnorm k Q ≤ η k) :
    ∀ ε > 0, ∃ n0, ∀ n ≥ n0, ∀ Q ∈ 𝒦, osc (T.Pseg 0 n Q) ≤ ε := by
  intro ε hε
  rcases 𝒦.eq_empty_or_nonempty with h | hne
  · exact ⟨0, fun n _ Q hQ => by rw [h] at hQ; exact absurd hQ (Set.notMem_empty Q)⟩
  have hN : 0 < N := by have := hS.hℓ; omega
  have hK0 : 0 < K := by linarith [hS.K1]
  set m := N - ℓ - 1
  set O : ℕ → ℝ := fun n => sSup ((fun Q => osc (T.Pseg 0 n Q)) '' 𝒦)
  have hbdd : ∀ n, BddAbove ((fun Q => osc (T.Pseg 0 n Q)) '' 𝒦) := fun n =>
    ⟨2, by rintro _ ⟨Q, hQ, rfl⟩; exact le_trans (T.osc_Pseg_le 0 n (h𝒦 Q hQ).1) (h𝒦 Q hQ).2.1⟩
  have hmem : ∀ n, ∀ Q ∈ 𝒦, osc (T.Pseg 0 n Q) ≤ O n := fun n Q hQ =>
    le_csSup (hbdd n) ⟨Q, hQ, rfl⟩
  have hne' : ∀ n, ((fun Q => osc (T.Pseg 0 n Q)) '' 𝒦).Nonempty := fun n => hne.image _
  have hO0 : ∀ n, 0 ≤ O n := by
    intro n; obtain ⟨Q, hQ⟩ := hne
    exact le_trans (osc_nonneg _ ((T.Pseg 0 n).sa (h𝒦 Q hQ).1)) (hmem n Q hQ)
  have hanti : Antitone O := by
    apply antitone_nat_of_succ_le
    intro n
    apply csSup_le (hne' (n + 1))
    rintro _ ⟨Q, hQ, rfl⟩
    refine le_trans ?_ (hmem n Q hQ)
    show osc (T.Pseg 0 (n + 1) Q) ≤ _
    rw [T.Pseg_succ', zero_add]
    exact (T.P n).osc_le_of_unital (T.P_one n) ((T.Pseg 0 n).sa (h𝒦 Q hQ).1)
  set e : ℕ → ℝ := fun n => 4 * T.B ^ 2 * (T.gam (m + (n - n / 2) * N) * 2 +
    2 * T.B ^ 2 * η (m + n * N))
  have hg0 := T.gam_nonneg hS
  have hrec : ∀ n, O (n + 1) ≤ (1 - T.d + 2 * T.Eerr) * O n + 2 * T.gam m * O (n / 2) + e n := by
    intro n
    apply csSup_le (hne' (n + 1))
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨hsa, hosc, htail⟩ := h𝒦 Q hQ
    have h1 := T.osc_step hS n hsa
    have hq : 0 ≤ 1 - T.d + 2 * T.Eerr := by linarith [T.Eerr_nonneg hS, T.d_le_one hK0]
    have h2 := mul_le_mul_of_nonneg_left (hmem n Q hQ) hq
    have h3 := mul_le_mul_of_nonneg_left (hmem (n / 2) Q hQ) (by have := hg0 m; positivity :
      0 ≤ 2 * T.gam m)
    have h4 : T.gam (m + (n - n / 2) * N) * osc Q ≤ T.gam (m + (n - n / 2) * N) * 2 :=
      mul_le_mul_of_nonneg_left hosc (hg0 _)
    have h5 : 2 * T.B ^ 2 * C.lnorm (m + n * N) Q ≤ 2 * T.B ^ 2 * η (m + n * N) :=
      mul_le_mul_of_nonneg_left (htail _) (by positivity)
    have h6 : 4 * T.B ^ 2 * (T.gam (m + (n - n / 2) * N) * osc Q +
        2 * T.B ^ 2 * C.lnorm (m + n * N) Q) ≤ e n :=
      mul_le_mul_of_nonneg_left (add_le_add h4 h5) (by positivity)
    linarith
  have he : Tendsto e atTop (𝓝 0) := by
    have hk1 : Tendsto (fun n : ℕ => m + (n - n / 2) * N) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_id.comp (Nat.tendsto_div_const_atTop
        (two_ne_zero)))
      show n / 2 ≤ m + (n - n / 2) * N
      have : n / 2 ≤ n - n / 2 := by omega
      calc n / 2 ≤ n - n / 2 := this
        _ ≤ (n - n / 2) * N := Nat.le_mul_of_pos_right _ hN
        _ ≤ _ := Nat.le_add_left _ _
    have hk2 : Tendsto (fun n : ℕ => m + n * N) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) tendsto_id
      show n ≤ m + n * N
      calc n ≤ n * N := Nat.le_mul_of_pos_right _ hN
        _ ≤ _ := Nat.le_add_left _ _
    have := ((((T.gam_tendsto hS).comp hk1).mul_const 2).add
      ((hη.comp hk2).const_mul (2 * T.B ^ 2))).const_mul (4 * T.B ^ 2)
    simpa [e] using this
  have hT := tendsto_zero_of_recursion hO0 hanti hrec
    (by linarith [T.Eerr_nonneg hS, T.d_le_one hK0]) (by have := hg0 m; positivity)
    (by linarith) he
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp hT) ε hε
  refine ⟨n0, fun n hn Q hQ => le_trans (hmem n Q hQ) ?_⟩
  have := hn0 n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hO0 n)] at this
  exact this.le

end Tilt

end QTO
