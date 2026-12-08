import TwoBody.REP3
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The chain induction and the bound at a fixed time

Fix `t ≥ 0` and set `H₀ = H_{≤χ}`, `H₁ = H_{>χ}`. Iterating the Nachtergaele–Sims step over the
strictly local pieces gives, for `O` supported on `Λ2 a b (n_{m_X})`,
`‖[O, 𝓑(s)]‖ ≤ 2 ‖O‖ ‖B‖ ω(a,b,m_X) e^{κ s}` with `κ = 2 κh`. Inserting the pieces of `τ⁰_t A`
gives `‖[τ_t A, B]‖ ≤ 2 ‖A‖‖B‖ e^{κt} 4^α S Fd(|x-y|)`.
-/

open NormedSpace Complex Metric Finset Real Filter Topology
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

/-- Partial sums of the exponential series. -/
def Ek (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)

lemma Ek_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ek n x := by
  unfold Ek; exact Finset.sum_nonneg (fun k _ => by positivity)

lemma Ek_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : Ek n x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

lemma Ek_zero_succ (n : ℕ) : Ek (n + 1) 0 = 1 := by
  unfold Ek
  rw [Finset.sum_range_succ']
  simp

lemma hasDerivAt_Ek (n : ℕ) (x : ℝ) : HasDerivAt (Ek (n + 1)) (Ek n x) x := by
  induction n with
  | zero =>
    unfold Ek
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have he : Ek (n + 1 + 1) = fun x => Ek (n + 1) x + x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext x; unfold Ek; rw [Finset.sum_range_succ]
    rw [he]
    have h2 : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n + 1).factorial : ℝ))
        (x ^ n / (n.factorial : ℝ)) x := by
      have := (hasDerivAt_pow (n + 1) x).div_const ((n + 1).factorial : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast
      field_simp
    convert ih.add h2 using 1
    unfold Ek; rw [Finset.sum_range_succ]

namespace Model

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale)

/-- The long-range part. -/
def H1 : 𝔄 := M.Hpart (M.long P)

lemma H0_add_H1 : M.H0 P.χ + M.H1 P = ∑ i, M.Φ i := by
  unfold H0 H1
  rw [M.Hpart_eq_sum_ite, M.Hpart_eq_sum_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : M.short P.χ i
  · have : ¬ M.long P i := by unfold short at h; unfold long; linarith
    simp [h, this]
  · have : M.long P i := by unfold short at h; unfold long; linarith
    simp [h, this]

lemma τ_sum {ι' : Type*} (H : 𝔄) (s : ℝ) (f : ι' → 𝔄) (T : Finset ι') :
    τ H s (∑ i ∈ T, f i) = ∑ i ∈ T, τ H s (f i) := by
  unfold τ; rw [Finset.mul_sum, Finset.sum_mul]

/-- The size parameter for the telescoping. -/
def Dsz (x : ℤ) : ℕ := x.natAbs + ∑ z ∈ M.sites, z.natAbs

def Nb (x : ℤ) : ℕ := 2 * M.Dsz x + 1

lemma natAbs_le_Dsz {x z : ℤ} (hz : z ∈ M.sites) : z.natAbs ≤ M.Dsz x := by
  unfold Dsz
  have := Finset.single_le_sum (f := fun z : ℤ => z.natAbs) (fun _ _ => Nat.zero_le _) hz
  omega

lemma cover (x c d : ℤ) (hc : c.natAbs ≤ M.Dsz x) (hd : d.natAbs ≤ M.Dsz x) :
    ∀ i, M.short P.χ i → M.S i ⊆ Λ2 c d (P.n (M.Nb x - 1)) := by
  intro i _ z hz
  have hzs := M.natAbs_le_Dsz (x := x) (M.mem_sites hz)
  have hN : M.Nb x - 1 = 2 * M.Dsz x := by unfold Nb; omega
  have hn : M.Nb x - 1 ≤ P.n (M.Nb x - 1) := by
    unfold Scale.n; have := P.one_le_Nχ; nlinarith
  have : 2 * M.Dsz x ≤ P.n (M.Nb x - 1) := by rw [← hN]; exact hn
  apply Finset.mem_union_left
  simp only [ball, Finset.mem_Icc]
  constructor <;> omega

/-- The pieces of `τ⁰_s(H₁)`. -/
def wp (x : ℤ) (k : M.ι × Fin (M.Nb x)) (s : ℝ) : 𝔄 :=
  if M.long P k.1 then M.W P (M.p k.1) (M.q k.1) (M.Φ k.1) k.2 s else 0

lemma wp_sa (x : ℤ) (k : M.ι × Fin (M.Nb x)) (s : ℝ) : IsSelfAdjoint (M.wp P x k s) := by
  unfold wp; split_ifs
  · exact M.W_sa P (M.sa _) _ _
  · exact IsSelfAdjoint.zero 𝔄

lemma W_full (x c d : ℤ) (Q : 𝔄) (hc : c.natAbs ≤ M.Dsz x) (hd : d.natAbs ≤ M.Dsz x) (s : ℝ) :
    ∑ m ∈ Finset.range (M.Nb x), M.W P c d Q m s = τ (M.H0 P.χ) s Q := by
  have hN : M.Nb x - 1 + 1 = M.Nb x := by unfold Nb; omega
  have h := M.W_telescope P c d Q s (M.Nb x - 1)
  rw [hN] at h
  rw [h]
  exact M.Pr_eq_full P c d Q _ s (M.cover P x c d hc hd)

lemma wp_sum (x : ℤ) (s : ℝ) : τ (M.H0 P.χ) s (M.H1 P) = ∑ k, M.wp P x k s := by
  unfold H1 Hpart
  rw [τ_sum, Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold wp
  split_ifs with hl
  · rw [Fin.sum_univ_eq_sum_range (fun m => M.W P (M.p i) (M.q i) (M.Φ i) m s)]
    have hp : (M.p i).natAbs ≤ M.Dsz x := M.natAbs_le_Dsz (M.mem_sites (i := i) (by simp [S]))
    have hq : (M.q i).natAbs ≤ M.Dsz x := M.natAbs_le_Dsz (M.mem_sites (i := i) (by simp [S]))
    exact (M.W_full P x _ _ _ hp hq s).symm
  · simp

/-- Total weight of the pieces. -/
def Tot (x : ℤ) : ℝ :=
  ∑ i, ∑ m ∈ Finset.range (M.Nb x), (if M.long P i then ‖M.Φ i‖ * P.cw m else 0)

lemma Tot_nonneg (x : ℤ) : 0 ≤ M.Tot P x := by
  unfold Tot
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun m _ => ?_))
  split_ifs
  · exact mul_nonneg (norm_nonneg _) (P.cw_nonneg m)
  · exact le_rfl

variable (hJ : M.PairBound P.α P.J)
  (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ P.J₀)

include hJ hsite in
/-- **Chain induction.** -/
theorem chain (x y : ℤ) (B : 𝔄) (hB : B ∈ M.loc (({y} : Finset ℤ) : Set ℤ)) (n : ℕ) :
    ∀ (a b : ℤ) (mX : ℕ) (O : 𝔄), O ∈ M.loc ((Λ2 a b (P.n mX) : Finset ℤ) : Set ℤ) →
      ∀ s, 0 ≤ s → s ≤ P.t →
      ‖LiebRobinson.comm O (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B s)‖ ≤
        ‖O‖ * ‖B‖ * (P.ω y a b mX * (2 * Ek n (2 * P.κh (M.Nb x) * s)) +
          2 * ((2 * M.Tot P x * s) ^ n / (n.factorial : ℝ))) := by
  have h0 : IsSelfAdjoint (M.H0 P.χ) := M.Hpart_sa _
  have h1 : IsSelfAdjoint (M.H1 P) := M.Hpart_sa _
  have hκ : 0 ≤ 2 * P.κh (M.Nb x) := by
    unfold Scale.κh
    have := P.L0_pos; have := P.Λ0_nonneg; have := P.Ssum_nonneg (M.Nb x)
    have : 0 ≤ P.Qc := by
      unfold Scale.Qc
      have : 0 < P.α - 1 := by linarith [P.hα]
      positivity
    positivity
  have hκ' : 0 ≤ 2 * M.Tot P x := by have := M.Tot_nonneg P x; linarith
  set κ := 2 * P.κh (M.Nb x)
  set κ' := 2 * M.Tot P x
  induction n with
  | zero =>
    intro a b mX O hO s _ _
    simp only [Ek, Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add]
    calc ‖LiebRobinson.comm O (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B s)‖
        ≤ 2 * ‖O‖ * ‖Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B s‖ := norm_comm_le _ _
      _ = ‖O‖ * ‖B‖ * (2 * 1) := by rw [norm_Bev h0 (h0.add h1)]; ring
  | succ n ih =>
    intro a b mX O hO s hs0 hst
    set X := Λ2 a b (P.n mX)
    set ωX := P.ω y a b mX
    have hωX : 0 ≤ ωX := P.ω_nonneg y a b mX
    set Bf : ℝ → ℝ := fun u => ‖O‖ * ‖B‖ * (ωX * (2 * Ek (n + 1) (κ * u)) +
      2 * ((κ' * u) ^ (n + 1) / ((n + 1).factorial : ℝ)))
    set B' : ℝ → ℝ := fun u => ‖O‖ * ‖B‖ * (ωX * (2 * (κ * Ek n (κ * u))) +
      2 * (κ' * ((κ' * u) ^ n / (n.factorial : ℝ))))
    have hBf : ∀ u, HasDerivAt Bf (B' u) u := by
      intro u
      have hE : HasDerivAt (fun u => Ek (n + 1) (κ * u)) (Ek n (κ * u) * κ) u := by
        have hl : HasDerivAt (fun u : ℝ => κ * u) κ u := by
          simpa using (hasDerivAt_id u).const_mul κ
        exact (hasDerivAt_Ek n (κ * u)).comp u hl
      have hP : HasDerivAt (fun u => (κ' * u) ^ (n + 1) / ((n + 1).factorial : ℝ))
          (κ' * ((κ' * u) ^ n / (n.factorial : ℝ))) u := by
        have := ((hasDerivAt_pow (n + 1) (κ' * u)).comp u
          ((hasDerivAt_id u).const_mul κ')).div_const ((n + 1).factorial : ℝ)
        convert this using 1
        simp only [Function.comp_def]
        rw [Nat.factorial_succ]; push_cast; field_simp
      have := ((hE.const_mul 2).const_mul ωX).add ((hP.const_mul 2))
      have := this.const_mul (‖O‖ * ‖B‖)
      convert this using 1; ring
    set meets : M.ι × Fin (M.Nb x) → Prop :=
      fun k => M.long P k.1 ∧ ¬ Disjoint (Λ2 (M.p k.1) (M.q k.1) (P.n k.2)) X
    have hcomm : ∀ k u, ¬ meets k → Commute O (M.wp P x k u) := by
      intro k u hk
      unfold wp
      split_ifs with hl
      · have hd : Disjoint (Λ2 (M.p k.1) (M.q k.1) (P.n k.2)) X := by
          by_contra h; exact hk ⟨hl, h⟩
        have hWmem := M.W_mem P (c := M.p k.1) (d := M.q k.1) (by simpa [S] using M.mem k.1)
          k.2 u
        exact (M.comm hWmem hO (Finset.disjoint_coe.mpr hd)).symm
      · exact Commute.zero_right O
    have h0B : ‖LiebRobinson.comm O B‖ ≤ Bf 0 := by
      simp only [Bf, mul_zero, Ek_zero_succ, zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero,
        add_zero]
      by_cases hy : y ∈ X
      · have hω1 : 1 ≤ ωX := by
          simp only [ωX, Scale.ω, Scale.δ]
          have hδ : min |(a : ℝ) - y| |(b : ℝ) - y| - P.n mX ≤ 0 := by
            simp only [X, Λ2, ball, Finset.mem_union, Finset.mem_Icc] at hy
            rcases hy with h | h
            · have : |(a : ℝ) - y| ≤ P.n mX := by
                have : |a - y| ≤ (P.n mX : ℤ) := by rw [abs_le]; constructor <;> omega
                exact_mod_cast this
              linarith [min_le_left |(a : ℝ) - y| |(b : ℝ) - y|]
            · have : |(b : ℝ) - y| ≤ P.n mX := by
                have : |b - y| ≤ (P.n mX : ℤ) := by rw [abs_le]; constructor <;> omega
                exact_mod_cast this
              linarith [min_le_right |(a : ℝ) - y| |(b : ℝ) - y|]
          have : P.Fd (min |(a : ℝ) - y| |(b : ℝ) - y| - P.n mX) = 1 := by
            unfold Scale.Fd; rw [if_pos (by linarith [P.L0_pos])]
          rw [this]
          have : (0 : ℝ) ≤ mX := Nat.cast_nonneg mX
          linarith
        calc ‖LiebRobinson.comm O B‖ ≤ 2 * ‖O‖ * ‖B‖ := norm_comm_le _ _
          _ ≤ ‖O‖ * ‖B‖ * (ωX * (2 * 1)) := by
              have : 0 ≤ ‖O‖ * ‖B‖ := by positivity
              nlinarith
      · have hd : Disjoint (X : Set ℤ) (({y} : Finset ℤ) : Set ℤ) := by
          rw [Finset.disjoint_coe]; simpa using hy
        rw [comm_eq_zero_of_commute (M.comm hO hB hd), norm_zero]
        have : 0 ≤ ‖O‖ * ‖B‖ := by positivity
        positivity
    have hg : ∀ u ∈ Set.Ico (0 : ℝ) s, 2 * ‖O‖ * ∑ k ∈ univ.filter meets,
        ‖LiebRobinson.comm (M.wp P x k u) (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B u)‖ ≤ B' u := by
      intro u hu
      have hu0 := hu.1
      have hut : u ≤ P.t := by linarith [hu.2]
      have hEk := Ek_nonneg n (mul_nonneg hκ hu0)
      have hfac : 0 ≤ (κ' * u) ^ n / (n.factorial : ℝ) := by
        have := mul_nonneg hκ' hu0; positivity
      -- termwise bound
      have hterm : ∀ k ∈ univ.filter meets,
          ‖LiebRobinson.comm (M.wp P x k u) (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B u)‖ ≤
            ‖M.Φ k.1‖ * P.cw k.2 * ‖B‖ * (P.ω y (M.p k.1) (M.q k.1) k.2 * (2 * Ek n (κ * u)) +
              2 * ((κ' * u) ^ n / (n.factorial : ℝ))) := by
        intro k hk
        have hl := (Finset.mem_filter.mp hk).2.1
        have hmemQ : M.Φ k.1 ∈ M.loc (({M.p k.1, M.q k.1} : Finset ℤ) : Set ℤ) := by
          simpa [S] using M.mem k.1
        have hWmem := M.W_mem P hmemQ k.2 u
        have hIH := ih (M.p k.1) (M.q k.1) k.2 _ hWmem u hu0 hut
        have hWn := M.W_norm P hmemQ hJ hsite k.2 hu0 hut
        unfold wp; rw [if_pos hl]
        have : 0 ≤ ‖B‖ * (P.ω y (M.p k.1) (M.q k.1) k.2 * (2 * Ek n (κ * u)) +
            2 * ((κ' * u) ^ n / (n.factorial : ℝ))) := by
          have := P.ω_nonneg y (M.p k.1) (M.q k.1) k.2
          positivity
        calc _ ≤ _ := hIH
          _ = ‖M.W P (M.p k.1) (M.q k.1) (M.Φ k.1) k.2 u‖ * (‖B‖ *
              (P.ω y (M.p k.1) (M.q k.1) k.2 * (2 * Ek n (κ * u)) +
                2 * ((κ' * u) ^ n / (n.factorial : ℝ)))) := by ring
          _ ≤ ‖M.Φ k.1‖ * P.cw k.2 * (‖B‖ *
              (P.ω y (M.p k.1) (M.q k.1) k.2 * (2 * Ek n (κ * u)) +
                2 * ((κ' * u) ^ n / (n.factorial : ℝ)))) := by gcongr
          _ = _ := by ring
      -- the two sums
      have hrep := M.rep P y hJ (M.Nb x) a b mX
      have hS1 : ∑ k ∈ univ.filter meets, ‖M.Φ k.1‖ * P.cw k.2 *
          P.ω y (M.p k.1) (M.q k.1) k.2 ≤ P.κh (M.Nb x) * ωX := by
        refine le_trans (le_of_eq ?_) hrep
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_eq_sum_range (fun m => if M.long P i ∧
          ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) X
          then ‖M.Φ i‖ * P.cw m * P.ω y (M.p i) (M.q i) m else 0)]
      have hS2 : ∑ k ∈ univ.filter meets, ‖M.Φ k.1‖ * P.cw k.2 ≤ M.Tot P x := by
        unfold Tot
        calc ∑ k ∈ univ.filter meets, ‖M.Φ k.1‖ * P.cw k.2
            ≤ ∑ k : M.ι × Fin (M.Nb x), (if M.long P k.1 then ‖M.Φ k.1‖ * P.cw k.2 else 0) := by
              rw [Finset.sum_filter]
              apply Finset.sum_le_sum
              intro k _
              by_cases hk : meets k
              · rw [if_pos hk, if_pos hk.1]
              · rw [if_neg hk]; split_ifs
                · exact mul_nonneg (norm_nonneg _) (P.cw_nonneg _)
                · exact le_rfl
          _ = _ := by
              rw [Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro i _
              rw [Fin.sum_univ_eq_sum_range (fun m => if M.long P i then
                ‖M.Φ i‖ * P.cw m else 0)]
      calc 2 * ‖O‖ * ∑ k ∈ univ.filter meets,
            ‖LiebRobinson.comm (M.wp P x k u) (Bev (M.H0 P.χ) (M.H0 P.χ + M.H1 P) B u)‖
          ≤ 2 * ‖O‖ * ∑ k ∈ univ.filter meets,
            ‖M.Φ k.1‖ * P.cw k.2 * ‖B‖ * (P.ω y (M.p k.1) (M.q k.1) k.2 * (2 * Ek n (κ * u)) +
              2 * ((κ' * u) ^ n / (n.factorial : ℝ))) := by
            gcongr with k hk; exact hterm k hk
        _ = 2 * ‖O‖ * ‖B‖ * ((2 * Ek n (κ * u)) * ∑ k ∈ univ.filter meets,
              ‖M.Φ k.1‖ * P.cw k.2 * P.ω y (M.p k.1) (M.q k.1) k.2 +
            (2 * ((κ' * u) ^ n / (n.factorial : ℝ))) * ∑ k ∈ univ.filter meets,
              ‖M.Φ k.1‖ * P.cw k.2) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
              Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ 2 * ‖O‖ * ‖B‖ * ((2 * Ek n (κ * u)) * (P.κh (M.Nb x) * ωX) +
            (2 * ((κ' * u) ^ n / (n.factorial : ℝ))) * M.Tot P x) := by
            gcongr
        _ = B' u := by simp only [B', κ, κ']; ring
    exact ns_bound h0 h1 B O (M.wp P x) (M.wp_sa P x) (M.wp_sum P x) meets hcomm Bf B' hBf s hs0
      h0B (fun u hu => by convert hg u hu)

end Model

end TwoBody
