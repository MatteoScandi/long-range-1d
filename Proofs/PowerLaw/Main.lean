import PowerLaw.Duhamel
import PowerLaw.Analysis

/-!
# Lieb–Robinson bound for power-law interactions in one dimension (B16)

Setting: sites `ℤ`, a C*-algebra `𝔄` with localisation `loc` (disjoint supports commute, and
local sets are closed under negation), and a finite interaction `Φ i ∈ loc (S i)`, self-adjoint,
with `|S i| ≤ 2`. Hypotheses:
* `∑_{i ∋ z} ‖Φ i‖ ≤ J₀` for every site `z`;
* tail bound `∑_{i ∋ z, diam S i > R} ‖Φ i‖ ≤ J R^{1-α}` for all `R ≥ 1`. For pair couplings
  `‖h_{xy}‖ ≲ |x-y|^{-α}`, this is what one gets.
Conclusion, for single-site `A`, `B` at distance `r ≥ 1`, all `t`, and `2/α < σ < 1`:
`‖[A, τ_t B]‖ ≤ C ‖A‖‖B‖ min{2, e^{v|t| - r^{1-σ}} + (1+|t|)^{(2-σ)/(1-σ)} / r^{σ(α-1)}}`,
with `v = 4e J₀` and `C` depending only on `α, σ, J₀, J`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace PowerLaw

open LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {ι : Type*} [Fintype ι]

/-- Lattice distance on `ℤ`. -/
def nd (x z : ℤ) : ℕ := (x - z).natAbs

/-- Diameter of a finite set of sites. -/
def dm (S : Finset ℤ) : ℝ := Metric.diam (S : Set ℤ)

/-- The interaction truncated to terms of diameter `≤ R`. -/
def trunc (Ψ : ι → 𝔄) (S : ι → Finset ℤ) (R : ℝ) : ι → 𝔄 :=
  fun i => if dm (S i) ≤ R then Ψ i else 0

lemma nd_cast (x z : ℤ) : ((nd x z : ℕ) : ℝ) = |(z : ℝ) - x| := by
  unfold nd
  rw [Nat.cast_natAbs, abs_sub_comm]; push_cast; rfl

/-- **Short-range input.** If every nonzero term has diameter `≤ R'`, then
`‖[O, τ_t A]‖ ≤ 4 ‖O‖ ‖A‖ e^{vt - ρ/R'}` with `v = 4 e J₀`. -/
lemma short_range (loc : Set ℤ → Set 𝔄)
    (hloc : ∀ (P Q : Set ℤ) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (Ψ : ι → 𝔄) (S : ι → Finset ℤ) (hsa : ∀ i, IsSelfAdjoint (Ψ i))
    (hne : ∀ i, (S i).Nonempty) (hS2 : ∀ i, (S i).card ≤ 2)
    (hcomm : ∀ i (a : 𝔄) (Q : Set ℤ), a ∈ loc Q → Disjoint (S i : Set ℤ) Q → Commute (Ψ i) a)
    (hΨΨ : ∀ i j, Disjoint (S j) (S i) → Commute (Ψ j) (Ψ i))
    (J₀ : ℝ) (hJ₀ : 0 ≤ J₀) (hnorm : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ S i), ‖Ψ i‖ ≤ J₀)
    (R' : ℝ) (hR' : 1 ≤ R') (hrange : ∀ i, R' < dm (S i) → Ψ i = 0)
    (x : ℤ) (Z : Finset ℤ) (hZ : Z.card ≤ 2) (O A : 𝔄) (hO : O ∈ loc Z) (hA : A ∈ loc {x})
    (ρ : ℕ) (hρ1 : 1 ≤ ρ) (hρ : ∀ z ∈ Z, ρ ≤ nd x z) (t : ℝ) (ht : 0 ≤ t) :
    ‖comm O (τ (∑ i, Ψ i) t A)‖ ≤
      ‖O‖ * ‖A‖ * (4 * Real.exp (4 * Real.exp 1 * J₀ * t - ρ / R')) := by
  set μ := 1 / R' with hμ
  have hμ0 : 0 ≤ μ := by positivity
  set K := 2 * Real.exp 1 * J₀ with hK
  have hK0 : 0 ≤ K := by positivity
  have hxZ : x ∉ Z := by
    intro hx; have := hρ x hx; simp [nd] at this; omega
  have hwt : ∀ z, ∑ j ∈ univ.filter (fun j => z ∈ S j), wt Ψ S μ j ≤ K := by
    intro z
    calc ∑ j ∈ univ.filter (fun j => z ∈ S j), wt Ψ S μ j
        ≤ ∑ j ∈ univ.filter (fun j => z ∈ S j), 2 * Real.exp 1 * ‖Ψ j‖ := by
          apply Finset.sum_le_sum
          intro j _
          unfold wt
          by_cases h0 : Ψ j = 0
          · simp [h0]
          · have hd : dm (S j) ≤ R' := by
              by_contra h; exact h0 (hrange j (lt_of_not_ge h))
            have he : Real.exp (μ * diam (S j : Set ℤ)) ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              rw [hμ, one_div_mul_eq_div, div_le_one (by linarith)]
              exact hd
            have hc : ((S j).card : ℝ) ≤ 2 := by exact_mod_cast hS2 j
            calc ‖Ψ j‖ * ((S j).card : ℝ) * Real.exp (μ * diam (S j : Set ℤ))
                ≤ ‖Ψ j‖ * 2 * Real.exp 1 := by gcongr
              _ = 2 * Real.exp 1 * ‖Ψ j‖ := by ring
      _ = 2 * Real.exp 1 * ∑ j ∈ univ.filter (fun j => z ∈ S j), ‖Ψ j‖ := by
          rw [Finset.mul_sum]
      _ ≤ K := by rw [hK]; gcongr; exact hnorm z
  have hLR := lieb_robinson_pos Ψ S hsa hne hΨΨ μ K hμ0 hK0 (fun z => by convert hwt z) O A Z {x}
    (fun j hd => hcomm j O Z hO (Finset.disjoint_coe.mpr hd))
    (fun j hd => hcomm j A {x} hA (by simpa using hd)) t ht
  have hOA : comm O A = 0 := by
    apply comm_eq_zero_of_commute
    exact hloc Z {x} O A hO hA (by simpa using hxZ)
  rw [hOA, norm_zero, zero_add] at hLR
  have hsum : ∑ z ∈ Z, Real.exp (-(μ * infDist z ((({x} : Finset ℤ)) : Set ℤ))) ≤
      2 * Real.exp (-(ρ / R')) := by
    calc ∑ z ∈ Z, Real.exp (-(μ * infDist z ((({x} : Finset ℤ)) : Set ℤ)))
        ≤ ∑ _z ∈ Z, Real.exp (-(ρ / R')) := by
          apply Finset.sum_le_sum
          intro z hz
          apply Real.exp_le_exp.mpr
          rw [Finset.coe_singleton, infDist_singleton, Int.dist_eq, ← nd_cast]
          have : (ρ : ℝ) ≤ nd x z := by exact_mod_cast hρ z hz
          rw [hμ, neg_le_neg_iff, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right this (by linarith)
      _ = Z.card * Real.exp (-(ρ / R')) := by simp
      _ ≤ 2 * Real.exp (-(ρ / R')) := by
          gcongr; exact_mod_cast hZ
  have hexp : Real.exp (2 * K * t) - 1 ≤ Real.exp (4 * Real.exp 1 * J₀ * t) := by
    have : 2 * K * t = 4 * Real.exp 1 * J₀ * t := by rw [hK]; ring
    rw [this]; linarith
  have hnn : 0 ≤ Real.exp (2 * K * t) - 1 := by
    have : 0 ≤ 2 * K * t := by positivity
    linarith [Real.one_le_exp this]
  calc ‖comm O (τ (∑ i, Ψ i) t A)‖
      ≤ 2 * ‖O‖ * ‖A‖ * (Real.exp (2 * K * t) - 1) *
          ∑ z ∈ Z, Real.exp (-(μ * infDist z ((({x} : Finset ℤ)) : Set ℤ))) := hLR
    _ ≤ 2 * ‖O‖ * ‖A‖ * Real.exp (4 * Real.exp 1 * J₀ * t) * (2 * Real.exp (-(ρ / R'))) := by
        gcongr
    _ = ‖O‖ * ‖A‖ * (4 * Real.exp (4 * Real.exp 1 * J₀ * t - ρ / R')) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring

/-- Sites at a given distance from `x`: a sum over sites is at most twice a sum over distances. -/
lemma sum_sites_le (g : ℕ → ℝ) (B : ℝ)
    (hB : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ B) (x : ℤ) (W : Finset ℤ) :
    ∑ z ∈ W, g (nd x z) ≤ 2 * B := by
  rw [← Finset.sum_filter_add_sum_filter_not W (fun z => x ≤ z)]
  have h1 : ∑ z ∈ W.filter (fun z => x ≤ z), g (nd x z) ≤ B := by
    rw [← Finset.sum_image (f := g) (g := nd x)]
    · exact hB _
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only [nd] at hab; omega
  have h2 : ∑ z ∈ W.filter (fun z => ¬ x ≤ z), g (nd x z) ≤ B := by
    rw [← Finset.sum_image (f := g) (g := nd x)]
    · exact hB _
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only [nd] at hab; omega
  linarith

end PowerLaw
