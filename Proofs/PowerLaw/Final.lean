import PowerLaw.Induction

/-!
# (B16): the Lieb–Robinson bound for power-law interactions in 1D

`‖[A, τ_t(B)]‖ ≤ C ‖A‖‖B‖ min{2, e^{v|t| - r^{1-σ}} + (1+|t|)^{(2-σ)/(1-σ)} / r^{σ(α-1)}}`
for single-site `A`, `B` at distance `r`, with `v = 4 e J₀`. The constant `C = Cpl σ α J₀ J`
depends only on `σ, α, J₀, J`; it does not depend on the volume, the operators, or `t`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace PowerLaw

open LiebRobinson

/-- The constant in (B16) (explicit; see `Params.CT`). -/
def Cpl (σ α J₀ J : ℝ) : ℝ :=
  let v := 4 * Real.exp 1 * J₀
  let β := σ * (α - 1)
  let k := ⌈β / (1 - σ)⌉₊
  let c₁ : ℝ := 4 * (k.factorial : ℝ) * 2 ^ k
  let q := 1 / (1 - σ)
  let cL := (1 + 2 * v) ^ q + (1 + 16 * J / (β - 1)) ^ (1 / (β - 1)) + 1
  max 4 (16 * J * (2 * cL + 2 + c₁ / (β - 1)))

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {ι : Type*} [Fintype ι]

/-- **(B16).** Lieb–Robinson bound for power-law interactions in one dimension. -/
theorem lieb_robinson_powerLaw (loc : Set ℤ → Set 𝔄)
    (hloc : ∀ (P Q : Set ℤ) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (hneg : ∀ (Q : Set ℤ) (a : 𝔄), a ∈ loc Q → -a ∈ loc Q)
    (Φ : ι → 𝔄) (S : ι → Finset ℤ) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty) (hS2 : ∀ i, (S i).card ≤ 2) (hΦ : ∀ i, Φ i ∈ loc (S i))
    (α σ J₀ J : ℝ) (hα : 2 < α) (hσ : 2 / α < σ) (hσ1 : σ < 1) (hJ₀ : 0 ≤ J₀) (hJ : 0 ≤ J)
    (hnorm : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ S i), ‖Φ i‖ ≤ J₀)
    (htail : ∀ z (R : ℝ), 1 ≤ R →
      ∑ i ∈ univ.filter (fun i => z ∈ S i ∧ R < dm (S i)), ‖Φ i‖ ≤ J * R ^ (1 - α))
    (A B : 𝔄) (x y : ℤ) (hxy : x ≠ y) (hA : A ∈ loc {x}) (hB : B ∈ loc {y}) (t : ℝ) :
    ‖comm A (τ (∑ i, Φ i) t B)‖ ≤ Cpl σ α J₀ J * ‖A‖ * ‖B‖ *
      min 2 (Real.exp (4 * Real.exp 1 * J₀ * |t| - |(x : ℝ) - y| ^ (1 - σ)) +
        (1 + |t|) ^ ((2 - σ) / (1 - σ)) / |(x : ℝ) - y| ^ (σ * (α - 1))) := by
  have hα0 : 0 < α := by linarith
  have hσ0 : 0 < σ := lt_trans (by positivity) hσ
  have hσα : 2 < σ * α := by rwa [div_lt_iff₀ hα0] at hσ
  have hv : 0 ≤ 4 * Real.exp 1 * J₀ := by positivity
  let P : Params := ⟨σ, α, J, 4 * Real.exp 1 * J₀, hσ0, hσ1, hσα, hJ, hv⟩
  have hCpl : Cpl σ α J₀ J = max 4 P.CT := rfl
  set ρ := nd y x with hρdef
  have hρr : (ρ : ℝ) = |(x : ℝ) - y| := nd_cast y x
  have hρ0 : ρ ≠ 0 := by
    intro h; apply hxy; simp only [hρdef, nd, Int.natAbs_eq_zero] at h; omega
  -- the bound for `Ψ = ±Φ` at nonnegative times
  have key : ∀ (Ψ : ι → 𝔄), (∀ i, IsSelfAdjoint (Ψ i)) → (∀ i, Ψ i ∈ loc (S i)) →
      (∀ i, ‖Ψ i‖ = ‖Φ i‖) → ∀ s : ℝ, 0 ≤ s →
      ‖comm A (τ (∑ i, Ψ i) s B)‖ ≤ ‖A‖ * ‖B‖ * P.G ρ s := by
    intro Ψ hsaΨ hΨ hnΨ s hs
    set Rbig : ℝ := ∑ i, dm (S i)
    have htr : (fun i => trunc Ψ S Rbig i) = Ψ := by
      funext i
      have : dm (S i) ≤ Rbig :=
        Finset.single_le_sum (f := fun i => dm (S i)) (fun j _ => Metric.diam_nonneg)
          (Finset.mem_univ i)
      simp [trunc, this]
    have h := bootstrap_bound P loc hloc Ψ S hsaΨ hne hS2 hΨ J₀ hJ₀ rfl
      (fun z => by simpa [hnΨ] using hnorm z) (fun z R hR => by simpa [hnΨ] using htail z R hR)
      _ Rbig rfl y {x} (by simp) A B (by simpa using hA) hB ρ (by simp [hρdef]) s hs
    rwa [htr] at h
  have hGt : ‖comm A (τ (∑ i, Φ i) t B)‖ ≤ ‖A‖ * ‖B‖ * P.G ρ |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; exact key Φ hsa hΦ (fun _ => rfl) t ht
    · have h := key (fun i => -Φ i) (fun i => (hsa i).neg) (fun i => hneg _ _ (hΦ i))
        (fun i => norm_neg _) (-t) (by linarith)
      have hτ : τ (∑ i, -Φ i) (-t) B = τ (∑ i, Φ i) t B := by
        rw [Finset.sum_neg_distrib]; exact τ_neg_H _ t B
      rw [hτ] at h; rwa [abs_of_nonpos ht]
  -- from `G` to the stated form
  have hT := P.T_le_poly (abs_nonneg t)
  have hq : 1 + P.q = (2 - σ) / (1 - σ) := by
    show 1 + 1 / (1 - σ) = (2 - σ) / (1 - σ)
    have : 1 - σ ≠ 0 := by linarith
    field_simp; ring
  rw [hq] at hT
  have hC4 : 4 ≤ max 4 P.CT := le_max_left _ _
  have hCT : P.CT ≤ max 4 P.CT := le_max_right _ _
  set C := max 4 P.CT
  set E := Real.exp (4 * Real.exp 1 * J₀ * |t| - |(x : ℝ) - y| ^ (1 - σ))
  set Y := (1 + |t|) ^ ((2 - σ) / (1 - σ))
  have hρpos : (0 : ℝ) < ρ := by exact_mod_cast Nat.pos_of_ne_zero hρ0
  have hpow : (ρ : ℝ) ^ (-P.β) = 1 / |(x : ℝ) - y| ^ (σ * (α - 1)) := by
    rw [rpow_neg hρpos.le, ← hρr, one_div]; rfl
  have hGform : P.G ρ |t| ≤ C * min 2 (E + Y / |(x : ℝ) - y| ^ (σ * (α - 1))) := by
    simp only [Params.G, hρ0, ↓reduceIte]
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hY0 : 0 ≤ Y := by positivity
    have hr0 : 0 ≤ 1 / |(x : ℝ) - y| ^ (σ * (α - 1)) := by positivity
    have hinner : 4 * Real.exp (P.v * |t| - (ρ : ℝ) ^ (1 - P.σ)) + P.T |t| * (ρ : ℝ) ^ (-P.β)
        ≤ C * (E + Y / |(x : ℝ) - y| ^ (σ * (α - 1))) := by
      have e1 : Real.exp (P.v * |t| - (ρ : ℝ) ^ (1 - P.σ)) = E := by
        simp only [E, hρr]; rfl
      rw [e1, hpow, mul_add]
      have h1 : 4 * E ≤ C * E := by gcongr
      have h2 : P.T |t| * (1 / |(x : ℝ) - y| ^ (σ * (α - 1))) ≤
          C * (Y / |(x : ℝ) - y| ^ (σ * (α - 1))) := by
        rw [div_eq_mul_one_div Y]
        calc P.T |t| * (1 / |(x : ℝ) - y| ^ (σ * (α - 1)))
            ≤ (P.CT * Y) * (1 / |(x : ℝ) - y| ^ (σ * (α - 1))) := by gcongr
          _ ≤ (C * Y) * (1 / |(x : ℝ) - y| ^ (σ * (α - 1))) := by gcongr
          _ = _ := by ring
      linarith
    have hC1 : 1 ≤ C := by linarith
    rw [mul_min_of_nonneg _ _ (by linarith)]
    apply le_min
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) hinner
  rw [hCpl]
  calc ‖comm A (τ (∑ i, Φ i) t B)‖ ≤ ‖A‖ * ‖B‖ * P.G ρ |t| := hGt
    _ ≤ ‖A‖ * ‖B‖ * (C * min 2 (E + Y / |(x : ℝ) - y| ^ (σ * (α - 1)))) := by gcongr
    _ = _ := by ring

end PowerLaw
