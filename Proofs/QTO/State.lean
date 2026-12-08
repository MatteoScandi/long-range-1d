import QTO.Loc3

/-!
# Positive functionals

A positive linear functional `φ` on a unital C*-algebra satisfies `|φ(X)| ≤ 2 φ(𝟙) ‖X‖`
(the factor `2` comes from splitting into real and imaginary parts; it is irrelevant here). In
particular `ρ_H` is a continuous state.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- Positive linear functionals. -/
structure PosFun (𝔄 : Type*) [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] where
  toLin : 𝔄 →ₗ[ℂ] ℂ
  pos' : ∀ X : 𝔄, 0 ≤ X → ∃ r : ℝ, 0 ≤ r ∧ toLin X = r

namespace PosFun

instance : CoeFun (PosFun 𝔄) (fun _ => 𝔄 → ℂ) := ⟨fun φ => φ.toLin⟩

variable (φ : PosFun 𝔄)

lemma pos {X : 𝔄} (h : 0 ≤ X) : ∃ r : ℝ, 0 ≤ r ∧ φ X = r := φ.pos' X h

/-- `φ(𝟙)` as a real number. -/
def one : ℝ := (φ 1).re

lemma one_eq : φ 1 = φ.one := by
  obtain ⟨r, -, hr⟩ := φ.pos (zero_le_one' 𝔄)
  rw [one, hr, Complex.ofReal_re]

lemma one_nonneg : 0 ≤ φ.one := by
  obtain ⟨r, hr0, hr⟩ := φ.pos (zero_le_one' 𝔄)
  rw [one, hr, Complex.ofReal_re]; exact hr0

lemma map_sc (r : ℝ) : φ (sc r) = r * φ.one := by
  rw [sc_eq_smul, ← Complex.coe_smul, φ.toLin.map_smul, smul_eq_mul]
  rw [φ.one_eq]

/-- Self-adjoint elements: real values bounded by `φ(𝟙) ‖X‖`. -/
lemma sa_bound {X : 𝔄} (hX : IsSelfAdjoint X) :
    ∃ r : ℝ, φ X = r ∧ |r| ≤ φ.one * ‖X‖ := by
  have h1 : 0 ≤ X - sc (-‖X‖) := sub_nonneg.mpr (sc_neg_norm_le hX)
  have h2 : 0 ≤ sc ‖X‖ - X := sub_nonneg.mpr (le_sc_norm hX)
  obtain ⟨r, hr0, hr⟩ := φ.pos h1
  obtain ⟨s, hs0, hs⟩ := φ.pos h2
  have e1 : φ (X - sc (-‖X‖)) = φ X + ‖X‖ * φ.one := by
    rw [φ.toLin.map_sub]; change φ X - φ (sc (-‖X‖)) = _; rw [φ.map_sc]; push_cast; ring
  have e2 : φ (sc ‖X‖ - X) = ‖X‖ * φ.one - φ X := by
    rw [φ.toLin.map_sub]; change φ (sc ‖X‖) - φ X = _; rw [φ.map_sc]
  have v1 : φ X = ((r - ‖X‖ * φ.one : ℝ) : ℂ) := by
    have := hr.symm.trans e1; push_cast; rw [this]; ring
  have v2 : φ X = ((‖X‖ * φ.one - s : ℝ) : ℂ) := by
    have := hs.symm.trans e2; push_cast; rw [this]; ring
  have h3 : r - ‖X‖ * φ.one = ‖X‖ * φ.one - s := by exact_mod_cast v1.symm.trans v2
  refine ⟨r - ‖X‖ * φ.one, v1, ?_⟩
  rw [abs_le]; constructor <;> nlinarith [φ.one_nonneg, norm_nonneg X]

/-- **Boundedness.** `|φ(X)| ≤ 2 φ(𝟙) ‖X‖`. -/
lemma norm_le (X : 𝔄) : ‖φ X‖ ≤ 2 * φ.one * ‖X‖ := by
  obtain ⟨a, b, ha, hb, hna, hnb, rfl⟩ := PMap.re_im X
  obtain ⟨r, hr, hr1⟩ := φ.sa_bound ha
  obtain ⟨s, hs, hs1⟩ := φ.sa_bound hb
  have e : φ (a + Complex.I • b) = r + Complex.I * s := by
    rw [φ.toLin.map_add, φ.toLin.map_smul, smul_eq_mul]
    change φ a + Complex.I * φ b = _; rw [hr, hs]
  rw [e]
  have h0 := φ.one_nonneg
  calc ‖(r : ℂ) + Complex.I * s‖ ≤ ‖(r : ℂ)‖ + ‖Complex.I * s‖ := norm_add_le _ _
    _ = |r| + |s| := by simp [Complex.norm_real]
    _ ≤ φ.one * ‖a + Complex.I • b‖ + φ.one * ‖a + Complex.I • b‖ := by
        have := mul_le_mul_of_nonneg_left hna h0
        have := mul_le_mul_of_nonneg_left hnb h0
        linarith
    _ = _ := by ring

lemma continuous : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ.toLin (2 * φ.one) φ.norm_le

end PosFun

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- `ρ_H` as a positive functional. -/
def rhoHf : PosFun 𝔄 where
  toLin :=
    { toFun := q.rhoH hS hTH
      map_add' := q.rhoH_add hS hTH
      map_smul' := q.rhoH_smul hS hTH }
  pos' := fun _ hX => q.rhoH_nonneg hS hTH hX

lemma rhoHf_apply (X : 𝔄) : q.rhoHf hS hTH X = q.rhoH hS hTH X := rfl

lemma rhoHf_one : (q.rhoHf hS hTH).one = 1 := by
  simp [PosFun.one, rhoHf_apply, q.rhoH_one hS hTH]

/-- `|ρ_H(X)| ≤ 2‖X‖`. -/
lemma norm_rhoH_le (X : 𝔄) : ‖q.rhoH hS hTH X‖ ≤ 2 * ‖X‖ := by
  have := (q.rhoHf hS hTH).norm_le X
  rwa [q.rhoHf_one, mul_one] at this

lemma rhoH_continuous : Continuous (q.rhoH hS hTH) := (q.rhoHf hS hTH).continuous

/-- `ρ_H(L^n X) = μ^n ρ_H(X)`. -/
lemma rhoH_Lit (n : ℕ) (X : 𝔄) : q.rhoH hS hTH (q.Lit n X) = q.mu ^ n * q.rhoH hS hTH X := by
  induction n generalizing X with
  | zero => simp [Lit_zero]
  | succ n ih => rw [Lit_succ', q.rhoH_L, ih, pow_succ]; ring

end QBPType

end QTO
