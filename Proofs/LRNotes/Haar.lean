import LRNotes.Depol
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The depolarizing maps exist: averages over local unitaries

For each site `y` let `μ y` be a probability measure carried by the unitaries of `L y` (the Haar
measure on `𝒰[𝒜_y]` is the case of the notes). Then `𝔼_y[C] := ∫ U C U^† dμ_y(U)` satisfies all
the axioms of `Depol`, provided that operators at distinct sites commute.
-/

open LiebRobinson MeasureTheory

noncomputable section

namespace LRNotes

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [MeasurableSpace 𝔄] [BorelSpace 𝔄]
  [SecondCountableTopology 𝔄]

/-- `𝔼_y[C] = ∫ U C U^† dμ_y(U)`. -/
def haarE (μ : ℤ → Measure 𝔄) (y : ℤ) (C : 𝔄) : 𝔄 := ∫ U, U * C * star U ∂(μ y)

variable (L : ℤ → Set 𝔄) (μ : ℤ → Measure 𝔄) [hprob : ∀ y, IsProbabilityMeasure (μ y)]
  (hsupp : ∀ y, ∀ᵐ U ∂(μ y), U ∈ unitary 𝔄 ∧ U ∈ L y)
  (hcomm : ∀ y y', y ≠ y' → ∀ a ∈ L y, ∀ b ∈ L y', Commute a b)

include hsupp in
lemma haar_integrable (y : ℤ) (C : 𝔄) : Integrable (fun U => U * C * star U) (μ y) := by
  refine Integrable.of_bound (C := ‖C‖) ?_ ?_
  · exact (by fun_prop : Continuous (fun U : 𝔄 => U * C * star U)).aestronglyMeasurable
  · filter_upwards [hsupp y] with U hU
    rw [norm_conj_unitary hU.1 (Unitary.star_mem hU.1)]

omit [MeasurableSpace 𝔄] [BorelSpace 𝔄] [SecondCountableTopology 𝔄] in
lemma norm_le_one_of_unitary {U : 𝔄} (hU : U ∈ unitary 𝔄) : ‖U‖ ≤ 1 := by
  by_cases h : Nontrivial 𝔄
  · rw [CStarRing.norm_of_mem_unitary hU]
  · rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one

include hsupp hcomm in
/-- The Haar-type averages form a depolarizing family. -/
def haarDepol : Depol L where
  E := haarE μ
  map_sub := fun y C D => by
    unfold haarE
    rw [← integral_sub (haar_integrable L μ hsupp y C) (haar_integrable L μ hsupp y D)]
    congr 1; ext U; noncomm_ring
  contr := fun y C => by
    unfold haarE
    have h := norm_integral_le_of_norm_le_const (μ := μ y) (C := ‖C‖)
      (f := fun U => U * C * star U) (by
        filter_upwards [hsupp y] with U hU
        rw [norm_conj_unitary hU.1 (Unitary.star_mem hU.1)])
    simpa [measure_univ] using h
  close := fun y C ε hε hC => by
    unfold haarE
    have hint := haar_integrable L μ hsupp y C
    have hC' : ∫ U, U * C * star U ∂(μ y) - C = ∫ U, (U * C * star U - C) ∂(μ y) := by
      rw [integral_sub hint (integrable_const C)]
      simp
    rw [hC']
    have h := norm_integral_le_of_norm_le_const (μ := μ y) (C := ε)
      (f := fun U => U * C * star U - C) (by
        filter_upwards [hsupp y] with U hU
        have hUs : U * star U = 1 := Unitary.mul_star_self_of_mem hU.1
        have heq : U * C * star U - C = comm U C * star U := by
          unfold LiebRobinson.comm
          calc U * C * star U - C = U * C * star U - C * (U * star U) := by rw [hUs, mul_one]
            _ = (U * C - C * U) * star U := by noncomm_ring
        rw [heq]
        calc ‖comm U C * star U‖ ≤ ‖comm U C‖ * ‖star U‖ := norm_mul_le _ _
          _ ≤ (ε * ‖U‖) * 1 := by
              gcongr
              · exact hC U hU.2
              · exact norm_le_one_of_unitary (Unitary.star_mem hU.1)
          _ ≤ ε * 1 * 1 := by gcongr; exact norm_le_one_of_unitary hU.1
          _ = ε := by ring)
    simpa [measure_univ] using h
  left := fun y y' u C hne hu => by
    unfold haarE
    have h1 : ∫ U, U * (u * C) * star U ∂(μ y) = ∫ U, u * (U * C * star U) ∂(μ y) := by
      apply integral_congr_ae
      filter_upwards [hsupp y] with U hU
      have hc : U * u = u * U := (hcomm y y' hne U hU.2 u hu).eq
      show U * (u * C) * star U = u * (U * C * star U)
      calc U * (u * C) * star U = (U * u) * C * star U := by noncomm_ring
        _ = (u * U) * C * star U := by rw [hc]
        _ = u * (U * C * star U) := by noncomm_ring
    rw [h1]
    exact (ContinuousLinearMap.mul ℂ 𝔄 u).integral_comp_comm (haar_integrable L μ hsupp y C)
  right := fun y y' u C hne hu => by
    unfold haarE
    have h1 : ∫ U, U * (C * u) * star U ∂(μ y) = ∫ U, (U * C * star U) * u ∂(μ y) := by
      apply integral_congr_ae
      filter_upwards [hsupp y] with U hU
      have hc : U * u = u * U := (hcomm y y' hne U hU.2 u hu).eq
      have hsU : star U * U = 1 := Unitary.star_mul_self_of_mem hU.1
      have hUs : U * star U = 1 := Unitary.mul_star_self_of_mem hU.1
      have hc' : u * star U = star U * u := by
        calc u * star U = star U * U * u * star U := by rw [hsU, one_mul]
          _ = star U * (U * u) * star U := by noncomm_ring
          _ = star U * (u * U) * star U := by rw [hc]
          _ = star U * u * (U * star U) := by noncomm_ring
          _ = star U * u := by rw [hUs, mul_one]
      show U * (C * u) * star U = U * C * star U * u
      calc U * (C * u) * star U = U * C * (u * star U) := by noncomm_ring
        _ = U * C * (star U * u) := by rw [hc']
        _ = U * C * star U * u := by noncomm_ring
    rw [h1]
    exact ((ContinuousLinearMap.mul ℂ 𝔄).flip u).integral_comp_comm
      (haar_integrable L μ hsupp y C)

end LRNotes
