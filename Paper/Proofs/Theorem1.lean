import Paper.Statements.Theorem1

open scoped Matrix.Norms.L2Operator

namespace Publication

/-- Proof certificate for **Theorem 1** (`\label{thm:timeEvDeco}`). -/
theorem theorem1 : Theorem1Statement := by
  intro A _ _ _ 𝔄 ξ hξ Λ F hF R h hloc M hM S Q hQ z m
  refine ⟨fun w => ⟨Thm1.B_entire (Thm1.pξ_lt_one hξ) w,
      Thm1.Bξℂ_analyticAt hξ w, Thm1.Bξℂ_zero ξ⟩,
    Thm1.timeEvDeco_tau 𝔄 hξ Λ F hF h hloc M hM S Q hQ z,
    Thm1.thm1_B_local 𝔄 Λ F R h hloc S Q hQ z m,
    fun hm => ⟨Thm1.timeEvDeco_Delta 𝔄 hξ Λ F hF h hloc M hM S Q hQ z m hm,
      fun hS => Thm1.timeEvDeco_Delta' 𝔄 hξ Λ F hF h hloc M hM S hS Q hQ z m hm⟩,
    Thm1.timeEvDeco_Gamma 𝔄 hξ Λ F hF R h hloc M hM S Q hQ z m,
    fun hS => Thm1.timeEvDeco_Gamma' 𝔄 hξ Λ F hF R h hloc M hM S hS Q hQ z m⟩

/-- Proof certificate for the **entire infinite-volume thermodynamic limit**
`τ_z^{[-L,L]}(Q) → τ_z^∞(Q)` (**Theorem 1 & Appendix A**, `\label{app:kBodiesExp}`). -/
theorem theorem1_thermodynamic_limit : Theorem1ThermodynamicLimitStatement := by
  intro A _ _ _ 𝔄 k hk ξ hξ Φ hloc M hM S hS Q hQ
  exact KBody.kbody_thermodynamic_limit 𝔄 k hk hξ Φ hloc M hM S hS Q hQ

/-- Concrete quantum spin-chain realization of `Thm1.QuasiLocal` on the complex qubit matrix
algebra `Matrix (Thm3.B Λ) (Thm3.B Λ) ℂ`, witnessing that every site occupation operator
`Nopℂ Λ x = |1⟩⟨1|_x` lies in the local subalgebra at `{x}`. -/
theorem theorem1_concrete_spin_chain (Λ : Finset ℤ) (x : ℤ) :
    Thm3.Nopℂ Λ x ∈ (Thm3.spinChainQuasiLocal Λ).L {x} :=
  Thm3.Nopℂ_mem_spinChainQuasiLocal Λ x

end Publication
