import QTO.Main

/-!
# Non-vacuity

The hypotheses of `thermodynamic_limit` are simultaneously satisfiable: a (trivial) model on
`𝔄 = ℂ` with `N = 1`, `ℓ = 0`, `K = 1`, `Ξ = 0`. This guards against inconsistent axioms.
-/

open Filter Topology ComplexOrder

noncomputable section

namespace QTO

namespace Model

/-- The one-point chain. -/
def chain : Chain ℂ where
  loc _ := ⊤
  loc_mono _ := le_rfl
  loc_closed _ := by simp
  loc_comm _ _ _ := mul_comm _ _
  E _ := PMap.id
  E_mem _ _ := trivial
  E_id _ _ _ := rfl
  E_norm _ _ := le_rfl
  E_left _ _ _ _ := rfl
  E_right _ _ _ _ := rfl
  E_tower _ _ := rfl
  tr := LinearMap.id
  E_zero X := by simp [PMap.id]
  quasiLocal X := by simp [PMap.id]
  T _ := StarAlgHom.id ℂ ℂ
  T_zero _ := rfl
  T_add _ _ _ := rfl
  T_mem _ _ := trivial
  T_norm _ _ := rfl
  T_loc _ _ _ _ := trivial
  Z _ := 1
  Z_pos _ := one_pos
  Sl _ := PMap.id
  Sl_norm _ X := by simp [PMap.id]
  Sl_one _ := by simp [PMap.id, sc]
  Sl_scalar _ Y _ hY := ⟨Y.re, by
    have : Y.im = 0 := by
      have h := hY.star_eq
      have := congrArg Complex.im h
      simp at this; linarith
    simp [PMap.id, sc, Complex.ext_iff, this]⟩
  Sl_mul_T _ _ _ := rfl
  Sl_loc _ _ _ _ := trivial
  E_Sl _ _ _ := rfl

lemma dress_one : Dress 1 (1 : ℂ) := ⟨by simp, by simp [sc]⟩

/-- The trivial map of QBP type. -/
def qbp : QBPType chain 1 0 1 (fun _ => 0) where
  Ψ := 1
  Ψl := 1
  Ψr _ := 1
  dΨ := dress_one
  dΨl := dress_one
  dΨr _ := dress_one
  Ψl_mem := trivial
  Ψr_mem _ := trivial
  hl := by simp
  hr _ := by simp

/-- The trivial Gibbs functionals. -/
def gibbs : Gibbs chain where
  Gw _ := ⟨LinearMap.id, fun X hX => ⟨X.re, (Complex.nonneg_iff.mp hX).1, by
    apply Complex.ext <;> simp [(Complex.nonneg_iff.mp hX).2]⟩⟩
  Z_pos _ := by simp [PosFun.one]

lemma tail0 : TailFn (fun _ : ℕ => (0 : ℝ)) 1 := ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ => summable_zero⟩

/-- The trivial finite-volume data. -/
def hastings : Hastings gibbs qbp where
  Lf _ := LinearMap.id
  Lf_loc _ _ _ := trivial
  transfer _ _ _ := rfl
  ε _ := 0
  ε_tail := tail0
  close _ X _ := by
    simp [QBPType.M, Chain.Lmap, qbp, chain, PMap.id, PMap.comp, PMap.conj]

/-- **Non-vacuity.** -/
theorem nonvacuous : ∃ (hS : Standing (fun _ => (0 : ℝ)) 1 0 1), qbp.Thresh hS := by
  obtain ⟨hS, h⟩ := admissible (C := chain) (K := 1) (Ξ := fun _ => 0) (N := 1) (ℓ := 0) le_rfl
    le_rfl tail0 (by positivity) (by simp [Ssum]; positivity)
  exact ⟨hS, h qbp⟩

end Model

end QTO
