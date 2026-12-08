import Thm1.Operator
import Thm2.QuasiExp
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Theorem `nonAnalyticityH`: divergence of the complex time evolution

Qubits on a finite `Λ ⊂ ℤ`, computational basis indexed by subsets `S ⊆ Λ`
(the sites in state `|1⟩`).  `X_x` flips site `x`, `n_x = |1⟩⟨1|_x`,
`V_{x,y} = n_x X_y + X_x n_y`, and
`H = Σ_{x<y, y-x = 2^j} e^{-ξ (2^j)^ε} V_{x,y}`.
Operators are real matrices with the `ℓ²` operator norm.

We prove, for `Λ_k = [-2^k, 2^k]`, `Q = X_0`, `n_k = 2^k - 1` and imaginary time
`z = ∓it` (so `izH = ±tH`), `t ≥ 0`:
`‖τ_z(X_0)‖ ≥ (t/2)^{n_k} · exp(-ξ c_ε((n_k+1) - (n_k+1)^ε)) · 2^k`,
hence divergence as `k → ∞` for every `t ≥ 2 e^{ξ c_ε}`.
-/

open scoped ENNReal NNReal BigOperators Nat Matrix.Norms.L2Operator
open Finset Matrix

namespace Thm3

open Thm1 Thm2

noncomputable section

variable (Λ : Finset ℤ)

/-- The computational basis: subsets of `Λ`. -/
abbrev B := ↥(Λ.powerset)

/-- Flipping site `x`. -/
def flip (x : ℤ) (S : Finset ℤ) : Finset ℤ := if x ∈ S then S.erase x else insert x S

/-- Pauli `X` on site `x`. -/
def Xop (x : ℤ) : Matrix (B Λ) (B Λ) ℝ := fun T S => if (T : Finset ℤ) = flip x S then 1 else 0

/-- Occupation `|1⟩⟨1|` on site `x`. -/
def Nop (x : ℤ) : Matrix (B Λ) (B Λ) ℝ := fun T S => if T = S ∧ x ∈ (S : Finset ℤ) then 1 else 0

/-- `V_{x,y} = |1⟩⟨1|_x ⊗ X_y + X_x ⊗ |1⟩⟨1|_y` (eq. (72)). -/
def Vop (x y : ℤ) : Matrix (B Λ) (B Λ) ℝ := Nop Λ x * Xop Λ y + Xop Λ x * Nop Λ y

/-- Dyadic coupling: `e^{-ξ (2^j)^ε}` at distance `2^j`, zero otherwise. -/
def cpl (ξ ε : ℝ) (d : ℤ) : ℝ := by
  classical exact if ∃ j : ℕ, d = 2 ^ j then Real.exp (-ξ * (d : ℝ) ^ ε) else 0

/-- The Hamiltonian `H = Σ_{x,y} e^{-ξ (y-x)^ε} [y - x ∈ 2^ℕ] V_{x,y}`. -/
def Ham (ξ ε : ℝ) : Matrix (B Λ) (B Λ) ℝ := ∑ x ∈ Λ, ∑ y ∈ Λ, cpl ξ ε (y - x) • Vop Λ x y

/-- Imaginary-time evolution `τ_{-it}(Q) = e^{tH} Q e^{-tH}`. -/
def tauI (ξ ε t : ℝ) (Q : Matrix (B Λ) (B Λ) ℝ) : Matrix (B Λ) (B Λ) ℝ :=
  NormedSpace.exp (t • Ham Λ ξ ε) * Q * NormedSpace.exp (-(t • Ham Λ ξ ε))

variable {Λ}

/-- A subset of `Λ` as a basis vector. -/
def mk (S : Finset ℤ) (h : S ⊆ Λ) : B Λ := ⟨S, Finset.mem_powerset.2 h⟩

/-! ### Elementary facts -/

lemma cpl_nonneg (ξ ε : ℝ) (d : ℤ) : 0 ≤ cpl ξ ε d := by
  unfold cpl
  split_ifs with h
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma cpl_of_nonpos (ξ ε : ℝ) {d : ℤ} (hd : d ≤ 0) : cpl ξ ε d = 0 := by
  unfold cpl
  rw [if_neg]
  rintro ⟨j, rfl⟩
  have : (0 : ℤ) < 2 ^ j := by positivity
  omega

lemma Vop_apply (a b : ℤ) (T S : B Λ) :
    Vop Λ a b T S =
      (if (T : Finset ℤ) = flip b S ∧ a ∈ (T : Finset ℤ) then 1 else 0) +
      (if (T : Finset ℤ) = flip a S ∧ b ∈ (S : Finset ℤ) then 1 else 0) := by
  classical
  simp only [Vop, Matrix.add_apply, Matrix.mul_apply, Nop, Xop]
  congr 1
  · rw [Finset.sum_eq_single T]
    · by_cases h1 : (T : Finset ℤ) = flip b S <;> by_cases h2 : a ∈ (T : Finset ℤ) <;> simp [h1, h2]
    · intro U _ hU; simp [Ne.symm hU]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single S]
    · by_cases h1 : (T : Finset ℤ) = flip a S <;> by_cases h2 : b ∈ (S : Finset ℤ) <;> simp [h1, h2]
    · intro U _ hU; simp [hU]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma Vop_nonneg (a b : ℤ) (T S : B Λ) : 0 ≤ Vop Λ a b T S := by
  rw [Vop_apply]; split_ifs <;> norm_num

lemma Ham_apply (ξ ε : ℝ) (T S : B Λ) :
    Ham Λ ξ ε T S = ∑ x ∈ Λ, ∑ y ∈ Λ, cpl ξ ε (y - x) * Vop Λ x y T S := by
  simp [Ham, Matrix.sum_apply]

lemma Ham_nonneg (ξ ε : ℝ) (T S : B Λ) : 0 ≤ Ham Λ ξ ε T S := by
  rw [Ham_apply]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (cpl_nonneg ξ ε _) (Vop_nonneg x y T S)

lemma Ham_pow_nonneg (ξ ε : ℝ) : ∀ (n : ℕ) (T S : B Λ), 0 ≤ (Ham Λ ξ ε ^ n) T S := by
  classical
  intro n
  induction n with
  | zero => intro T S; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro T S
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun U _ => mul_nonneg (ih T U) (Ham_nonneg ξ ε U S)

/-! ### The empty configuration is annihilated by `H` -/

/-- The empty configuration. -/
def emp : B Λ := mk ∅ (Finset.empty_subset _)

lemma Ham_emp (ξ ε : ℝ) (T : B Λ) : Ham Λ ξ ε T emp = 0 := by
  rw [Ham_apply]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [Vop_apply]
  simp only [emp, mk, Finset.notMem_empty, and_false, if_false, add_zero]
  split_ifs with h
  · have hxy : x = y := by
      have h2 := h.2
      rw [h.1] at h2
      simpa [flip] using h2
    subst hxy
    simp [cpl_of_nonpos]
  · simp [h]

lemma Ham_pow_emp (ξ ε : ℝ) (n : ℕ) (T : B Λ) :
    (Ham Λ ξ ε ^ (n + 1)) T emp = 0 := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun U _ => by rw [Ham_emp, mul_zero]

/-! ### Entries of the exponential -/

lemma exp_hasSum_entry (A : Matrix (B Λ) (B Λ) ℝ) (T S : B Λ) :
    HasSum (fun n => ((n ! : ℝ)⁻¹) * (A ^ n) T S) ((NormedSpace.exp A) T S) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have := Pi.hasSum.1 (Pi.hasSum.1 h T) S
  simpa [Matrix.smul_apply] using this

lemma exp_neg_emp (ξ ε t : ℝ) (T : B Λ) :
    (NormedSpace.exp (-(t • Ham Λ ξ ε))) T emp = if T = emp then 1 else 0 := by
  classical
  have h := exp_hasSum_entry (-(t • Ham Λ ξ ε)) T emp
  refine h.unique ?_
  have : (fun n => ((n ! : ℝ)⁻¹) * ((-(t • Ham Λ ξ ε)) ^ n) T emp) =
      fun n => if n = 0 then (if T = emp then (1 : ℝ) else 0) else 0 := by
    funext n
    cases n with
    | zero => simp [Matrix.one_apply]
    | succ n =>
      rw [← neg_smul, smul_pow]
      simp [Matrix.smul_apply, Ham_pow_emp]
  rw [this]
  exact hasSum_ite_eq 0 _

/-- The singleton `{0}` (requires `0 ∈ Λ`). -/
def one0 (h0 : (0 : ℤ) ∈ Λ) : B Λ := mk {0} (Finset.singleton_subset_iff.2 h0)

/-- `⟨v| e^{tH} X_0 e^{-tH} |∅⟩ = ⟨v| e^{tH} |{0}⟩` (eqs. (75)–(76)). -/
lemma tauI_entry (ξ ε t : ℝ) (h0 : (0 : ℤ) ∈ Λ) (v : B Λ) :
    tauI Λ ξ ε t (Xop Λ 0) v emp = (NormedSpace.exp (t • Ham Λ ξ ε)) v (one0 h0) := by
  classical
  rw [tauI, Matrix.mul_apply]
  simp_rw [exp_neg_emp]
  rw [Finset.sum_eq_single emp]
  · rw [if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (one0 h0)]
    · simp [Xop, one0, emp, mk, flip]
    · intro U _ hU
      have : ¬ ((U : Finset ℤ) = flip 0 ((emp : B Λ) : Finset ℤ)) := by
        intro h; apply hU; apply Subtype.ext; simpa [one0, emp, mk, flip] using h
      simp [Xop, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The activation process inside the matrix powers -/

/-- The decay profile seen by the activation process. -/
def Fd (ξ ε : ℝ) (r : ℕ) : ℝ≥0∞ := ENNReal.ofReal (cpl ξ ε (r : ℤ))

lemma ind_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℝ) else 0) ≤ if Q then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h hP)]
  · rw [if_neg hP]; split_ifs <;> norm_num

lemma Ham_insert_ge (ξ ε : ℝ) {S : Finset ℤ} {x : ℤ} (hS : S ⊆ Λ) (hx : x ∈ Λ) (hxS : x ∉ S) :
    ∑ s ∈ S, cpl ξ ε ((x - s).natAbs : ℤ) ≤
      Ham Λ ξ ε (mk (insert x S) (Finset.insert_subset hx hS)) (mk S hS) := by
  classical
  rw [Ham_apply]
  have hflip : flip x S = insert x S := by simp [flip, hxS]
  -- pointwise lower bound on the bond matrix elements
  have hpt : ∀ a ∈ Λ, ∀ b ∈ Λ,
      cpl ξ ε (b - a) * ((if b = x ∧ a ∈ S then 1 else 0) + (if a = x ∧ b ∈ S then 1 else 0)) ≤
      cpl ξ ε (b - a) * Vop Λ a b (mk (insert x S) (Finset.insert_subset hx hS)) (mk S hS) := by
    intro a _ b _
    refine mul_le_mul_of_nonneg_left ?_ (cpl_nonneg ξ ε _)
    rw [Vop_apply]
    refine add_le_add (ind_le fun h1 => ⟨?_, ?_⟩) (ind_le fun h1 => ⟨?_, ?_⟩)
    · simp only [mk]; rw [h1.1, hflip]
    · simp only [mk]; exact Finset.mem_insert_of_mem h1.2
    · simp only [mk]; rw [h1.1, hflip]
    · simp only [mk]; exact h1.2
  refine le_trans ?_ (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt a ha b hb)
  simp only [mul_add, Finset.sum_add_distrib]
  have e1 : ∑ a ∈ Λ, ∑ b ∈ Λ, cpl ξ ε (b - a) * (if b = x ∧ a ∈ S then (1 : ℝ) else 0) =
      ∑ s ∈ S, cpl ξ ε (x - s) := by
    rw [← Finset.sum_filter_of_ne (p := fun a => a ∈ S) (fun a _ h => ?_)]
    · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp_rw [mul_ite, mul_one, mul_zero, ite_and]
      rw [Finset.sum_ite_eq' Λ x, if_pos hx, if_pos ha]
    · by_contra hh
      apply h
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hh]
  have e2 : ∑ a ∈ Λ, ∑ b ∈ Λ, cpl ξ ε (b - a) * (if a = x ∧ b ∈ S then (1 : ℝ) else 0) =
      ∑ s ∈ S, cpl ξ ε (s - x) := by
    simp_rw [mul_ite, mul_one, mul_zero, ite_and]
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (fun h => absurd hx h)]
    simp only [if_true]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun s hs => ?_)
  have hne : x ≠ s := fun h => hxS (h ▸ hs)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [cpl_of_nonpos ξ ε (by omega : x - s ≤ 0), zero_add]
    congr 1; omega
  · rw [cpl_of_nonpos ξ ε (by omega : s - x ≤ 0), add_zero]
    congr 1; omega

lemma Lp_le_entry (ξ ε : ℝ) {Ω : Finset ℤ} (hΩ : Ω ⊆ Λ) :
    ∀ (n : ℕ) (S : Finset ℤ) (hS : S ⊆ Ω), (Ω \ S).card = n →
      Lp (Fd ξ ε) Ω n S ≤
        ENNReal.ofReal ((Ham Λ ξ ε ^ n) (mk Ω hΩ) (mk S (hS.trans hΩ))) := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS hc
    have hSΩ : S = Ω := by
      apply le_antisymm hS
      intro y hy
      by_contra h
      have : y ∈ Ω \ S := Finset.mem_sdiff.2 ⟨hy, h⟩
      rw [Finset.card_eq_zero.1 hc] at this
      simp at this
    subst hSΩ
    simp [Lp]
  | succ n ih =>
    intro S hS hc
    have hins : ∀ x ∈ Ω \ S, insert x S ⊆ Ω := fun x hx =>
      Finset.insert_subset (Finset.mem_sdiff.1 hx).1 hS
    have hcard : ∀ x ∈ Ω \ S, (Ω \ insert x S).card = n := by
      intro x hx
      have : Ω \ insert x S = (Ω \ S).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hx]; omega
    set e : Finset ℤ → ℝ := fun U =>
      if hU : U ⊆ Λ then (Ham Λ ξ ε ^ n) (mk Ω hΩ) (mk U hU) * Ham Λ ξ ε (mk U hU) (mk S (hS.trans hΩ))
      else 0
    calc Lp (Fd ξ ε) Ω (n + 1) S
        = ∑ x ∈ Ω \ S, w (Fd ξ ε) x S * Lp (Fd ξ ε) Ω n (insert x S) := rfl
      _ ≤ ∑ x ∈ Ω \ S, ENNReal.ofReal (e (insert x S)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxΩ := (Finset.mem_sdiff.1 hx).1
          have hxS := (Finset.mem_sdiff.1 hx).2
          have hU : insert x S ⊆ Λ := (hins x hx).trans hΩ
          simp only [e, dif_pos hU]
          have hw : w (Fd ξ ε) x S ≤ ENNReal.ofReal (Ham Λ ξ ε (mk (insert x S) hU)
              (mk S (hS.trans hΩ))) := by
            calc w (Fd ξ ε) x S = ENNReal.ofReal (∑ s ∈ S, cpl ξ ε ((x - s).natAbs : ℤ)) := by
                  rw [w, ENNReal.ofReal_sum_of_nonneg (fun _ _ => cpl_nonneg ξ ε _)]; rfl
              _ ≤ _ := ENNReal.ofReal_le_ofReal (Ham_insert_ge ξ ε (hS.trans hΩ) (hΩ hxΩ) hxS)
          calc w (Fd ξ ε) x S * Lp (Fd ξ ε) Ω n (insert x S)
              ≤ ENNReal.ofReal (Ham Λ ξ ε (mk (insert x S) hU) (mk S (hS.trans hΩ))) *
                  ENNReal.ofReal ((Ham Λ ξ ε ^ n) (mk Ω hΩ) (mk (insert x S) hU)) :=
                mul_le_mul' hw (ih _ (hins x hx) (hcard x hx))
            _ = _ := by rw [mul_comm, ← ENNReal.ofReal_mul (Ham_pow_nonneg ξ ε n _ _)]
      _ = ENNReal.ofReal (∑ x ∈ Ω \ S, e (insert x S)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro x hx
          simp only [e]
          split_ifs
          · exact mul_nonneg (Ham_pow_nonneg ξ ε n _ _) (Ham_nonneg ξ ε _ _)
          · exact le_rfl
      _ ≤ ENNReal.ofReal ((Ham Λ ξ ε ^ (n + 1)) (mk Ω hΩ) (mk S (hS.trans hΩ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ, Matrix.mul_apply]
          -- re-index the sum over `x` as a sum over basis vectors `U = insert x S`
          let g : ℤ → B Λ := fun x => if hU : insert x S ⊆ Λ then mk (insert x S) hU else emp
          have hginj : Set.InjOn g ↑(Ω \ S) := by
            intro x hx y hy h
            have hx' : insert x S ⊆ Λ := (hins x hx).trans hΩ
            have hy' : insert y S ⊆ Λ := (hins y hy).trans hΩ
            simp only [g, dif_pos hx', dif_pos hy', mk, Subtype.mk.injEq] at h
            have hxm : x ∈ insert y S := h ▸ Finset.mem_insert_self x S
            rcases Finset.mem_insert.1 hxm with h' | h'
            · exact h'
            · exact absurd h' (Finset.mem_sdiff.1 hx).2
          have hval : ∀ x ∈ Ω \ S, e (insert x S) =
              (Ham Λ ξ ε ^ n) (mk Ω hΩ) (g x) * Ham Λ ξ ε (g x) (mk S (hS.trans hΩ)) := by
            intro x hx
            have hx' : insert x S ⊆ Λ := (hins x hx).trans hΩ
            simp only [e, g, dif_pos hx']
          rw [Finset.sum_congr rfl hval, ← Finset.sum_image
            (f := fun U => (Ham Λ ξ ε ^ n) (mk Ω hΩ) U * Ham Λ ξ ε U (mk S (hS.trans hΩ))) hginj]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun U _ _ => mul_nonneg (Ham_pow_nonneg ξ ε n _ _) (Ham_nonneg ξ ε _ _)

/-! ### Symmetry and the empty row -/

lemma flip_flip (x : ℤ) (S : Finset ℤ) : flip x (flip x S) = S := by
  unfold flip
  by_cases h : x ∈ S
  · rw [if_pos h, if_neg (Finset.notMem_erase x S), Finset.insert_erase h]
  · rw [if_neg h, if_pos (Finset.mem_insert_self x S), Finset.erase_insert h]

lemma mem_flip_of_ne {x a : ℤ} (h : a ≠ x) (S : Finset ℤ) : a ∈ flip x S ↔ a ∈ S := by
  unfold flip
  split_ifs
  · simp [Finset.mem_erase, h]
  · simp [Finset.mem_insert, h]

lemma flip_eq_iff (x : ℤ) (S T : Finset ℤ) : T = flip x S ↔ S = flip x T := by
  constructor
  · rintro rfl; rw [flip_flip]
  · rintro rfl; rw [flip_flip]

lemma cpl_Vop_symm (ξ ε : ℝ) (a b : ℤ) (T S : B Λ) :
    cpl ξ ε (b - a) * Vop Λ a b T S = cpl ξ ε (b - a) * Vop Λ a b S T := by
  by_cases hab : a = b
  · subst hab; simp [cpl_of_nonpos]
  · congr 1
    rw [Vop_apply, Vop_apply, add_comm]
    have hba : b ≠ a := Ne.symm hab
    have e1 : ((T : Finset ℤ) = flip b S ∧ a ∈ (T : Finset ℤ)) ↔
        ((S : Finset ℤ) = flip b T ∧ a ∈ (S : Finset ℤ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(flip_eq_iff _ _ _).1 h1, ?_⟩
        rw [h1] at h2; exact (mem_flip_of_ne hab _).1 h2
      · rintro ⟨h1, h2⟩
        refine ⟨(flip_eq_iff _ _ _).2 h1, ?_⟩
        rw [h1] at h2; exact (mem_flip_of_ne hab _).1 h2
    have e2 : ((T : Finset ℤ) = flip a S ∧ b ∈ (S : Finset ℤ)) ↔
        ((S : Finset ℤ) = flip a T ∧ b ∈ (T : Finset ℤ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(flip_eq_iff _ _ _).1 h1, ?_⟩
        rw [h1]; exact (mem_flip_of_ne hba _).2 h2
      · rintro ⟨h1, h2⟩
        refine ⟨(flip_eq_iff _ _ _).2 h1, ?_⟩
        rw [h1]; exact (mem_flip_of_ne hba _).2 h2
    simp only [e1, e2]
    ring

lemma Ham_symm (ξ ε : ℝ) (T S : B Λ) : Ham Λ ξ ε T S = Ham Λ ξ ε S T := by
  rw [Ham_apply, Ham_apply]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => cpl_Vop_symm ξ ε x y T S

lemma Ham_pow_symm (ξ ε : ℝ) (n : ℕ) (T S : B Λ) : (Ham Λ ξ ε ^ n) T S = (Ham Λ ξ ε ^ n) S T := by
  have hT : (Ham Λ ξ ε)ᵀ = Ham Λ ξ ε := by ext T S; exact Ham_symm ξ ε S T
  have := congrArg (fun M => M S T) (Matrix.transpose_pow (Ham Λ ξ ε) n)
  simp only [hT, Matrix.transpose_apply] at this
  exact this

lemma exp_entry_symm (ξ ε t : ℝ) (T S : B Λ) :
    (NormedSpace.exp (t • Ham Λ ξ ε)) T S = (NormedSpace.exp (t • Ham Λ ξ ε)) S T := by
  refine (exp_hasSum_entry (t • Ham Λ ξ ε) T S).unique ?_
  convert exp_hasSum_entry (t • Ham Λ ξ ε) S T using 1
  funext n
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Ham_pow_symm]

lemma Ham_emp_row (ξ ε : ℝ) (T : B Λ) : Ham Λ ξ ε emp T = 0 := by
  rw [Ham_symm]; exact Ham_emp ξ ε T

lemma exp_emp_row (ξ ε c : ℝ) (T : B Λ) :
    (NormedSpace.exp (c • Ham Λ ξ ε)) emp T = if T = emp then 1 else 0 := by
  classical
  refine (exp_hasSum_entry (c • Ham Λ ξ ε) emp T).unique ?_
  have : (fun n => ((n ! : ℝ)⁻¹) * ((c • Ham Λ ξ ε) ^ n) emp T) =
      fun n => if n = 0 then (if T = emp then (1 : ℝ) else 0) else 0 := by
    funext n
    cases n with
    | zero => simp [Matrix.one_apply, eq_comm]
    | succ n =>
      rw [smul_pow, Matrix.smul_apply, Ham_pow_symm, Ham_pow_emp]
      simp
  rw [this]
  exact hasSum_ite_eq 0 _

/-- `⟨∅| e^{-tH} X_0 e^{tH} |v⟩ = ⟨{0}| e^{tH} |v⟩`. -/
lemma tauI_entry_neg (ξ ε t : ℝ) (h0 : (0 : ℤ) ∈ Λ) (v : B Λ) :
    tauI Λ ξ ε (-t) (Xop Λ 0) emp v = (NormedSpace.exp (t • Ham Λ ξ ε)) (one0 h0) v := by
  classical
  rw [tauI, Matrix.mul_apply]
  have hX : ∀ U : B Λ, (NormedSpace.exp ((-t) • Ham Λ ξ ε) * Xop Λ 0) emp U =
      if U = one0 h0 then 1 else 0 := by
    intro U
    rw [Matrix.mul_apply]
    simp_rw [exp_emp_row]
    rw [Finset.sum_eq_single emp]
    · rw [if_pos rfl, one_mul]
      simp only [Xop]
      by_cases hU : U = one0 h0
      · subst hU; simp [one0, emp, mk, flip]
      · rw [if_neg hU, if_neg]
        intro h
        apply hU
        apply Subtype.ext
        have : flip 0 ((emp : B Λ) : Finset ℤ) = flip 0 (flip 0 (U : Finset ℤ)) := by rw [← h]
        rw [flip_flip] at this
        simpa [one0, emp, mk, flip] using this.symm
    · intro W _ hW; simp [hW]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hX]
  rw [Finset.sum_eq_single (one0 h0)]
  · rw [if_pos rfl, one_mul, neg_smul, neg_neg]
  · intro U _ hU; simp [hU]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Operator norm dominates matrix entries -/

lemma entry_le_norm (A : Matrix (B Λ) (B Λ) ℝ) (v w : B Λ) : |A v w| ≤ ‖A‖ := by
  classical
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single w (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ v).trans h)
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]

/-! ### The theorem -/

/-- The volumes `Λ_k = [-2^k, 2^k]`. -/
def Lam (k : ℕ) : Finset ℤ := Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k)

lemma zero_mem_Lam (k : ℕ) : (0 : ℤ) ∈ Lam k := by
  have : (0 : ℤ) < 2 ^ k := by positivity
  simp only [Lam, Finset.mem_Icc]; constructor <;> linarith

lemma Ico_sub (k : ℕ) : Finset.Ico (0 : ℤ) (2 ^ k) ⊆ Lam k := by
  intro y hy
  simp only [Finset.mem_Ico] at hy
  simp only [Lam, Finset.mem_Icc]; constructor <;> linarith

/-- The matrix element of `e^{tH}` between `|{0,…,2^k-1}⟩` and `|{0}⟩`:
`≥ (t/2)^{n_k} w_k 2^k`, `w_k = exp(-ξ c_ε (2^k - 2^{kε}))` (the tree trajectories). -/
theorem exp_lower (ξ ε t : ℝ) (hε1 : ε < 1) (ht : 0 ≤ t) (k : ℕ) :
    (t / 2) ^ (2 ^ k - 1) * wq ξ ε k * 2 ^ k ≤
      (NormedSpace.exp (t • Ham (Lam k) ξ ε)) (mk (Finset.Ico 0 (2 ^ k)) (Ico_sub k))
        (one0 (zero_mem_Lam k)) := by
  classical
  set Λ := Lam k
  set N := 2 ^ k - 1 with hN
  have h0 : (0 : ℤ) ∈ Λ := zero_mem_Lam k
  set Ω : Finset ℤ := Finset.Ico 0 (2 ^ k)
  have hΩ : Ω ⊆ Λ := Ico_sub k
  have h0Ω : ({0} : Finset ℤ) ⊆ Ω := by
    rw [Finset.singleton_subset_iff]; simp [Ω]
  have hcard : (Ω \ {0}).card = N := by
    rw [Finset.card_sdiff_of_subset h0Ω, Finset.card_singleton]
    simp only [Ω, Int.card_Ico, sub_zero, hN]
    have : ((2 : ℤ) ^ k).toNat = 2 ^ k := by
      rw [show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    omega
  -- the activation bound
  have hLp := Lp_le_entry (Λ := Λ) ξ ε hΩ N {0} h0Ω hcard
  have hD : D (Fd ξ ε) k = Lp (Fd ξ ε) Ω N {0} := rfl
  have hDl := D_lower_gen (F := Fd ξ ε) (wq ξ ε) wq_zero (fun _ => wq_nonneg _) (fun j => by
    rw [wq_succ hε1, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_left (le_of_eq ?_) _
    unfold Fd cpl
    rw [if_pos ⟨j, by push_cast; rfl⟩]
    push_cast; rfl) k
  rw [hD] at hDl
  set e : ℝ := (2 : ℝ) ^ k / (2 : ℝ) ^ N * wq ξ ε k
  have hmk : mk {0} ((h0Ω).trans hΩ) = one0 (Λ := Λ) h0 := rfl
  rw [hmk] at hLp
  have hHN : ((N ! : ℕ) : ℝ) * e ≤ (Ham Λ ξ ε ^ N) (mk Ω hΩ) (one0 h0) := by
    have := hDl.trans hLp
    rw [← hN, mul_assoc] at this
    exact (ENNReal.ofReal_le_ofReal_iff (Ham_pow_nonneg ξ ε N _ _)).1 this
  -- the series for `e^{tH}` has nonnegative terms
  have hs : HasSum (fun n => ((n ! : ℝ)⁻¹) * (t ^ n * (Ham Λ ξ ε ^ n) (mk Ω hΩ) (one0 h0)))
      ((NormedSpace.exp (t • Ham Λ ξ ε)) (mk Ω hΩ) (one0 h0)) := by
    convert exp_hasSum_entry (t • Ham Λ ξ ε) (mk Ω hΩ) (one0 h0) using 1
    funext n
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  have hexp' : ((N ! : ℝ)⁻¹) * (t ^ N * (Ham Λ ξ ε ^ N) (mk Ω hΩ) (one0 h0)) ≤
      (NormedSpace.exp (t • Ham Λ ξ ε)) (mk Ω hΩ) (one0 h0) :=
    le_hasSum hs N fun n _ =>
      mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht _) (Ham_pow_nonneg ξ ε n _ _))
  have hfac : (0 : ℝ) < (N ! : ℝ) := by exact_mod_cast Nat.factorial_pos N
  calc (t / 2) ^ N * wq ξ ε k * 2 ^ k
      = ((N ! : ℝ)⁻¹) * (t ^ N * ((N ! : ℕ) * e)) := by
        simp only [e]; rw [div_pow]; field_simp
    _ ≤ ((N ! : ℝ)⁻¹) * (t ^ N * (Ham Λ ξ ε ^ N) (mk Ω hΩ) (one0 h0)) := by
        gcongr
    _ ≤ (NormedSpace.exp (t • Ham Λ ξ ε)) (mk Ω hΩ) (one0 h0) := hexp'

/-- **The final lower bound**, `z = -it`, `t ≥ 0`, volume `[-2^k, 2^k]`, `n_k = 2^k - 1`:
`‖e^{tH} X_0 e^{-tH}‖ ≥ (t/2)^{n_k} · exp(-ξ c_ε((n_k+1) - (n_k+1)^ε)) · 2^k`. -/
theorem nonAnalyticityH_bound (ξ ε t : ℝ) (hε1 : ε < 1) (ht : 0 ≤ t) (k : ℕ) :
    (t / 2) ^ (2 ^ k - 1) *
        Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) *
        2 ^ k ≤
      ‖tauI (Lam k) ξ ε t (Xop (Lam k) 0)‖ := by
  rw [← wq_eq_nk]
  have hnorm := entry_le_norm (tauI (Lam k) ξ ε t (Xop (Lam k) 0))
    (mk (Finset.Ico 0 (2 ^ k)) (Ico_sub k)) emp
  rw [tauI_entry ξ ε t (zero_mem_Lam k)] at hnorm
  exact (exp_lower ξ ε t hε1 ht k).trans ((le_abs_self _).trans hnorm)

/-- **The final lower bound**, `z = +it`, `t ≥ 0`:
`‖e^{-tH} X_0 e^{tH}‖ ≥ (t/2)^{n_k} · exp(-ξ c_ε((n_k+1) - (n_k+1)^ε)) · 2^k`
(via the entry `⟨∅|·|{0,…,n_k}⟩` and the symmetry of `H`). -/
theorem nonAnalyticityH_bound_neg (ξ ε t : ℝ) (hε1 : ε < 1) (ht : 0 ≤ t) (k : ℕ) :
    (t / 2) ^ (2 ^ k - 1) *
        Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) *
        2 ^ k ≤
      ‖tauI (Lam k) ξ ε (-t) (Xop (Lam k) 0)‖ := by
  rw [← wq_eq_nk]
  have hnorm := entry_le_norm (tauI (Lam k) ξ ε (-t) (Xop (Lam k) 0)) emp
    (mk (Finset.Ico 0 (2 ^ k)) (Ico_sub k))
  rw [tauI_entry_neg ξ ε t (zero_mem_Lam k), exp_entry_symm] at hnorm
  exact (exp_lower ξ ε t hε1 ht k).trans ((le_abs_self _).trans hnorm)

/-- **Theorem `nonAnalyticityH`.**  For `ξ > 0`, `0 < ε < 1` and real `s` with
`|s| ≥ 2 e^{ξ c_ε}`, the complex time evolution at the imaginary time `z = -is`,
`τ_{-is}(X_0) = e^{sH} X_0 e^{-sH}`, diverges in norm along the volumes `[-2^k, 2^k]`
(both signs of `Im z`). -/
theorem nonAnalyticityH (ξ ε s : ℝ) (hξ : 0 < ξ) (hε1 : ε < 1)
    (hs : 2 * Real.exp (ξ * cε ε) ≤ |s|) :
    Filter.Tendsto (fun k : ℕ => ‖tauI (Lam k) ξ ε s (Xop (Lam k) 0)‖) Filter.atTop
      Filter.atTop := by
  have hgrow : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * Real.exp (-(ξ * cε ε)))
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (Real.exp_pos _)
  have hb : ∀ k : ℕ, (2 : ℝ) ^ k * Real.exp (-(ξ * cε ε)) ≤
      ‖tauI (Lam k) ξ ε s (Xop (Lam k) 0)‖ := by
    intro k
    refine (tree_lower hξ hε1 |s| hs k).trans ?_
    rw [wq_eq_nk]
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]; exact nonAnalyticityH_bound ξ ε s hε1 h k
    · rw [abs_of_nonpos h]
      have := nonAnalyticityH_bound_neg ξ ε (-s) hε1 (by linarith) k
      rwa [neg_neg] at this
  exact Filter.tendsto_atTop_mono hb hgrow

/-! ### Complex qubit operator algebra extension (`Matrix (B Λ) (B Λ) ℂ`) -/

/-- Embed a real matrix on the qubit computational basis `B Λ` into the complex qubit
operator algebra `Matrix (B Λ) (B Λ) ℂ ≅ ℬ((ℂ²)^{⊗ Λ})`. -/
def toComplexMat (M : Matrix (B Λ) (B Λ) ℝ) : Matrix (B Λ) (B Λ) ℂ :=
  M.map Complex.ofReal

/-- Pauli `X_x` as a complex matrix on `(ℂ²)^{⊗ Λ}`. -/
def Xopℂ (Λ : Finset ℤ) (x : ℤ) : Matrix (B Λ) (B Λ) ℂ := toComplexMat (Xop Λ x)

/-- Number operator `n_x = |1⟩⟨1|_x` as a complex matrix on `(ℂ²)^{⊗ Λ}`. -/
def Nopℂ (Λ : Finset ℤ) (x : ℤ) : Matrix (B Λ) (B Λ) ℂ := toComplexMat (Nop Λ x)

/-- Two-site interaction `V_{x,y} = n_x X_y + X_x n_y` on `(ℂ²)^{⊗ Λ}`. -/
def Vopℂ (Λ : Finset ℤ) (x y : ℤ) : Matrix (B Λ) (B Λ) ℂ := toComplexMat (Vop Λ x y)

/-- Dyadic Hamiltonian `H` on `(ℂ²)^{⊗ Λ}`. -/
def Hamℂ (Λ : Finset ℤ) (ξ ε : ℝ) : Matrix (B Λ) (B Λ) ℂ := toComplexMat (Ham Λ ξ ε)

/-- Complex-matrix imaginary-time evolution `τ_{-it}(Q) = e^{tH} Q e^{-tH}` on `(ℂ²)^{⊗ Λ}`. -/
def tauIℂ (Λ : Finset ℤ) (ξ ε t : ℝ) (Q : Matrix (B Λ) (B Λ) ℝ) : Matrix (B Λ) (B Λ) ℂ :=
  toComplexMat (tauI Λ ξ ε t Q)

/-- The complex `ℓ²` operator norm on `Matrix (B Λ) (B Λ) ℂ` dominates every matrix entry. -/
lemma entry_le_normℂ (A : Matrix (B Λ) (B Λ) ℂ) (v w : B Λ) : ‖A v w‖ ≤ ‖A‖ := by
  classical
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single w (1 : ℂ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ v).trans h)
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]

lemma real_entry_le_norm_toComplexMat (A : Matrix (B Λ) (B Λ) ℝ) (v w : B Λ) :
    |A v w| ≤ ‖toComplexMat A‖ := by
  have h := entry_le_normℂ (toComplexMat A) v w
  simpa [toComplexMat, Matrix.map_apply, Complex.norm_real] using h

/-- **Lower bound in the complex qubit operator norm** (`z = -it`, `t ≥ 0`). -/
theorem nonAnalyticityH_bound_complex (ξ ε t : ℝ) (hε1 : ε < 1) (ht : 0 ≤ t) (k : ℕ) :
    (t / 2) ^ (2 ^ k - 1) *
        Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) *
        2 ^ k ≤
      ‖tauIℂ (Lam k) ξ ε t (Xop (Lam k) 0)‖ := by
  rw [← wq_eq_nk]
  have hnorm := real_entry_le_norm_toComplexMat (tauI (Lam k) ξ ε t (Xop (Lam k) 0))
    (mk (Finset.Ico 0 (2 ^ k)) (Ico_sub k)) emp
  rw [tauI_entry ξ ε t (zero_mem_Lam k)] at hnorm
  exact (exp_lower ξ ε t hε1 ht k).trans ((le_abs_self _).trans hnorm)

/-- **Lower bound in the complex qubit operator norm** (`z = +it`, `t ≥ 0`). -/
theorem nonAnalyticityH_bound_neg_complex (ξ ε t : ℝ) (hε1 : ε < 1) (ht : 0 ≤ t) (k : ℕ) :
    (t / 2) ^ (2 ^ k - 1) *
        Real.exp (-ξ * cε ε * ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) *
        2 ^ k ≤
      ‖tauIℂ (Lam k) ξ ε (-t) (Xop (Lam k) 0)‖ := by
  rw [← wq_eq_nk]
  have hnorm := real_entry_le_norm_toComplexMat (tauI (Lam k) ξ ε (-t) (Xop (Lam k) 0)) emp
    (mk (Finset.Ico 0 (2 ^ k)) (Ico_sub k))
  rw [tauI_entry_neg ξ ε t (zero_mem_Lam k), exp_entry_symm] at hnorm
  exact (exp_lower ξ ε t hε1 ht k).trans ((le_abs_self _).trans hnorm)

/-- **Theorem 3 (`nonAnalyticityH`) on the complex qubit operator algebra `Matrix (B (Lam k)) (B (Lam k)) ℂ`.**
For `ξ > 0`, `ε < 1`, and `|s| ≥ 2 e^{ξ c_ε}`, `‖tauIℂ (Lam k) ξ ε s (Xop (Lam k) 0)‖ → ∞` as `k → ∞`. -/
theorem nonAnalyticityH_complex (ξ ε s : ℝ) (hξ : 0 < ξ) (hε1 : ε < 1)
    (hs : 2 * Real.exp (ξ * cε ε) ≤ |s|) :
    Filter.Tendsto (fun k : ℕ => ‖tauIℂ (Lam k) ξ ε s (Xop (Lam k) 0)‖) Filter.atTop
      Filter.atTop := by
  have hgrow : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ k * Real.exp (-(ξ * cε ε)))
      Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (Real.exp_pos _)
  have hb : ∀ k : ℕ, (2 : ℝ) ^ k * Real.exp (-(ξ * cε ε)) ≤
      ‖tauIℂ (Lam k) ξ ε s (Xop (Lam k) 0)‖ := by
    intro k
    refine (tree_lower hξ hε1 |s| hs k).trans ?_
    rw [wq_eq_nk]
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]; exact nonAnalyticityH_bound_complex ξ ε s hε1 h k
    · rw [abs_of_nonpos h]
      have := nonAnalyticityH_bound_neg_complex ξ ε (-s) hε1 (by linarith) k
      rwa [neg_neg] at this
  exact Filter.tendsto_atTop_mono hb hgrow

/-- **Unit-norm rescaled Theorem 3 (`Ṽ_{x,y} = V_{x,y} / √2`, `‖Ṽ_{x,y}‖ = 1`).**
With the interaction normalized by `1/√2` so that each two-site term has operator norm `1`,
the imaginary-time evolution `tauI (Lam k) ξ ε (s / √2) (Xop (Lam k) 0)` diverges in norm
as `k → ∞` for every `|s| ≥ 2 √2 e^{ξ c_ε}`. -/
theorem nonAnalyticityH_unitNorm (ξ ε s : ℝ) (hξ : 0 < ξ) (hε1 : ε < 1)
    (hs : 2 * Real.sqrt 2 * Real.exp (ξ * cε ε) ≤ |s|) :
    Filter.Tendsto (fun k : ℕ => ‖tauI (Lam k) ξ ε (s / Real.sqrt 2) (Xop (Lam k) 0)‖)
      Filter.atTop Filter.atTop := by
  have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  apply nonAnalyticityH ξ ε (s / Real.sqrt 2) hξ hε1
  rw [abs_div, abs_of_pos hsq, le_div_iff₀ hsq]
  linarith

/-! ### Concrete finite-volume quantum spin-chain realization of `Thm1.QuasiLocal` -/

/-- A matrix `M : Matrix (B Λ) (B Λ) ℂ` on the qubit Hilbert space `(ℂ²)^{⊗ Λ}` is a
configuration-local observable supported on `X ⊆ ℤ` if it is diagonal in the computational basis
and its eigenvalue `M S S` depends only on the spin configuration `S ∩ X` inside `X`. -/
def IsSpinDiagLocal (Λ X : Finset ℤ) (M : Matrix (B Λ) (B Λ) ℂ) : Prop :=
  (∀ T S : B Λ, T ≠ S → M T S = 0) ∧
  (∀ S₁ S₂ : B Λ, (S₁ : Finset ℤ) ∩ X = (S₂ : Finset ℤ) ∩ X → M S₁ S₁ = M S₂ S₂)

/-- The local subalgebra `L(X) ⊆ Matrix (B Λ) (B Λ) ℂ` of spin observables on `X`. -/
def spinLocalSubalgebra (Λ X : Finset ℤ) : Subalgebra ℂ (Matrix (B Λ) (B Λ) ℂ) where
  carrier := {M | IsSpinDiagLocal Λ X M}
  one_mem' := ⟨fun T S h => by simp [Matrix.one_apply, h], fun _ _ _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun T S h => ?_, fun S₁ S₂ h => ?_⟩
    · classical
      rw [Matrix.mul_apply, Finset.sum_eq_single T
        (fun U _ hU => by rw [ha1 T U (Ne.symm hU), zero_mul]) (by simp),
        hb1 T S h, mul_zero]
    · classical
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single S₁ (fun U _ hU => by rw [ha1 S₁ U (Ne.symm hU), zero_mul]) (by simp),
        Finset.sum_eq_single S₂ (fun U _ hU => by rw [ha1 S₂ U (Ne.symm hU), zero_mul]) (by simp),
        ha2 S₁ S₂ h, hb2 S₁ S₂ h]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun T S h => by simp [ha1 T S h, hb1 T S h],
      fun S₁ S₂ h => by simp [ha2 S₁ S₂ h, hb2 S₁ S₂ h]⟩
  algebraMap_mem' := fun c =>
    ⟨fun T S h => by simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h],
      fun _ _ _ => by simp [Algebra.algebraMap_eq_smul_one]⟩

/-- Concrete finite-volume quantum spin-chain realization of `Thm1.QuasiLocal` on the
complex qubit matrix algebra `Matrix (B Λ) (B Λ) ℂ`. -/
def spinChainQuasiLocal (Λ : Finset ℤ) : Thm1.QuasiLocal (Matrix (B Λ) (B Λ) ℂ) where
  L := spinLocalSubalgebra Λ
  mono := by
    rintro X Y hXY M ⟨h1, h2⟩
    refine ⟨h1, fun S₁ S₂ h => h2 S₁ S₂ ?_⟩
    have hX : X = Y ∩ X := (Finset.inter_eq_right.2 hXY).symm
    rw [hX, ← Finset.inter_assoc, h, Finset.inter_assoc]
  comm := by
    rintro X Y _ a ⟨ha1, _⟩ b ⟨hb1, _⟩
    ext T S
    classical
    rw [Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single T (fun U _ hU => by rw [ha1 T U (Ne.symm hU), zero_mul]) (by simp),
      Finset.sum_eq_single T (fun U _ hU => by rw [hb1 T U (Ne.symm hU), zero_mul]) (by simp)]
    by_cases hTS : T = S
    · subst hTS; exact mul_comm _ _
    · simp [ha1 T S hTS, hb1 T S hTS]

/-- Every site occupation operator `Nopℂ Λ x = |1⟩⟨1|_x` belongs to `(spinChainQuasiLocal Λ).L {x}`. -/
theorem Nopℂ_mem_spinChainQuasiLocal (Λ : Finset ℤ) (x : ℤ) :
    Nopℂ Λ x ∈ (spinChainQuasiLocal Λ).L {x} := by
  change IsSpinDiagLocal Λ {x} (Nopℂ Λ x)
  refine ⟨fun T S h => by simp [Nopℂ, toComplexMat, Nop, h], fun S₁ S₂ h => ?_⟩
  have hx : x ∈ (S₁ : Finset ℤ) ↔ x ∈ (S₂ : Finset ℤ) := by
    have := Finset.ext_iff.1 h x
    simpa using this
  by_cases h1 : x ∈ (S₁ : Finset ℤ)
  · have h2 : x ∈ (S₂ : Finset ℤ) := hx.1 h1
    simp [Nopℂ, toComplexMat, Nop, h1, h2]
  · have h2 : x ∉ (S₂ : Finset ℤ) := fun h2 => h1 (hx.2 h2)
    simp [Nopℂ, toComplexMat, Nop, h1, h2]

end

end Thm3
