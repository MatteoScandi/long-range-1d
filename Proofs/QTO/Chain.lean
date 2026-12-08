import QTO.PMap

/-!
# The half-chain quasi-local algebra

We axiomatise the half-chain algebra `𝒜_ℕ` of a one-dimensional quantum spin system through the
standard properties of local algebras, normalised partial traces, translations and the unnormalised
partial trace weighted by `e^{-βH_{[1,N]}}`. These are the only properties used in the section.

* `loc S`: the local algebra of the region `S ⊆ ℤ` (closed `⋆`-subalgebras, monotone in `S`,
  commuting for disjoint regions).
* `E k = 𝔼_{[1,k]}`: the conditional expectation onto `𝒜_{[1,k]}` (normalised partial trace).
  `E 0 X = tr(X) 𝟙` with `tr` the tracial state. Quasi-locality: `‖X − E k X‖ → 0`.
* `T k`: translation by `k` sites to the right.
* `Sl N (X) = T_{-N} Tr_{[1,N]}(e^{-βH_{[1,N]}} X)`, with `Z N = Tr(e^{-βH_{[1,N]}}) = 𝒵_N`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

/-- The interval `[1,k]` as a region. -/
abbrev I1 (k : ℕ) : Set ℤ := Icc 1 (k : ℤ)

/-- The axiomatised half-chain algebra. -/
structure Chain (𝔄 : Type*) [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] where
  loc : Set ℤ → StarSubalgebra ℂ 𝔄
  loc_mono : ∀ {S S' : Set ℤ}, S ⊆ S' → loc S ≤ loc S'
  loc_closed : ∀ S, IsClosed (loc S : Set 𝔄)
  loc_comm : ∀ {S S' : Set ℤ} {a b : 𝔄}, a ∈ loc S → b ∈ loc S' → Disjoint S S' → Commute a b
  E : ℕ → PMap 𝔄
  E_mem : ∀ k X, E k X ∈ loc (I1 k)
  E_id : ∀ k X, X ∈ loc (I1 k) → E k X = X
  E_norm : ∀ k X, ‖E k X‖ ≤ ‖X‖
  E_left : ∀ k a X, a ∈ loc (I1 k) → E k (a * X) = a * E k X
  E_right : ∀ k a X, a ∈ loc (I1 k) → E k (X * a) = E k X * a
  E_tower : ∀ {k k' : ℕ} (X : 𝔄), k ≤ k' → E k (E k' X) = E k X
  tr : 𝔄 →ₗ[ℂ] ℂ
  E_zero : ∀ X, E 0 X = tr X • (1 : 𝔄)
  quasiLocal : ∀ X, Tendsto (fun k => ‖X - E k X‖) atTop (𝓝 0)
  T : ℕ → 𝔄 →⋆ₐ[ℂ] 𝔄
  T_zero : ∀ X, T 0 X = X
  T_add : ∀ k l X, T (k + l) X = T k (T l X)
  T_mem : ∀ (k : ℕ) (X : 𝔄), T k X ∈ loc (Ici ((k : ℤ) + 1))
  T_norm : ∀ k X, ‖T k X‖ = ‖X‖
  T_loc : ∀ (k b : ℕ) (X : 𝔄), X ∈ loc (I1 b) → T k X ∈ loc (I1 (k + b))
  Z : ℕ → ℝ
  Z_pos : ∀ N, 0 < Z N
  Sl : ℕ → PMap 𝔄
  Sl_norm : ∀ N X, ‖Sl N X‖ ≤ Z N * ‖X‖
  Sl_one : ∀ N, Sl N 1 = sc (Z N)
  Sl_scalar : ∀ N Y, Y ∈ loc (I1 N) → IsSelfAdjoint Y → ∃ c : ℝ, Sl N Y = sc c
  Sl_mul_T : ∀ N X W, Sl N (X * T N W) = Sl N X * W
  Sl_loc : ∀ N j X, X ∈ loc (I1 (N + j)) → Sl N X ∈ loc (I1 j)
  E_Sl : ∀ N k X, E k (Sl N X) = Sl N (E (N + k) X)

namespace Chain

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] (C : Chain 𝔄)

lemma one_mem (S : Set ℤ) : (1 : 𝔄) ∈ C.loc S := (C.loc S).one_mem

lemma E_one (k : ℕ) : C.E k 1 = 1 := C.E_id k 1 (C.one_mem _)

lemma E_sc (k : ℕ) (r : ℝ) : C.E k (sc r) = sc r := by
  rw [PMap.map_sc, E_one, ← sc_eq_smul]

lemma E_E (k : ℕ) (X : 𝔄) : C.E k (C.E k X) = C.E k X := C.E_id k _ (C.E_mem k X)

lemma sc_mem (S : Set ℤ) (r : ℝ) : (sc r : 𝔄) ∈ C.loc S := by
  rw [sc_eq_smul]
  have : ((r : ℂ) • (1 : 𝔄)) ∈ C.loc S := (C.loc S).smul_mem (C.one_mem S) r
  simpa using this

lemma star_mem {S : Set ℤ} {a : 𝔄} (h : a ∈ C.loc S) : star a ∈ C.loc S :=
  StarMemClass.star_mem h

lemma mul_mem {S : Set ℤ} {a b : 𝔄} (ha : a ∈ C.loc S) (hb : b ∈ C.loc S) : a * b ∈ C.loc S :=
  (C.loc S).mul_mem ha hb

lemma I1_mono {k k' : ℕ} (h : k ≤ k') : I1 k ⊆ I1 k' := by
  intro x hx; simp only [mem_Icc] at hx ⊢; constructor <;> [exact hx.1; exact le_trans hx.2 (by exact_mod_cast h)]

lemma loc_I1_mono {k k' : ℕ} (h : k ≤ k') {a : 𝔄} (ha : a ∈ C.loc (I1 k)) : a ∈ C.loc (I1 k') :=
  C.loc_mono (I1_mono h) ha

/-- Elements of `𝒜_{[1,k]}` commute with the right algebra `T_k(𝒜)`. -/
lemma comm_T {k : ℕ} {a : 𝔄} (ha : a ∈ C.loc (I1 k)) (Y : 𝔄) : Commute a (C.T k Y) := by
  apply C.loc_comm ha (C.T_mem k Y)
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [mem_Icc, mem_Ici] at hx hx'
  omega

lemma Sl_T (N : ℕ) (W : 𝔄) : C.Sl N (C.T N W) = sc (C.Z N) * W := by
  have := C.Sl_mul_T N 1 W
  rwa [one_mul, C.Sl_one] at this

/-- The scalar of a positive element in `𝒜_{[1,N]}` under the slice map is nonnegative. -/
lemma Sl_scalar_nonneg [Nontrivial 𝔄] (N : ℕ) {Y : 𝔄} (hY : Y ∈ C.loc (I1 N)) (h0 : 0 ≤ Y) :
    ∃ c : ℝ, 0 ≤ c ∧ C.Sl N Y = sc c := by
  obtain ⟨c, hc⟩ := C.Sl_scalar N Y hY h0.isSelfAdjoint
  refine ⟨c, ?_, hc⟩
  have := (C.Sl N).map_nonneg h0
  rw [hc, ← sc_zero] at this
  exact sc_le_sc_iff.mp this

end Chain

end QTO
