import QTO.State

/-!
# Finite-volume transfer operators (Lemma finiteVolume)

The finite-volume Gibbs functionals `Tr_a(Q) = Tr(e^{-βH_{[1,a]}} Q)` and the finite-volume QBP
transfer operators `L_{(N,a)}` enter through the following data.

* (**Hastings identity**, external input) `Tr_{a+N}(Q) = Tr_a(L_{(N,a+N)} Q)` for
  `Q ∈ 𝒜_{[1,a+N]}`, and `L_{(N,a+N)}` maps `𝒜_{[1,a+N]}` into `𝒜_{[1,a]}`;
* (**boundary error**, output of the QBP layer) `‖L_{(N,a+N)} Q − L_N Q‖ ≤ 𝒵_N ε(a) ‖Q‖` for local
  `Q ∈ 𝒜_{[1,a+N]}`, where `ε` is summable along arithmetic progressions of step `N`.

The sequential product `L^{[n]}_{(N,m+nN)}` is compared with `L_N^n` by a telescoping sum in which
every bulk factor is a *power* of `L_N`, so that the Perron–Frobenius bound
`‖L_N^k‖ ≤ 2D²μ^k` is used instead of a product of one-step bounds. A one-line Grönwall argument
closes the estimate once `S_ε(m)` is small.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- Finite-volume Gibbs functionals `Tr_a(e^{-βH_{[1,a]}} ·)` on the half chain. -/
structure Gibbs (C : Chain 𝔄) where
  Gw : ℕ → PosFun 𝔄
  Z_pos : ∀ a, 0 < (Gw a).one

namespace Gibbs

variable {C : Chain 𝔄} (G : Gibbs C)

/-- The partition function `𝒵_{[1,a]}`. -/
def Zg (a : ℕ) : ℝ := (G.Gw a).one

/-- The Gibbs state `ω^{[1,a]}_β`. -/
def ω (a : ℕ) (Q : 𝔄) : ℂ := G.Gw a Q / G.Zg a

lemma ω_one (a : ℕ) : G.ω a 1 = 1 := by
  unfold ω Zg; rw [(G.Gw a).one_eq]
  exact div_self (by exact_mod_cast (G.Z_pos a).ne')

lemma norm_ω_le (a : ℕ) (Q : 𝔄) : ‖G.ω a Q‖ ≤ 2 * ‖Q‖ := by
  unfold ω
  have hZ : 0 < G.Zg a := G.Z_pos a
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
  have := (G.Gw a).norm_le Q
  unfold Zg at *; linarith

lemma ω_sub (a : ℕ) (X Y : 𝔄) : G.ω a (X - Y) = G.ω a X - G.ω a Y := by
  unfold ω; rw [map_sub, sub_div]

lemma ω_smul (a : ℕ) (c : ℂ) (X : 𝔄) : G.ω a (c • X) = c * G.ω a X := by
  unfold ω; rw [map_smul, smul_eq_mul, mul_div_assoc]

/-- Positive elements bounded below by `κ` have `ω`-value real and `≥ κ`. -/
lemma ω_lower {X : 𝔄} {κ : ℝ} (a : ℕ) (h : sc κ ≤ X) : ∃ r : ℝ, G.ω a X = r ∧ κ ≤ r := by
  obtain ⟨s, hs0, hs⟩ := (G.Gw a).pos (sub_nonneg.mpr h)
  have hZ := G.Z_pos a
  have e : G.Gw a X = s + κ * G.Zg a := by
    have : (G.Gw a).toLin (X - sc κ) = s := hs
    rw [map_sub] at this
    change G.Gw a X - G.Gw a (sc κ) = s at this
    rw [(G.Gw a).map_sc] at this; unfold Zg; rw [← this]; ring
  refine ⟨s / G.Zg a + κ, ?_, by have : 0 ≤ s / G.Zg a := div_nonneg hs0 hZ.le; linarith⟩
  have hZc : (G.Zg a : ℂ) ≠ 0 := by exact_mod_cast (G.Z_pos a).ne'
  unfold ω; rw [e]; push_cast
  rw [add_div, mul_div_assoc, div_self hZc, mul_one]

end Gibbs

/-- Finite-volume QBP data at fixed `N`, compatible with the Gibbs functionals. -/
structure Hastings {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (G : Gibbs C)
    (q : QBPType C N ℓ K Ξ) where
  /-- `Lf a = L_{(N,a+N)} : 𝒜_{[1,a+N]} → 𝒜_{[1,a]}`. -/
  Lf : ℕ → 𝔄 →ₗ[ℂ] 𝔄
  Lf_loc : ∀ a X, X ∈ C.loc (I1 (a + N)) → Lf a X ∈ C.loc (I1 a)
  transfer : ∀ a X, X ∈ C.loc (I1 (a + N)) → G.Gw (a + N) X = G.Gw a (Lf a X)
  ε : ℕ → ℝ
  ε_tail : TailFn ε N
  close : ∀ a X, X ∈ C.loc (I1 (a + N)) → ‖Lf a X - q.M X‖ ≤ C.Z N * ε a * ‖X‖

namespace Hastings

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} {G : Gibbs C} {q : QBPType C N ℓ K Ξ}
variable (H : Hastings G q)

/-- The sequential product `L^{[n]}_{(N,m+nN)} = L_{(N,m+N)} ∘ ⋯ ∘ L_{(N,m+nN)}`. -/
def Fseq : ℕ → ℕ → 𝔄 → 𝔄
  | _, 0, X => X
  | m, n + 1, X => H.Lf m (Fseq (m + N) n X)

lemma Fseq_zero (m : ℕ) (X : 𝔄) : H.Fseq m 0 X = X := rfl
lemma Fseq_succ (m n : ℕ) (X : 𝔄) : H.Fseq m (n + 1) X = H.Lf m (H.Fseq (m + N) n X) := rfl

lemma Fseq_loc (n : ℕ) : ∀ m X, X ∈ C.loc (I1 (m + n * N)) → H.Fseq m n X ∈ C.loc (I1 m) := by
  induction n with
  | zero => intro m X hX; rw [Fseq_zero]; simpa using hX
  | succ n ih =>
    intro m X hX
    apply H.Lf_loc
    apply ih
    convert hX using 3; ring

/-- Iterated Hastings identity: `Tr_{m+nN}(Q) = Tr_m(L^{[n]} Q)`. -/
lemma Gw_Fseq (n : ℕ) : ∀ m X, X ∈ C.loc (I1 (m + n * N)) →
    G.Gw (m + n * N) X = G.Gw m (H.Fseq m n X) := by
  induction n with
  | zero => intro m X _; simp [Fseq_zero]
  | succ n ih =>
    intro m X hX
    have hX' : X ∈ C.loc (I1 (m + N + n * N)) := by convert hX using 3; ring
    rw [show m + (n + 1) * N = m + N + n * N by ring, ih (m + N) X hX', Fseq_succ,
      H.transfer m _ (H.Fseq_loc n (m + N) X hX')]

lemma Fseq_one_loc (m n : ℕ) : (1 : 𝔄) ∈ C.loc (I1 (m + n * N)) := C.one_mem _

/-- The telescoping identity
`L^{[n]} X − L^n X = Σ_{k<n} L^k (L_{(N,m+(k+1)N)} − L)(L^{[n-k-1]} X)`. -/
lemma tele (n : ℕ) : ∀ m X, H.Fseq m n X - q.Lit n X =
    ∑ k ∈ range n, q.Lit k (H.Lf (m + k * N) (H.Fseq (m + (k + 1) * N) (n - k - 1) X) -
      q.M (H.Fseq (m + (k + 1) * N) (n - k - 1) X)) := by
  induction n with
  | zero => intro m X; simp [Fseq_zero, QBPType.Lit_zero]
  | succ n ih =>
    intro m X
    rw [sum_range_succ', Fseq_succ, QBPType.Lit_succ']
    have hs : ∀ k ∈ range n, q.Lit (k + 1) (H.Lf (m + (k + 1) * N)
        (H.Fseq (m + (k + 1 + 1) * N) (n + 1 - (k + 1) - 1) X) -
        q.M (H.Fseq (m + (k + 1 + 1) * N) (n + 1 - (k + 1) - 1) X)) =
        q.M (q.Lit k (H.Lf (m + N + k * N) (H.Fseq (m + N + (k + 1) * N) (n - k - 1) X) -
          q.M (H.Fseq (m + N + (k + 1) * N) (n - k - 1) X))) := by
      intro k _
      rw [QBPType.Lit_succ', show n + 1 - (k + 1) - 1 = n - k - 1 by omega,
        show m + (k + 1) * N = m + N + k * N by ring,
        show m + (k + 1 + 1) * N = m + N + (k + 1) * N by ring]
    have h0 : q.Lit 0 (H.Lf (m + 0 * N) (H.Fseq (m + (0 + 1) * N) (n + 1 - 0 - 1) X) -
        q.M (H.Fseq (m + (0 + 1) * N) (n + 1 - 0 - 1) X)) =
        H.Lf m (H.Fseq (m + N) n X) - q.M (H.Fseq (m + N) n X) := by
      rw [QBPType.Lit_zero, show n + 1 - 0 - 1 = n by omega, show m + (0 + 1) * N = m + N by ring,
        show m + 0 * N = m by ring]
    rw [sum_congr rfl hs, ← PMap.map_sum, ← ih (m + N) X, h0, PMap.map_sub]
    abel

end Hastings

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

lemma hTilt_B : (q.hTilt hS hTH).B = Dc K ^ 2 := by
  simp [Tilt.B, hTilt]

/-- `‖L^k X‖ ≤ 2D²μ^k ‖X‖`. -/
lemma norm_Lit_le (k : ℕ) (X : 𝔄) : ‖q.Lit k X‖ ≤ 2 * Dc K ^ 2 * q.mu ^ k * ‖X‖ := by
  have := (q.hTilt hS hTH).norm_Mseg 0 k X
  rwa [q.Mseg_eq_Lit _ (fun _ => rfl), q.hTilt_B, q.hTilt_Lam] at this

/-- `𝒵_N / μ ≤ K² D²`. -/
lemma Z_div_mu_le : C.Z N / q.mu ≤ K ^ 2 * Dc K ^ 2 := by
  have h := (q.hvec_spec hS hTH).2.2.2.2.1
  have hμ := q.mu_pos hS hTH
  have hK : 0 < K := by linarith [hS.K1]
  have hD := Dc_pos hS.K1
  rw [div_le_iff₀ hμ]
  rw [div_le_iff₀ (by positivity)] at h
  linarith

end QBPType

namespace Hastings

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} {G : Gibbs C} {q : QBPType C N ℓ K Ξ}
variable (H : Hastings G q) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)

/-- The smallness condition on the left boundary. -/
def Small (m : ℕ) : Prop := 2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) * Ssum H.ε N m ≤ 1 / 2

include hS in
lemma Small_mono {m m' : ℕ} (hm : m ≤ m') (h : H.Small m) : H.Small m' := by
  unfold Small at *
  have hK : 0 < K := by linarith [hS.K1]
  have hD := Dc_pos hS.K1
  have := H.ε_tail.S_anti hm
  have : 0 ≤ 2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) := by positivity
  nlinarith

include hS hTH

/-- One telescoping estimate: the error is `2D² (𝒵_N/μ) S_ε(m) · sup_k μ^{-k}‖L^{[k]}‖`. -/
lemma tele_bound (n m : ℕ) (X : 𝔄) (hX : X ∈ C.loc (I1 (m + n * N))) (Γ : ℝ) (hΓ : 0 ≤ Γ)
    (hind : ∀ k < n, ‖H.Fseq (m + (k + 1) * N) (n - k - 1) X‖ ≤ Γ * q.mu ^ (n - k - 1) * ‖X‖) :
    ‖H.Fseq m n X - q.Lit n X‖ ≤
      2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) * Ssum H.ε N m * Γ * q.mu ^ n * ‖X‖ := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have hZ := C.Z_pos N
  rw [H.tele n m X]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ k ∈ range n, ‖q.Lit k (H.Lf (m + k * N) (H.Fseq (m + (k + 1) * N) (n - k - 1) X) -
      q.M (H.Fseq (m + (k + 1) * N) (n - k - 1) X))‖ ≤
      2 * Dc K ^ 2 * (C.Z N / q.mu) * H.ε (m + k * N) * Γ * q.mu ^ n * ‖X‖ := by
    intro k hk
    have hkn : k < n := mem_range.mp hk
    set Y := H.Fseq (m + (k + 1) * N) (n - k - 1) X
    have hYloc : Y ∈ C.loc (I1 (m + k * N + N)) := by
      have := H.Fseq_loc (n - k - 1) (m + (k + 1) * N) X (by
        have : (k + 1) * N + (n - k - 1) * N = n * N := by
          rw [← add_mul]; congr 1; omega
        rw [show m + (k + 1) * N + (n - k - 1) * N = m + n * N by rw [add_assoc, this]]
        exact hX)
      convert this using 3; ring
    have hε := H.ε_tail.nonneg (m + k * N)
    have h1 := q.norm_Lit_le hS hTH k (H.Lf (m + k * N) Y - q.M Y)
    have h2 := H.close (m + k * N) Y hYloc
    have h3 := hind k hkn
    have hpow : q.mu ^ k * q.mu ^ (n - k - 1) * q.mu = q.mu ^ n := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    calc ‖q.Lit k (H.Lf (m + k * N) Y - q.M Y)‖
        ≤ 2 * Dc K ^ 2 * q.mu ^ k * ‖H.Lf (m + k * N) Y - q.M Y‖ := h1
      _ ≤ 2 * Dc K ^ 2 * q.mu ^ k * (C.Z N * H.ε (m + k * N) * (Γ * q.mu ^ (n - k - 1) * ‖X‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 2 * Dc K ^ 2 * (C.Z N / q.mu) * H.ε (m + k * N) * Γ *
            (q.mu ^ k * q.mu ^ (n - k - 1) * q.mu) * ‖X‖ := by field_simp
      _ = _ := by rw [hpow]
  refine le_trans (sum_le_sum hterm) ?_
  rw [← sum_mul, ← sum_mul, ← sum_mul, ← mul_sum]
  have hsum : ∑ k ∈ range n, H.ε (m + k * N) ≤ Ssum H.ε N m :=
    (H.ε_tail.summ m).sum_le_tsum _ (fun s _ => H.ε_tail.nonneg _)
  have hZμ := q.Z_div_mu_le hS hTH
  have hS0 : 0 ≤ ∑ k ∈ range n, H.ε (m + k * N) := sum_nonneg fun _ _ => H.ε_tail.nonneg _
  have := norm_nonneg X
  have : 0 ≤ C.Z N / q.mu := by positivity
  gcongr

/-- **Grönwall.** If `S_ε(m)` is small, `‖L^{[n]}_{(N,m+nN)} X‖ ≤ 4D² μ^n ‖X‖`. -/
lemma Fseq_bound (n : ℕ) : ∀ m, H.Small m → ∀ X ∈ C.loc (I1 (m + n * N)),
    ‖H.Fseq m n X‖ ≤ 4 * Dc K ^ 2 * q.mu ^ n * ‖X‖ := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm X hX
  have hind : ∀ k < n, ‖H.Fseq (m + (k + 1) * N) (n - k - 1) X‖ ≤
      (4 * Dc K ^ 2) * q.mu ^ (n - k - 1) * ‖X‖ := by
    intro k hk
    apply ih (n - k - 1) (by omega) _ (H.Small_mono hS (by omega) hm)
    have : (k + 1) * N + (n - k - 1) * N = n * N := by rw [← add_mul]; congr 1; omega
    rw [show m + (k + 1) * N + (n - k - 1) * N = m + n * N by rw [add_assoc, this]]
    exact hX
  have ht := H.tele_bound hS hTH n m X hX _ (by positivity) hind
  have hL := q.norm_Lit_le hS hTH n X
  have hsm : 2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) * Ssum H.ε N m ≤ 1 / 2 := hm
  calc ‖H.Fseq m n X‖ ≤ ‖q.Lit n X‖ + ‖H.Fseq m n X - q.Lit n X‖ := by
        have := norm_add_le (q.Lit n X) (H.Fseq m n X - q.Lit n X); simpa using this
    _ ≤ 2 * Dc K ^ 2 * q.mu ^ n * ‖X‖ +
        2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2) * Ssum H.ε N m * (4 * Dc K ^ 2) * q.mu ^ n * ‖X‖ :=
        add_le_add hL ht
    _ ≤ 4 * Dc K ^ 2 * q.mu ^ n * ‖X‖ := by
        have h0 : 0 ≤ 4 * Dc K ^ 2 * q.mu ^ n * ‖X‖ := by positivity
        nlinarith

/-- **Lemma finiteVolume (i).** For `S_ε(m)` small and `X ∈ 𝒜_{[1,m+nN]}`,
`‖μ^{-n} L^{[n]} X − ρ_H(X) h_N‖ ≤ ‖μ^{-n} L^n X − ρ_H(X) h_N‖ + 8 K² D⁶ S_ε(m) ‖X‖`. -/
theorem finiteVolume (n m : ℕ) (hm : H.Small m) (X : 𝔄) (hX : X ∈ C.loc (I1 (m + n * N))) :
    ‖(q.mu ^ n)⁻¹ • H.Fseq m n X - (q.mu ^ n)⁻¹ • q.Lit n X‖ ≤
      8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖X‖ := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have hind : ∀ k < n, ‖H.Fseq (m + (k + 1) * N) (n - k - 1) X‖ ≤
      (4 * Dc K ^ 2) * q.mu ^ (n - k - 1) * ‖X‖ := by
    intro k hk
    apply H.Fseq_bound hS hTH (n - k - 1) _ (H.Small_mono hS (by omega) hm)
    have : (k + 1) * N + (n - k - 1) * N = n * N := by rw [← add_mul]; congr 1; omega
    rw [show m + (k + 1) * N + (n - k - 1) * N = m + n * N by rw [add_assoc, this]]
    exact hX
  have ht := H.tele_bound hS hTH n m X hX _ (by positivity) hind
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖H.Fseq m n X - q.Lit n X‖ ≤ _ := ht
    _ = q.mu ^ n * (8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖X‖) := by ring

end Hastings

end QTO
