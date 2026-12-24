module

public import RieszChaos.Proofs.Dyson
public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linearised propagator on an interval (task 1(ii))

For a continuous bounded generator `T : ℝ → 𝔸` the propagator is the two-parameter
Dyson sum `U t s = ∑_n D_n^{(s)}(t)` (base point `s`, see `Proofs/Dyson.lean`).
Composition follows from uniqueness for the linear ODE `x' = -T x`.
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Filter Topology Set

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Two-parameter Dyson propagator `U t s` (base point `s`). -/
noncomputable def pr_U (T : ℝ → 𝔸) (t s : ℝ) : 𝔸 := ∑' n, pr_dyson T s n t

/-- `U s s = 1`. -/
theorem pr_U_self (T : ℝ → 𝔸) (s : ℝ) : pr_U T s s = 1 := pr_W_at_base T s

/-- The integral equation `U t s = 1 - ∫_s^t T r U r s dr`. -/
theorem pr_U_integral_eq {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (s t : ℝ) :
    pr_U T t s = 1 - ∫ r in s..t, T r * pr_U T r s :=
  pr_W_integral_eq hT hM s t

/-- Lipschitz bound for the right-hand side `x ↦ -(T t * x)`. -/
theorem pr_neg_mul_lipschitz {T : ℝ → 𝔸} {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (hM0 : 0 ≤ M)
    (t : ℝ) : LipschitzWith (Real.toNNReal M) (fun x : 𝔸 => -(T t * x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
  have e : -(T t * x) - -(T t * y) = -(T t * (x - y)) := by rw [mul_sub]; abel
  rw [e, norm_neg]
  calc ‖T t * (x - y)‖ ≤ ‖T t‖ * ‖x - y‖ := norm_mul_le _ _
    _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)

/-- Composition `U t s * U s r = U t r`, by uniqueness for `x' = -T x`. -/
theorem pr_U_comp {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (t s r : ℝ) : pr_U T t s * pr_U T s r = pr_U T t r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hx : ∀ τ, HasDerivAt (fun σ => pr_U T σ s * pr_U T s r)
      (-(T τ * (pr_U T τ s * pr_U T s r))) τ ∧ (pr_U T τ s * pr_U T s r) ∈ (univ : Set 𝔸) := by
    intro τ
    refine ⟨?_, trivial⟩
    have h := (pr_W_hasDerivAt hT hM s τ).mul_const (pr_U T s r)
    rw [neg_mul, mul_assoc] at h
    exact h
  have hy : ∀ τ, HasDerivAt (fun σ => pr_U T σ r) (-(T τ * pr_U T τ r)) τ ∧
      pr_U T τ r ∈ (univ : Set 𝔸) := fun τ => ⟨pr_W_hasDerivAt hT hM r τ, trivial⟩
  have heq := ODE_solution_unique_univ (v := fun τ (x : 𝔸) => -(T τ * x))
    (s := fun _ => univ) (K := Real.toNNReal M)
    (fun τ => (pr_neg_mul_lipschitz hM hM0 τ).lipschitzOnWith) hx hy
    (t₀ := s) (by rw [pr_U_self, one_mul])
  exact congrFun heq t

/-- Existence of the linearised propagator (frozen statement `exists_isLinearisedPropagator`,
`RieszChaos/Setting/Linearised.lean`). -/
theorem exists_isLinearisedPropagator_proof {μ : Measure Phase} {a b : ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hrep : ∀ t ∈ Set.Icc a b, RepresentsIntegralOperator (K t) (T t))
    (hcont : ContinuousOn T (Set.Icc a b)) :
    ∃ U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      IsLinearisedPropagator (Set.Icc a b) K T U := by
  by_cases hab : a ≤ b
  · set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r => T (Set.projIcc a b hab r) with hTt
    have hTc : Continuous Tt :=
      hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun x => (Set.projIcc a b hab x).2)
    obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
    have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc a b hab r).2
    have hTeq : ∀ r ∈ Set.Icc a b, Tt r = T r := fun r hr => by
      simp [hTt, Set.projIcc_of_mem hab hr]
    have hUc : ∀ s, Continuous fun r => pr_U Tt r s := fun s =>
      continuous_iff_continuousAt.2 fun x => (pr_W_hasDerivAt hTc hTb s x).continuousAt
    refine ⟨fun t s => pr_U Tt t s, ⟨fun s _ => pr_U_self Tt s, fun t _ s _ r _ => ?_,
      fun s hs t ht f => ?_, fun s hs t ht f => ?_, fun t ht => hrep t ht⟩⟩
    · exact pr_U_comp hTc hTb t s r
    · show pr_U Tt t s f = f - ∫ r in s..t, T r (pr_U Tt r s f)
      have hint : IntervalIntegrable (fun r => Tt r * pr_U Tt r s) volume s t :=
        (hTc.mul (hUc s)).intervalIntegrable s t
      have hL : (∫ r in s..t, Tt r * pr_U Tt r s) f = ∫ r in s..t, (Tt r * pr_U Tt r s) f :=
        ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f).intervalIntegral_comp_comm hint).symm
      have h1 : pr_U Tt t s f = (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f := by
        rw [← pr_U_integral_eq hTc hTb s t]
      have h2 : (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f =
          f - (∫ r in s..t, Tt r * pr_U Tt r s) f := rfl
      rw [h1, h2, hL]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
      rw [hTeq r (Set.uIcc_subset_Icc hs ht hr)]
    · show IntervalIntegrable (fun r => T r (pr_U Tt r s f)) volume s t
      have hc : Continuous fun r => Tt r (pr_U Tt r s f) :=
        hTc.clm_apply ((hUc s).clm_apply continuous_const)
      refine (hc.intervalIntegrable s t).congr_ae ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => ?_)
      show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
      rw [hTeq r (Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr))]
  · have hS : Set.Icc a b = ∅ := Set.Icc_eq_empty hab
    exact ⟨fun _ _ => 1, by constructor <;> intros <;> simp_all⟩

end RieszChaos.Proofs
