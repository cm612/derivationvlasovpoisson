module

public import RieszChaos.Proofs.KernelP2
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.BeTerminalRep
public import RieszChaos.Proofs.BeTerminalC

/-!
# Operator helpers for the initial-time backward identity

Derivative of `x ↦ 1 - (U_{t,x})^* U_{t,x}` for the Dyson propagator of a continuous generator,
representation lemmas for differences and negatives of represented operators, and continuity of
kernel compositions with a parameter.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

section Deriv

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Derivative in the second time variable of the Dyson propagator `x ↦ U_{t,x}`. -/
theorem bi_pr_U_hasDerivAt {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hT : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t σ : ℝ) :
    HasDerivAt (fun x => pr_U T t x) (pr_U T t σ * T σ) σ := by
  have hcont : Continuous fun r => pr_U T t r * T r :=
    ((kp_pr_U_cont hT hM).comp (continuous_const.prodMk continuous_id)).mul hT
  have hI : ∀ x, ∫ r in x..t, pr_U T t r * T r =
      (∫ r in (0 : ℝ)..t, pr_U T t r * T r) - ∫ r in (0 : ℝ)..x, pr_U T t r * T r :=
    fun x => (intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable 0 t)
      (hcont.intervalIntegrable 0 x)).symm
  have hfun : (fun x => pr_U T t x) = fun x => 1 -
      ((∫ r in (0 : ℝ)..t, pr_U T t r * T r) - ∫ r in (0 : ℝ)..x, pr_U T t r * T r) := by
    funext x
    rw [kp_pr_U_back hT hM t x, hI x]
  rw [hfun]
  have hd := (hcont.integral_hasStrictDerivAt 0 σ).hasDerivAt
  have h1 := (hasDerivAt_const σ (∫ r in (0 : ℝ)..t, pr_U T t r * T r)).sub hd
  have h2 := h1.const_sub 1
  rw [zero_sub, neg_neg] at h2
  exact h2

/-- Derivative of `x ↦ 1 - U_{t,x}^* U_{t,x}`. -/
theorem bi_P_hasDerivAt {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hT : Continuous T)
    {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (t σ : ℝ) :
    HasDerivAt (fun x => 1 - (pr_U T t x)† * pr_U T t x)
      (-(T σ + (T σ)†) + (T σ)† * (1 - (pr_U T t σ)† * pr_U T t σ)
        + (1 - (pr_U T t σ)† * pr_U T t σ) * T σ) σ := by
  have hV := bi_pr_U_hasDerivAt hT hM t σ
  have hA : HasDerivAt (fun x => ContinuousLinearMap.adjoint (pr_U T t x))
      (ContinuousLinearMap.adjoint (pr_U T t σ * T σ)) σ :=
    hasDerivWithinAt_univ.mp (rb_adjoint_hasDerivWithinAt (I := univ) hV.hasDerivWithinAt)
  have hm := hA.mul hV
  have hc := (hasDerivAt_const σ (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).sub hm
  convert hc using 1
  have hadj : ContinuousLinearMap.adjoint (pr_U T t σ * T σ) =
      ContinuousLinearMap.adjoint (T σ) * ContinuousLinearMap.adjoint (pr_U T t σ) :=
    ContinuousLinearMap.adjoint_comp _ _
  rw [hadj]
  noncomm_ring

end Deriv

section Rep

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Negatives of represented operators. -/
theorem bi_rep_neg {P : Phase → Phase → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : RepresentsIntegralOperator P A) :
    RepresentsIntegralOperator (fun z z' => -P z z') (-A) := by
  intro φ
  have e : (-A) φ = -(A φ) := rfl
  rw [e]
  filter_upwards [hA φ, Lp.coeFn_neg (A φ)] with z h1 h2
  rw [h2, Pi.neg_apply, h1, ← integral_neg]
  congr 1
  funext z'
  ring

/-- Differences of represented operators, with continuous bounded kernels. -/
theorem bi_rep_sub {P Q : Phase → Phase → ℝ} {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hP : Continuous fun p : Phase × Phase => P p.1 p.2) {CP : ℝ}
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQ : Continuous fun p : Phase × Phase => Q p.1 p.2) {CQ : ℝ}
    (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hA : RepresentsIntegralOperator P A) (hB : RepresentsIntegralOperator Q B) :
    RepresentsIntegralOperator (fun z z' => P z z' - Q z z') (A - B) := by
  intro φ
  filter_upwards [hA φ, hB φ, Lp.coeFn_sub (A φ) (B φ)] with z h1 h2 h3
  rw [show (A - B) φ = A φ - B φ from rfl, h3, Pi.sub_apply, h1, h2,
    ← integral_sub (bq_integrable_row hP hPb φ z) (bq_integrable_row hQ hQb φ z)]
  congr 1
  funext z'
  ring

/-- Continuity in the parameter and the two phase variables of the kernel composition
`∫ G y z w * H y w z' dμ(w)`, for jointly continuous bounded families. -/
theorem bi_comp_cont {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] {G H : Y → Phase → Phase → ℝ}
    (hG : Continuous fun p : Y × (Phase × Phase) => G p.1 p.2.1 p.2.2) {CG : ℝ}
    (hGb : ∀ y z w, |G y z w| ≤ CG)
    (hH : Continuous fun p : Y × (Phase × Phase) => H p.1 p.2.1 p.2.2) {CH : ℝ}
    (hHb : ∀ y z w, |H y z w| ≤ CH) :
    Continuous fun p : Y × (Phase × Phase) => ∫ w, G p.1 p.2.1 w * H p.1 w p.2.2 ∂μ := by
  have hF : ∀ w : Phase,
      Continuous fun q : Y × (Phase × Phase) => G q.1 q.2.1 w * H q.1 w q.2.2 := by
    intro w
    have h1 : Continuous fun q : Y × (Phase × Phase) => G q.1 q.2.1 w :=
      hG.comp (by fun_prop : Continuous fun q : Y × (Phase × Phase) => (q.1, q.2.1, w))
    have h2 : Continuous fun q : Y × (Phase × Phase) => H q.1 w q.2.2 :=
      hH.comp (by fun_prop : Continuous fun q : Y × (Phase × Phase) => (q.1, w, q.2.2))
    exact h1.mul h2
  refine continuous_of_dominated (bound := fun _ => CG * CH) (fun p => ?_)
    (fun p => ae_of_all _ fun w => ?_) (integrable_const _) (ae_of_all _ fun w => ?_)
  · have h1 : Continuous fun w : Phase => G p.1 p.2.1 w :=
      hG.comp (by fun_prop : Continuous fun w : Phase => (p.1, p.2.1, w))
    have h2 : Continuous fun w : Phase => H p.1 w p.2.2 :=
      hH.comp (by fun_prop : Continuous fun w : Phase => (p.1, w, p.2.2))
    exact (h1.mul h2).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hg := hGb p.1 p.2.1 w
    have hh := hHb p.1 w p.2.2
    have hG0 : 0 ≤ CG := (abs_nonneg _).trans hg
    exact mul_le_mul hg hh (abs_nonneg _) hG0
  · exact hF w

end Rep

end RieszChaos.Proofs
