module

public import RieszChaos.ProofsB.EcSKp10Deriv
public import RieszChaos.ProofsB.ECPkernelDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Joint continuity of the phase gradient of the weak-chain kernel `kp10P`
in `((s,t), x)`, for a weak kernel. -/
theorem ecs_kp10_fderiv_joint (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kp10P hK Tx q.1.1 q.1.2 y.1 y.2) q.2) := by
  have hA : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) q.2) :=
    (ecs_kpC_fderiv_joint hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ((q.1.2, q.1.1), q.2)) (by fun_prop)
  have hB : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      (fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (q.2.2, q.2.1)).comp
        kp11Sw) :=
    ((ecs_kpC_fderiv_joint hK hTc hM).comp (f := fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ((q.1.2, q.1.1), (q.2.2, q.2.1))) (by fun_prop)).clm_comp continuous_const
  have hJ := ecs_kp10_J_cont hK hTc hM
  have he : ∀ q : (ℝ × ℝ) × (Phase × Phase),
      fderiv ℝ (fun y : Phase × Phase => kp10P hK Tx q.1.1 q.1.2 y.1 y.2) q.2 =
        -(fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) q.2
          + (fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2)
              (q.2.2, q.2.1)).comp kp11Sw
          + ∫ w, kp11D (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) w q.2 ∂μ) := by
    intro q
    obtain ⟨R, hR⟩ : ∃ R : ℝ, |q.1.2| ≤ R ∧ |q.1.1| ≤ R ∧ 0 ≤ R :=
      ⟨|q.1.2| + |q.1.1|, by linarith [abs_nonneg q.1.1, abs_nonneg q.1.2],
        by linarith [abs_nonneg q.1.1, abs_nonneg q.1.2], by positivity⟩
    obtain ⟨B, hB0, hBb⟩ := kp10_kpC_bdd_R hK hTc hM hR.2.2
    obtain ⟨C, hC0, hCb⟩ := kpC_fderiv_bound hK hTc hM hR.2.2
    have hh : ContDiff ℝ 1 (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) :=
      kpC_contDiff hK hTc hM q.1.2 q.1.1
    have hBq : ∀ y : Phase × Phase, |kpC hK Tx q.1.2 q.1.1 y.1 y.2| ≤ B :=
      fun y => hBb _ (abs_le.1 hR.1) _ (abs_le.1 hR.2.1) y.1 y.2
    have hCq : ∀ y : Phase × Phase,
        ‖fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) y‖ ≤ C :=
      fun y => hCb _ (abs_le.1 hR.1) _ (abs_le.1 hR.2.1) y
    have hfun : (fun y : Phase × Phase => kp10P hK Tx q.1.1 q.1.2 y.1 y.2) =
        fun p : Phase × Phase => -((fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) p
          + (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (p.2, p.1)
          + ∫ w, (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (w, p.1) *
              (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) (w, p.2) ∂μ) := by
      funext p
      rfl
    rw [hfun]
    exact (ecs_kp10_hasFDerivAt hh hB0 hC0 hBq hCq q.2).fderiv
  have hG : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      -(fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) q.2
          + (fderiv ℝ (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2)
              (q.2.2, q.2.1)).comp kp11Sw
          + ∫ w, kp11D (fun y : Phase × Phase => kpC hK Tx q.1.2 q.1.1 y.1 y.2) w q.2 ∂μ)) :=
    ((hA.add hB).add hJ).neg
  exact hG.congr (fun q => (he q).symm)

end RieszChaos.ProofsB.EcS
