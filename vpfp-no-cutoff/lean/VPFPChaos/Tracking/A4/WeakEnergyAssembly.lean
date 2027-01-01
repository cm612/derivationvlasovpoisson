module

public import VPFPChaos.Tracking.A4.WeakEnergyInequality
public import VPFPChaos.Tracking.A4.A4EnergyReduction
public import VPFPChaos.Tracking.A4.FinalAssembly

/-!
# A4 support: conditional assembly of the weak backward energy inequality

The analytic obstruction isolated by the weak-backward energy route is the backward
PDE regularity of the actual backward function `u(s,z) = ∫_W J_a(y, X_t(s,z,w)) dW`.
This file records that regularity as the exact predicate
`trkA4_BackwardSmoothRegularity` and proves that it implies the frozen predicate
`trkA4_WeakBackwardEnergyInequality` and hence the exact scalar bound
`trkA4_EnergyL2Bound` (and, via the production reductions, the frozen `trkA4All`
once the remaining `U₂` input is supplied).
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The analytic core of the backward-PDE regularity input: joint `C²` regularity,
the backward Kolmogorov equation, weighted integration-by-parts integrability at every
time slice, and an integrable domination of the time derivative of the energy density. -/
structure trkA4_BackwardSmoothCore (ν C₀ m lam t : ℝ) (E : ℝ → Pos → Pos)
    (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C²` regularity in time and phase. -/
  contDiff : ContDiff ℝ 2 (fun p : ℝ × Phase => f p.1 p.2)
  /-- Joint measurability of the field. -/
  field_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2)
  /-- Uniform field bound on `[0,t]`. -/
  field_bounded : ∀ s ∈ Icc (0 : ℝ) t, ∀ x : Pos, ‖E s x‖ ≤ C₀
  /-- The backward Kolmogorov equation on `[0,t]`. -/
  pde : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
    fderiv ℝ (fun r : ℝ => f r z) s 1 + trkA4_backwardGen ν (E s) (f s) z = 0
  /-- Weighted integration-by-parts integrability at every time slice. -/
  ibp : ∀ s ∈ Icc (0 : ℝ) t, trkA4_WeightedIBPIntegrable m lam (f s)
  /-- Integrable domination of the time derivative of the weighted energy density. -/
  time_dominated : ∃ b : Phase → ℝ, Integrable b volume ∧
    ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase,
      ‖2 * f s z * fderiv ℝ (fun r : ℝ => f r z) s 1 * trkA4_w m lam z‖ ≤ b z

/-- Filling the uniform `f` and gradient bounds of `trkA4_SmoothBackwardData` from
the already-proved A4 first-branch estimates. -/
lemma trkA4_smoothBackwardData_of_core {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ)
    {a ν C₀ m lam t T : ℝ} (ha : 0 < a) (hν0 : 0 ≤ ν)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E r x‖ ≤ C₀)
    (hE_lip : ∀ r ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E r x - E r y‖ ≤ C₀ * ‖x - y‖)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ) (hT : 0 ≤ T)
    (y : Pos) (k : Fin 3) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcore : trkA4_BackwardSmoothCore ν C₀ m lam t E
      (fun s z => trkA4_u φ a W Φ s t y k z)) :
    trkA4_SmoothBackwardData ν C₀ m lam t E
      (fun s z => trkA4_u φ a W Φ s t y k z) := by
  classical
  have hWprob : IsProbabilityMeasure W := hW.isProbabilityMeasure
  refine
    { contDiff := hcore.contDiff
      field_meas := hcore.field_meas
      field_bounded := hcore.field_bounded
      pde := hcore.pde
      ibp := hcore.ibp
      bounded := ?_
      gradient_bounded := ?_
      time_dominated := hcore.time_dominated }
  · obtain ⟨CJ, hCJ0, hJ⟩ := trkA4_Ja_bound hφ
    refine ⟨CJ * a ^ (-(2 : ℝ)), mul_nonneg hCJ0 (Real.rpow_nonneg ha.le _), ?_⟩
    intro s hs z
    let f : C(ℝ≥0, Pos) → ℝ := fun w =>
      trkA4_Ja φ a y ((trkA4_end Φ w s t z).1) k
    have hf_ae : AEStronglyMeasurable f W :=
      (trkA4_u_integrand_aemeasurable hφ ha hΦ hs.1 hs.2 htT y k z).aestronglyMeasurable
    have hf_int : Integrable f W :=
      Integrable.of_bound hf_ae (CJ * a ^ (-(2 : ℝ)))
        (Filter.Eventually.of_forall fun w =>
          hJ a ha y ((trkA4_end Φ w s t z).1) k)
    have hconst_int : Integrable (fun _ : C(ℝ≥0, Pos) => CJ * a ^ (-(2 : ℝ))) W :=
      integrable_const _
    have hbound : |trkA4_u φ a W Φ s t y k z| =
        ‖∫ w : C(ℝ≥0, Pos), f w ∂W‖ := by
      rw [trkA4_u_apply]
      exact (Real.norm_eq_abs _).symm
    rw [hbound]
    calc ‖∫ w : C(ℝ≥0, Pos), f w ∂W‖
        ≤ ∫ w : C(ℝ≥0, Pos), ‖f w‖ ∂W := norm_integral_le_integral_norm f
      _ ≤ ∫ _ : C(ℝ≥0, Pos), CJ * a ^ (-(2 : ℝ)) ∂W := by
          refine integral_mono hf_int.norm hconst_int fun w => ?_
          exact hJ a ha y ((trkA4_end Φ w s t z).1) k
      _ = CJ * a ^ (-(2 : ℝ)) * W.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ = CJ * a ^ (-(2 : ℝ)) := by
          rw [probReal_univ, mul_one]
  · obtain ⟨K, hK0, hK⟩ := trkA4_G_norm_le_h_uniform hφ T C₀ hT
    let CG : ℝ := K * a ^ (-(3 : ℝ)) * t
    have hCG_nn : 0 ≤ CG := by
      dsimp [CG]
      exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg ha.le _)) ht0
    refine ⟨CG, hCG_nn, ?_⟩
    intro s hs z
    have hG := hK ν hν0 E hE_meas hE_bdd hE_lip W hW Φ hΦ s t hs.1 hs.2 htT y k a ha z
    have hEq : ‖trkA4_velGrad (fun z' : Phase => trkA4_u φ a W Φ s t y k z') z‖ =
        ‖trkA4_G φ a W Φ s t y k z‖ := rfl
    rw [hEq]
    calc ‖trkA4_G φ a W Φ s t y k z‖
        ≤ K * a ^ (-(3 : ℝ)) * (t - s) := hG
      _ ≤ K * a ^ (-(3 : ℝ)) * t := by
          refine mul_le_mul_of_nonneg_left ?_ ?_
          · linarith [hs.1]
          · exact mul_nonneg hK0 (Real.rpow_nonneg ha.le _)
      _ = CG := by rfl

/-- The backward-PDE regularity input for the actual A4 backward function. -/
def trkA4_BackwardSmoothRegularity : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
  ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
  ∀ (E : ℝ → Pos → Pos),
    Measurable (fun p : ℝ × Pos => E p.1 p.2) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
  ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
  ∀ (N : ℕ), 2 ≤ N →
  ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
    trkA4_Flow ν T E W Φ →
    ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
      trkA4_BackwardSmoothCore ν C₀ m lam t E
        (fun s z => trkA4_u φ (trkA4_a N) W Φ s t y k z)

/-- **Conditional weak backward energy inequality.** The backward-PDE regularity of
the actual function `u` implies the frozen `trkA4_WeakBackwardEnergyInequality`. -/
theorem trkA4_weakBackwardEnergy_of_backwardSmooth
    (hreg : trkA4_BackwardSmoothRegularity) :
    trkA4_WeakBackwardEnergyInequality := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1 ν hν hν1 E hE_meas hE_bdd hE_lip
    W hW N hN Φ hΦ y k t ht0 htT
  have hC₀ : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hE_bdd 0 ⟨le_rfl, hT.le⟩ 0)
  have hcore := hreg T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1 ν hν hν1
    E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  have hsmooth := trkA4_smoothBackwardData_of_core hφ (trkA4_a_pos hN) hν.le
    hE_meas hE_bdd hE_lip hW hΦ hT.le y k ht0 htT hcore
  have hweak := trkA4_weighted_energy_weakInequality_of_smooth
    (ν := ν) (C₀ := C₀) (m := m) (lam := lam) (t := t) (E := E)
    (f := fun s z => trkA4_u φ (trkA4_a N) W Φ s t y k z)
    hsmooth hm hlam hC₀ hν hν1 ht0
  simpa [trkA4_velGrad, trkA4_G] using hweak

/-- The scalar bound `trkA4_EnergyL2Bound` of block A4 from backward regularity. -/
theorem trkA4_energyL2Bound_of_backwardSmooth
    (hreg : trkA4_BackwardSmoothRegularity) : trkA4_EnergyL2Bound :=
  trkA4_energyL2Bound_of_weakBackwardEnergy
    (trkA4_weakBackwardEnergy_of_backwardSmooth hreg)

/-- The full `trkA4All` from backward regularity, the unconditionally proved density
theorem, and the second `U₂` branch `trkA4_U2Branch`. -/
theorem trkA4_all_of_backwardSmooth
    (hreg : trkA4_BackwardSmoothRegularity) (hU2 : trkA4_U2Branch) : trkA4All :=
  trkA4_all_of_inputs trkA4_WeightDensityLipschitz_of_preimage_proved hU2
    (trkA4_energyL2Input_of_bound (trkA4_energyL2Bound_of_backwardSmooth hreg))

end VPFPChaos.Tracking.A4
