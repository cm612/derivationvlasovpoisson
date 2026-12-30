module

public import RieszChaos.ProofsB.VarSup.LossEncounter
public import RieszChaos.ProofsB.VarSup.LossTest
public import RieszChaos.ProofsB.VarSup.LossRows
public import RieszChaos.ProofsB.VarSup.LossDyson
public import RieszChaos.ProofsB.VarSup.LossExpansion

/-! # Strict loss of independence from a transverse encounter

The square moments of the time-integrated sections bound every nonlinear
term uniformly. The symmetrised first term takes arbitrarily
negative values on open products of positive initial mass. Testing the
covariance difference against an indicator detects this discrepancy.
-/

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal InnerProduct

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Representation of the covariance difference, retaining the sign of
the symmetrised generator and bounding the nonlinear error uniformly. -/
theorem varSup_loss_covariance (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    {C : ℝ≥0∞} (hC : C < ⊤) (hbound : ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc 0 T, varSupFrameKernel α T D.Φ s y x)^2 ∂vlasovMeasure f 0) ≤ C) :
    let K := varSupGenerator α T f D.Φ
    ∃ (F : Phase → Phase → ℝ) (Q : ℝ≥0∞) (M : ℝ),
      VarSupUniform (vlasovMeasure f 0) F Q ∧
      RepresentsIntegralOperator F (Sigma_t D.Ufam t - 1) ∧
      ∀ x z, F x z ≤ (∫ s in Icc 0 t, K s x z) + (∫ s in Icc 0 t, K s z x) + M := by
  intro K
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨E,hE,hr,hc⟩ := varSup_loss_rows hf hC hbound
  obtain ⟨R,hR,hu⟩ := varSup_loss_uniform hf ha D
  obtain ⟨A,hA,hU,hrep⟩ := varSup_loss_expansion hf ha D ht
  have hsub : Icc 0 T ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have hu' (s : ℝ) (hs : s ∈ Icc 0 T) : VarSupUniform (vlasovMeasure f 0) (K s) R :=
    (hu s (hsub hs)).2.1
  unfold Sigma_t U_t
  rw [hU]
  exact varSup_loss_dyson ht K (varSupGenerator_meas hf D.frame ha)
    hE hR hu' hr hc A hA hrep

/-- The identity covariance would force a kernel representing zero to be
uniformly negative on some rectangle of positive measure. -/
theorem varSup_loss_of_rows (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {C : ℝ≥0∞} (hC : C < ⊤) (hbound : ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc 0 T, varSupFrameKernel α T D.Φ s y x)^2 ∂vlasovMeasure f 0) ≤ C) :
    Sigma_t D.Ufam t ≠ 1 := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨F,Q,M,hF,hrep,herr⟩ :=
    varSup_loss_covariance hf ha D (t := t) ⟨ht.1.le,ht.2⟩ hC hbound
  obtain ⟨U,V,ho,hv,hU,hV,hneg⟩ := varSup_loss_encounter hf ha D.frame ht (-1-M)
  intro h
  rw [h,sub_self] at hrep
  apply varSup_loss_test hF hrep ho.measurableSet hv.measurableSet
    (varSup_loss_open_pos hf ho hU) (varSup_loss_open_pos hf hv hV)
  intro x hx z hz
  exact (herr x z).trans (le_sub_iff_add_le.mp (hneg x hx z hz).le)

end RieszChaos.ProofsB
