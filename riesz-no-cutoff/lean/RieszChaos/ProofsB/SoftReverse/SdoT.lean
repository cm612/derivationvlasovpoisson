module

public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.KernelP2

/-! # The generator family `Tt` of the kernel `W` (prefix `sdo_`, step S1)

The Schur operator of each slice `W (kpProj 0 T r)` is taken, and the family is clamped
(`Tt r := Tx (kpProj 0 T r)`), so that the clamped propagator `kpExt Tt 0 T = Tt`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

/-- Enorm integral bound from a real `L¹` bound of a bounded measurable function. -/
lemma sdo_enorm_le {μ : Measure Phase} [IsProbabilityMeasure μ] {K : Phase → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hK : Measurable K) (hb : ∃ B : ℝ, ∀ y, |K y| ≤ B)
    (hint : ∫ y, |K y| ∂μ ≤ C) :
    ∫⁻ y, ‖K y‖ₑ ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB⟩ := hb
  have hi : Integrable (fun y => |K y|) μ :=
    (integrable_const B).mono' (continuous_abs.measurable.comp hK).aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_abs]; exact hB y)
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hint

/-- Schur operator of a continuous bounded kernel with row and column bounds `C`. -/
lemma sdo_schur_exists {μ : Measure Phase} [IsProbabilityMeasure μ] {K : Phase → Phase → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hKc : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hb : ∃ B : ℝ, ∀ z z', |K z z'| ≤ B)
    (hrow : ∀ z, ∫ z', |K z z'| ∂μ ≤ C) (hcol : ∀ z', ∫ z, |K z z'| ∂μ ≤ C) :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, RepresentsIntegralOperator K A ∧ ‖A‖ ≤ C := by
  have hm : Measurable (Function.uncurry K) := hKc.measurable
  have hrow' : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ (C.toNNReal : ℝ≥0∞) := by
    refine ae_of_all _ fun x => ?_
    obtain ⟨B, hB⟩ := hb
    exact sdo_enorm_le hC (K := fun y => K x y)
      (hKc.comp (continuous_const.prodMk continuous_id)).measurable ⟨B, fun y => hB x y⟩ (hrow x)
  have hcol' : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ (C.toNNReal : ℝ≥0∞) := by
    refine ae_of_all _ fun y => ?_
    obtain ⟨B, hB⟩ := hb
    exact sdo_enorm_le hC (K := fun x => K x y)
      (hKc.comp (continuous_id.prodMk continuous_const)).measurable ⟨B, fun x => hB x y⟩ (hcol y)
  refine ⟨pr_schurOp hm hrow' hcol', ecm1_pr_schurOp_represents hm hrow' hcol', ?_⟩
  refine (ecm1_pr_schurOp_norm_le hm hrow' hcol').trans (le_of_eq ?_)
  rw [Real.coe_toNNReal _ hC, Real.sqrt_mul_self hC]

/-- The clamped Schur family of the kernel `W`: continuous, bounded by `C'`, and representing
the slices `W (kpProj 0 T r)` for every `r`. -/
theorem sdo_Tt_exists {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : ℝ → Phase → Phase → ℝ} (h : SdoKer C' d T μ W) :
    ∃ Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      Continuous Tt ∧ (∀ r, ‖Tt r‖ ≤ C') ∧
      (∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r)) ∧
      (∀ r, Tt (kpProj 0 T r) = Tt r) := by
  have hC0 : 0 ≤ C' := by linarith [h.C'_one]
  have hT0 : 0 ≤ T := h.T_pos.le
  have hK : ∀ r : ℝ, Continuous (fun p : Phase × Phase => W (kpProj 0 T r) p.1 p.2) :=
    fun r => h.wk.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨B, hB0, hB⟩ := h.wk.bd
  have hsl : ∀ r : ℝ, ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') A ∧ ‖A‖ ≤ C' := fun r =>
    sdo_schur_exists hC0 (hK r) ⟨B, fun z z' => hB r z z'⟩
      (fun z => h.row _ (kpProj_mem hT0 r) z) (fun z' => h.col _ (kpProj_mem hT0 r) z')
  choose Tx hrepx hnormx using hsl
  set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r => Tx (kpProj 0 T r) with hTt
  have hfix : ∀ r, Tt (kpProj 0 T r) = Tt r := fun r => by
    simp only [hTt, kpProj_of_mem (kpProj_mem hT0 r)]
  have hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r) := by
    intro r
    have h1 := hrepx (kpProj 0 T r)
    have h2 : kpProj 0 T (kpProj 0 T r) = kpProj 0 T r := kpProj_of_mem (kpProj_mem hT0 r)
    simp only [h2] at h1
    exact h1
  have hnorm : ∀ r, ‖Tt r‖ ≤ C' := fun r => hnormx _
  have hcont : Continuous Tt := by
    have hc : ContinuousOn Tt univ := by
      refine rb_norm_continuousOn_of_kernel (μ := μ) (S := univ)
        (K := fun r z z' => W (kpProj 0 T r) z z') (T := Tt) (M := B) hB0
        (fun t _ => hrep t) (fun t _ => (hK t).measurable) (fun t _ x y => hB t x y)
        (fun x y => ?_)
      exact (h.wk.cont.comp (f := fun t : ℝ => (t, (x, y))) (continuous_id.prodMk continuous_const)).continuousOn
    exact continuousOn_univ.mp hc
  exact ⟨Tt, hcont, hnorm, hrep, hfix⟩

end RieszChaos.ProofsB
