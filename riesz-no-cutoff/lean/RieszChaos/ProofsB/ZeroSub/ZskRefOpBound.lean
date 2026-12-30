module

public import RieszChaos.ProofsB.ZeroSub.ZskRefSchur
public import RieszChaos.ProofsB.ZeroSub.ZsbFrame

/-! # Uniform reference generator bounds in the initial frame -/

@[expose] public section

open MeasureTheory Filter RieszChaos.Proofs RieszChaos.FlatM4
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The limiting generator has an operator norm bound uniform in the
positive cutoff radius. -/
theorem zsk_ref_op_bound (hα : IsRieszExponent α) (_ha : α < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (hχ : SmoothCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ profileTimeInterval T,
      ∀ G : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f D.Φ t) G → ‖G‖ ≤ M := by
  obtain ⟨Cr, Cc, hbound⟩ := zsk_ref_physical_schur hα hf hχ
  refine ⟨Real.sqrt ((Cr : ℝ) * Cc), Real.sqrt_nonneg _, fun R hR t ht G hG => ?_⟩
  let S := D.Φ t 0
  let K := regularisedLinearisedKernel α χ R f t
  let w := flatWeight f t
  let w₀ := flatWeight f 0
  have h0 := pr_zero_mem_interval hf
  have hw₀ : Measurable w₀ := flatWeight_measurable 0 (hf.schwartz.contDiff 0 h0).continuous
  have hw : Measurable w := flatWeight_measurable t (hf.schwartz.contDiff t ht).continuous
  have hw₀p (z : Phase) : 0 < w₀ z := flatWeight_pos f 0 z (hf.nonnegative 0 h0 z)
  have hwS (z : Phase) : w (S z) = w₀ z := by
    dsimp only [w, w₀, S, flatWeight]
    rw [zsb_density_eq hα hf D.frame.characteristics ht]
  have hΦ := D.frame.pushes_measure t ht
  have hmeas : Measurable (Function.uncurry K) :=
    zsb_reg_measurable (Φ := fun _ _ x => x) hχ hR
      (hf.schwartz.contDiff t ht).continuous (m2_flat_score_measurable hf ht) measurable_id
  have hpull : Measurable (Function.uncurry (regularisedPulledBackKernel α χ R f D.Φ t)) :=
    zsb_reg_measurable hχ hR (hf.schwartz.contDiff t ht).continuous
      (m2_flat_score_measurable hf ht) hΦ.measurable
  obtain ⟨hrow, hcol⟩ := hbound R hR t ht
  apply ws_norm_of_rep hG hpull hw₀p hw₀ (Cr := Cr) (Cc := Cc)
  · filter_upwards with x
    have hrowm : Measurable (fun z : Phase => ‖K (S x) z‖ₑ * ENNReal.ofReal (w z)) :=
      ((hmeas.comp (measurable_const.prodMk measurable_id)).eNorm).mul hw.ennreal_ofReal
    change (∫⁻ y : Phase, ‖K (S x) (S y)‖ₑ * ENNReal.ofReal (w₀ y)
      ∂vlasovMeasure f 0) ≤ (Cr : ℝ≥0∞) * ENNReal.ofReal (w₀ x)
    simp_rw [← hwS]
    exact (hΦ.lintegral_comp hrowm).le.trans (hrow (S x))
  · filter_upwards with y
    have hcolm : Measurable (fun z : Phase => ‖K z (S y)‖ₑ * ENNReal.ofReal (w z)) :=
      ((hmeas.comp (measurable_id.prodMk measurable_const)).eNorm).mul hw.ennreal_ofReal
    change (∫⁻ x : Phase, ‖K (S x) (S y)‖ₑ * ENNReal.ofReal (w₀ x)
      ∂vlasovMeasure f 0) ≤ (Cc : ℝ≥0∞) * ENNReal.ofReal (w₀ y)
    simp_rw [← hwS]
    exact (hΦ.lintegral_comp hcolm).le.trans (hcol (S y))

#print axioms zsk_ref_op_bound

end RieszChaos.ProofsB
