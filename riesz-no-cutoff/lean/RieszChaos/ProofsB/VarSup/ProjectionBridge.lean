module

public import RieszChaos.ProofsB.VarSup.ProjectionRatio

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped ENNReal

/-- Express the likelihood ratio of two positive density measures and
rewrite its overlap integral against their common reference measure. -/
theorem varSup_projection_bridge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L R : Ω → ℝ) (hL : AEMeasurable L μ) (hR : AEMeasurable R μ)
    (hl : ∀ z, 0 < L z) (hr : ∀ z, 0 < R z) :
    let F := μ.withDensity (fun z => ENNReal.ofReal (L z))
    let G := μ.withDensity (fun z => ENNReal.ofReal (R z))
    AEMeasurable (fun z => R z / L z) F ∧
      G = F.withDensity (fun z => ENNReal.ofReal (R z / L z)) ∧
      ∀ H : Ω → ℝ, (∫ z, min 1 (R z / L z * H z) ∂F) =
        ∫ z, min (L z) (R z * H z) ∂μ := by
  intro F G
  let l (z : Ω) := ENNReal.ofReal (L z)
  let q (z : Ω) := R z / L z
  have hlmeas : AEMeasurable l μ := hL.ennreal_ofReal
  have hqmeas : AEMeasurable q μ := hR.div hL
  have hqF : AEMeasurable q F := hqmeas.mono_ac (withDensity_absolutelyContinuous μ l)
  refine ⟨hqF, ?_, ?_⟩
  · change G = (μ.withDensity l).withDensity (fun z => ENNReal.ofReal (q z))
    rw [← withDensity_mul₀ hlmeas hqmeas.ennreal_ofReal]
    apply congrArg (Measure.withDensity μ)
    funext z
    change ENNReal.ofReal (R z) = ENNReal.ofReal (L z) * ENNReal.ofReal (R z / L z)
    rw [← ENNReal.ofReal_mul' (div_nonneg (hr z).le (hl z).le), mul_div_cancel₀ _ (hl z).ne']
  · intro H
    change (∫ z, min 1 (q z * H z) ∂μ.withDensity l) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hlmeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [l, q, ENNReal.toReal_ofReal (hl z).le, smul_eq_mul]
      rw [mul_min_of_nonneg _ _ (hl z).le, mul_one, ← mul_assoc,
        mul_div_cancel₀ _ (hl z).ne']

end RieszChaos.ProofsB
