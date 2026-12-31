module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.BeKernel

/-! Version for two laws of
`RieszChaos.Proofs.BeKernel`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

theorem bk_weight_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPack α T f lawN lawD) :
    ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ g : Pos → ℝ≥0∞, Measurable g →
      ∀ x : Pos, ∫⁻ w, g (x - w.1) ∂(vlasovMeasure lawD s) ≤
        c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by
  obtain ⟨C, hC0, hC⟩ := pr_decay_value_law h
  have hpt : ∀ t ∈ profileTimeInterval T, ∀ w : Phase,
      lawD t w ≤ C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by
    intro t ht w
    calc lawD t w ≤ ‖lawD t w‖ := Real.le_norm_self _
      _ ≤ C * japaneseBracket w ^ (-(8 : ℝ)) := hC t ht w
      _ ≤ C * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) hC0
      _ = C * 2 ^ 8 * (bkA w.1 * bkA w.2) := by unfold bkA; ring
  have hcc : 0 ≤ C * 2 ^ 8 := mul_nonneg hC0 (by positivity)
  refine ⟨ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top bkA_integral_lt_top, ?_⟩
  intro s hs g hg x
  have hA : Measurable (fun y : Pos => ENNReal.ofReal (bkA y)) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hF : Measurable (fun y : Pos => g (x - y) * ENNReal.ofReal (bkA y)) :=
    (hg.comp (measurable_const.sub measurable_id)).mul hA
  have hG : Measurable (fun v : Pos => ENNReal.ofReal (bkA v)) := hA
  have hdens : ∫⁻ w, g (x - w.1) ∂(vlasovMeasure lawD s) =
      ∫⁻ w, ENNReal.ofReal (lawD s w) * g (x - w.1) ∂(volume : Measure Phase) :=
    lintegral_withDensity_eq_lintegral_mul _ (pr_density_measurable_law h hs)
      (hg.comp (measurable_const.sub measurable_fst))
  have hprod : ∫⁻ w : Phase, (g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2)
      ∂(volume : Measure Phase) =
      (∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) * (∫⁻ v, ENNReal.ofReal (bkA v)) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable
  rw [hdens]
  calc ∫⁻ w, ENNReal.ofReal (lawD s w) * g (x - w.1) ∂(volume : Measure Phase)
      ≤ ∫⁻ w, ENNReal.ofReal (C * 2 ^ 8) *
          ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) * ENNReal.ofReal (bkA w.2))
          ∂(volume : Measure Phase) := by
        refine lintegral_mono fun w => ?_
        have h1 : ENNReal.ofReal (lawD s w) ≤
            ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) * ENNReal.ofReal (bkA w.2)) := by
          rw [← ENNReal.ofReal_mul (bkA_nonneg w.1), ← ENNReal.ofReal_mul hcc]
          exact ENNReal.ofReal_le_ofReal (hpt s hs w)
        calc ENNReal.ofReal (lawD s w) * g (x - w.1)
            ≤ (ENNReal.ofReal (C * 2 ^ 8) * (ENNReal.ofReal (bkA w.1) *
                ENNReal.ofReal (bkA w.2))) * g (x - w.1) := by gcongr
          _ = ENNReal.ofReal (C * 2 ^ 8) * ((g (x - w.1) * ENNReal.ofReal (bkA w.1)) *
                ENNReal.ofReal (bkA w.2)) := by ring
    _ = ENNReal.ofReal (C * 2 ^ 8) * ((∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)) *
          (∫⁻ v, ENNReal.ofReal (bkA v))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
    _ = ENNReal.ofReal (C * 2 ^ 8) * (∫⁻ v, ENNReal.ofReal (bkA v)) *
          ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) := by ring

end RieszChaos.Proofs
