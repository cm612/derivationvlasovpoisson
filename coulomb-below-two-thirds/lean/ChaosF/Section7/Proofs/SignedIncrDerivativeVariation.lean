module

public import ChaosF.Section6.Proofs.RestoreReferenceFine
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Filter S6
open scoped ENNReal Topology

set_option maxHeartbeats 850000 in
/-- A uniform translation-majorant bound controls the L¹ derivative
without any uniform pointwise bound on derivatives of the cutoff. -/
theorem signed_incr_directional_variation (D : Pos → Pos) (hD : Measurable D)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ d > 0, ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ x y, ‖x-y‖ ≤ d → ‖D x-D y‖ ≤ G x+G y) ∧
      (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (M*d))
    (v : Pos) (hv : ‖v‖≤1) :
    (∫⁻ x : Pos, ENNReal.ofReal ‖fderiv ℝ D x v‖) ≤ ENNReal.ofReal (2*M) := by
  let F (d : ℝ) (x : Pos) := ENNReal.ofReal ‖d⁻¹ • (D (x+d • v)-D x)‖
  have hFm (d : ℝ) : Measurable (F d) := by
    unfold F
    have hh : Measurable (fun x : Pos => x+d • v) := measurable_id.add measurable_const
    exact ENNReal.measurable_ofReal.comp (((hD.comp hh).sub hD).const_smul d⁻¹).norm
  have hfb (d : ℝ) (hd₀ : 0 < d) : (∫⁻ x,F d x) ≤ ENNReal.ofReal (2*M) := by
    obtain ⟨G,hG,hG₀,hGdiff,hGint⟩ := hT d hd₀
    let H := fun x => ENNReal.ofReal (G x)
    have hHm : Measurable H := ENNReal.measurable_ofReal.comp hG
    have hadd : Measurable (fun x : Pos => x+d • v) := measurable_id.add measurable_const
    have hp (x : Pos) : F d x ≤ ENNReal.ofReal d⁻¹*(H (x+d • v)+H x) := by
      have ht : ‖(x+d • v)-x‖ ≤ d := by
        rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd₀.le]
        exact mul_le_of_le_one_right hd₀.le hv
      unfold F H
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le),ENNReal.ofReal_mul (inv_nonneg.mpr hd₀.le),
        ←ENNReal.ofReal_add (hG₀ _) (hG₀ _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hGdiff _ _ ht))
    have hshift := (measurePreserving_add_right (volume : Measure Pos) (d • v)).lintegral_comp hHm
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal d⁻¹*(H (x+d • v)+H x) := lintegral_mono hp
      _ = ENNReal.ofReal d⁻¹*(∫⁻ x, H (x+d • v)+H x) :=
        lintegral_const_mul _ (show Measurable (fun x : Pos => H (x+d • v)+H x) from (hHm.comp hadd).add hHm)
      _ = ENNReal.ofReal d⁻¹*((∫⁻ x,H x)+(∫⁻ x,H x)) := by
        have hh : (∫⁻ x : Pos,H (x+d • v)+H x) =
            (∫⁻ x,H (x+d • v))+(∫⁻ x,H x) :=
          lintegral_add_left (hHm.comp hadd) H
        rw [hh]
        change ENNReal.ofReal d⁻¹*((∫⁻ x, (H ∘ fun y : Pos => y+d • v) x)+(∫⁻ x,H x)) = _
        exact congrArg (fun z => ENNReal.ofReal d⁻¹*(z+(∫⁻ x,H x))) hshift
      _ ≤ ENNReal.ofReal d⁻¹*(ENNReal.ofReal (M*d)+ENNReal.ofReal (M*d)) :=
        mul_le_mul' le_rfl (add_le_add hGint hGint)
      _ = _ := by
        rw [←ENNReal.ofReal_add (by positivity) (by positivity),
          ←ENNReal.ofReal_mul (inv_nonneg.mpr hd₀.le)]
        congr 1
        field_simp [hd₀.ne']
        <;> ring
  have hlim (x : Pos) (hx : x≠0) :
      Tendsto (fun d => F d x) (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal ‖fderiv ℝ D x v‖)) := by
    have hline : HasDerivAt (fun d : ℝ => x+d • v) v 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have hA : HasFDerivAt D (fderiv ℝ D x) (x+(0:ℝ) • v) := by
      simpa only [zero_smul,add_zero] using (hd x hx).hasFDerivAt
    have hder : HasDerivAt (fun d : ℝ => D (x+d • v)) (fderiv ℝ D x v) 0 :=
      hA.comp_hasDerivAt 0 hline
    have h := ENNReal.tendsto_ofReal hder.tendsto_slope_zero_right.norm
    simpa only [F,zero_add,zero_smul,add_zero] using h
  have hAE : ∀ᵐ x ∂(volume : Measure Pos), x ≠ (0:Pos) := by
    have hh : ∀ᵐ x ∂(volume : Measure Pos), x∉({0}:Set Pos) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton _)
    simpa using hh
  calc
    _ = ∫⁻ x, liminf (fun d => F d x) (𝓝[>] (0:ℝ)) := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with x hx
      exact (hlim x hx).liminf_eq.symm
    _ ≤ liminf (fun d => ∫⁻ x,F d x) (𝓝[>] (0:ℝ)) := lintegral_liminf_le hFm
    _ ≤ _ := by
      have hne : ∀ᶠ d in 𝓝[>] (0:ℝ), 0<d := self_mem_nhdsWithin
      exact liminf_le_of_frequently_le' (hne.mono (fun d hd₀ => hfb d hd₀)).frequently

end ChaosF.S7
