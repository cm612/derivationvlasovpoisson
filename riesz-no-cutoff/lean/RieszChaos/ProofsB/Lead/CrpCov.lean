module

public import RieszChaos.ProofsB.Lead.CrsDefs
public import RieszChaos.ProofsB.SoftCrossBound

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The change of variables `x' = x - h y`: `((x,v),(w,y)) ↦ ((x,v),(x - h y, w))`. -/
noncomputable def crp_T (h : ℝ) (p : CrsVar) : Phase × Phase :=
  (p.1, (p.1.1 - h • p.2.2, p.2.1))

lemma crp_T_measurable (h : ℝ) : Measurable (crp_T h) := by
  unfold crp_T
  fun_prop

lemma crp_finrank_pos : Module.finrank ℝ Pos = 3 := by
  simp [Pos]

/-- Fibre change of variables in the 3-dimensional position space. -/
lemma crp_fiber {h : ℝ} (hh : 0 < h) (c : Pos) (G : Pos → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y, G (c - h • y) = ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ u, G u := by
  have hA : Measure.map (fun y : Pos => h • y) (volume : Measure Pos) =
      ENNReal.ofReal (h ^ 3)⁻¹ • (volume : Measure Pos) := by
    rw [Measure.map_addHaar_smul _ hh.ne', crp_finrank_pos, abs_of_pos (by positivity)]
  have hg : Measurable (fun u : Pos => c - u) := by fun_prop
  have hf : Measurable (fun y : Pos => h • y) := by fun_prop
  have hφ : Measurable (fun y : Pos => c - h • y) := by fun_prop
  have hmap : Measure.map (fun y : Pos => c - h • y) (volume : Measure Pos) =
      ENNReal.ofReal (h ^ 3)⁻¹ • (volume : Measure Pos) := by
    rw [show (fun y : Pos => c - h • y) = (fun u : Pos => c - u) ∘ (fun y : Pos => h • y) from rfl,
      ← Measure.map_map hg hf, hA, Measure.map_smul, Measure.map_sub_left_eq_self]
    exact hg.aemeasurable
  rw [← lintegral_map hG hφ, hmap, lintegral_smul_measure, smul_eq_mul]

/-- The pushforward of the crs volume under the change of variables. -/
lemma crp_map {h : ℝ} (hh : 0 < h) :
    Measure.map (crp_T h) (volume : Measure CrsVar) =
      ENNReal.ofReal (h ^ 3)⁻¹ • (volume : Measure (Phase × Phase)) := by
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_map hG (crp_T_measurable h), lintegral_smul_measure, smul_eq_mul]
  have hGT : Measurable (fun p : CrsVar => G (crp_T h p)) := hG.comp (crp_T_measurable h)
  have hV : (volume : Measure (Phase × Phase)) =
      (volume : Measure Phase).prod (volume : Measure Phase) := Measure.volume_eq_prod _ _
  have hV1 : (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) :=
    Measure.volume_eq_prod _ _
  have hLHS : ∫⁻ p : CrsVar, G (crp_T h p) =
      ∫⁻ a : Phase, ∫⁻ w : Pos, ∫⁻ y : Pos, G (a, (a.1 - h • y, w)) := by
    rw [show (volume : Measure CrsVar) = (volume : Measure Phase).prod (volume : Measure Phase) from hV,
      lintegral_prod _ hGT.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hV1, lintegral_prod]
    · rfl
    · exact (hG.comp (by fun_prop : Measurable fun b : Pos × Pos =>
        (a, (a.1 - h • b.2, b.1)))).aemeasurable
  have hFib : ∀ a : Phase, ∫⁻ w : Pos, ∫⁻ y : Pos, G (a, (a.1 - h • y, w)) =
      ENNReal.ofReal (h ^ 3)⁻¹ * ∫⁻ w : Pos, ∫⁻ u : Pos, G (a, (u, w)) := by
    intro a
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    exact crp_fiber hh a.1 (fun u => G (a, (u, w))) (hG.comp (by fun_prop))
  have hSwap : ∀ a : Phase, ∫⁻ w : Pos, ∫⁻ u : Pos, G (a, (u, w)) =
      ∫⁻ u : Pos, ∫⁻ w : Pos, G (a, (u, w)) := fun a =>
    lintegral_lintegral_swap (hG.comp (by fun_prop : Measurable fun p : Pos × Pos =>
      (a, (p.2, p.1)))).aemeasurable
  have hRHS : ∫⁻ z : Phase × Phase, G z =
      ∫⁻ a : Phase, ∫⁻ u : Pos, ∫⁻ w : Pos, G (a, (u, w)) := by
    rw [hV, lintegral_prod _ hG.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hV1, lintegral_prod]
    exact (hG.comp (by fun_prop : Measurable fun q : Phase => (a, q))).aemeasurable
  rw [hLHS, hRHS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a => ?_
  rw [hFib a, hSwap a]

/-- Bochner form of the change of variables (no integrability assumed). -/
lemma crp_integral {h : ℝ} (hh : 0 < h) (F : Phase × Phase → ℝ) (hF : Measurable F) :
    ∫ p : CrsVar, F (crp_T h p) = (h ^ 3)⁻¹ * ∫ z : Phase × Phase, F z := by
  have key := integral_map (crp_T_measurable h).aemeasurable hF.aestronglyMeasurable
    (μ := (volume : Measure CrsVar))
  rw [crp_map hh, integral_smul_measure] at key
  rw [← key, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Integrability is transported by the change of variables. -/
lemma crp_integrable_iff {h : ℝ} (hh : 0 < h) (F : Phase × Phase → ℝ) (hF : Measurable F) :
    Integrable (fun p : CrsVar => F (crp_T h p)) volume ↔ Integrable F volume := by
  have key := integrable_map_measure (μ := (volume : Measure CrsVar)) hF.aestronglyMeasurable
    (crp_T_measurable h).aemeasurable
  rw [crp_map hh, integrable_smul_measure (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top] at key
  exact key.symm

end RieszChaos.ProofsB
