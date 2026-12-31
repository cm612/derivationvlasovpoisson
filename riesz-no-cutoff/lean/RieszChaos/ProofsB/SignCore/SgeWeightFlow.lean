module

public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase
public import RieszChaos.ProofsB.S5.S5PositionFactor

/-! # Scaled Lipschitz stability of the independent characteristics -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real

namespace RieszChaos.ProofsB

private theorem sge_scaledField_lip {α : ℝ} {f : ℝ → Phase → ℝ}
    {L b h t : ℝ} (hL : 0 ≤ L) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hfield : ∀ x y, ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x-y‖)
    (z w : Phase) :
    ‖scalePhase b h (vlasovField α f t z - vlasovField α f t w)‖ ≤
      (max 1 L / h) * ‖scalePhase b h (z-w)‖ := by
  rw [norm_scalePhase_eq hb hh, norm_scalePhase_eq hb hh]
  change max (‖z.2-w.2‖ / b) ((h / b) * ‖rieszField α f t z.1 - rieszField α f t w.1‖) ≤
    (max 1 L / h) * max (‖z.1-w.1‖ / b) ((h / b) * ‖z.2-w.2‖)
  apply max_le
  · calc
      _ = (1 / h) * ((h / b) * ‖z.2-w.2‖) := by field_simp [hb.ne', hh.ne']
      _ ≤ (max 1 L / h) * max (‖z.1-w.1‖ / b) ((h / b) * ‖z.2-w.2‖) :=
        mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hh.le) (le_max_right _ _)
          (by positivity) (by positivity)
  · calc
      _ ≤ (h / b) * (L * ‖z.1-w.1‖) :=
        mul_le_mul_of_nonneg_left (hfield z.1 w.1) (by positivity)
      _ = (h * L) * (‖z.1-w.1‖ / b) := by ring
      _ ≤ (max 1 L / h) * max (‖z.1-w.1‖ / b) ((h / b) * ‖z.2-w.2‖) := by
        refine mul_le_mul ?_ (le_max_left _ _) (by positivity) (by positivity)
        apply (le_div_iff₀ hh).2
        exact (mul_le_of_le_one_right (by positivity) hh1).trans
          ((mul_le_of_le_one_left hL hh1).trans (le_max_right _ _))

theorem sge_field_lip_pos {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖rieszField α f t x - rieszField α f t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL, hLip⟩ := hf.field_boundedLipschitz.lipschitz
  refine ⟨L, hL, fun t ht x y => ?_⟩
  have hd : phaseDist ((x, (0 : Pos)) : Phase) (y, (0 : Pos)) = ‖x-y‖ := by
    simp [phaseDist, phaseNorm, phaseNormSq]
  simpa only [position, hd] using hLip t ht (x, (0 : Pos)) (y, (0 : Pos))

/-- The scaled Lipschitz constant is independent of the two scales. -/
theorem sge_scaledFlow_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc 0 T, ∀ b h : ℝ, 0 < b → 0 < h → h ≤ 1 →
      ∀ q ∈ Icc 0 h, ∀ z w : Phase,
        ‖scalePhase b h (independentRel flow.Φ s q z w)‖ ≤
          C * ‖scalePhase b h (z - w)‖ := by
  obtain ⟨L, hL, hLip⟩ := sge_field_lip_pos hf
  let K := max (1 : ℝ) L
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨Real.exp K, Real.exp_pos _, fun s hs b h hb hh hh1 q hq z w => ?_⟩
  let S := scalePhaseCLM b h
  let d := fun r => S (independentPath flow.Φ s r z - independentPath flow.Φ s r w)
  let d' := fun r => S (vlasovField α f (s+r) (independentPath flow.Φ s r z) -
    vlasovField α f (s+r) (independentPath flow.Φ s r w))
  let a := ‖scalePhase b h (z-w)‖
  have hdcont : ContinuousOn d (Icc 0 h) :=
    S.continuous.comp_continuousOn
      ((continuousOn_independentPath flow.characteristic hs hf.hT.le hh1 z).sub
        (continuousOn_independentPath flow.characteristic hs hf.hT.le hh1 w))
  have hdder : ∀ r ∈ Ico 0 h, HasDerivWithinAt d (d' r) (Ici r) r := by
    intro r hr
    have h1 := hasDerivWithinAt_independentPath_right flow.characteristic hs hf.hT.le hh.le hh1 z r hr
    have h2 := hasDerivWithinAt_independentPath_right flow.characteristic hs hf.hT.le hh.le hh1 w r hr
    exact S.hasFDerivAt.comp_hasDerivWithinAt r (h1.sub h2)
  have hd0 : ‖d 0‖ ≤ a := by
    have hs' := mem_profileTimeInterval_of_mem_Icc hf.hT.le hs
    simp [d, a, S, scalePhaseCLM_apply, independentPath, flow.characteristic.identity s hs']
  have hdb : ∀ r ∈ Ico 0 h, ‖d' r‖ ≤ (K / h) * ‖d r‖ + 0 := by
    intro r hr
    have hsr : s + r ∈ profileTimeInterval T := by
      have hru := hr.2.le.trans hh1
      exact ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩
    simpa only [d, d', S, scalePhaseCLM_apply, add_zero] using
      sge_scaledField_lip hL hb hh hh1 (hLip _ hsr)
        (independentPath flow.Φ s r z) (independentPath flow.Φ s r w)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (f' := d')
    (δ := a) (K := K / h) (ε := 0) (a := 0) (b := h) hdcont hdder hd0 hdb q hq
  rw [sub_zero, gronwallBound_ε0] at hgron
  have hKq : (K / h) * q ≤ K := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hh).2 (mul_le_mul_of_nonneg_left hq.2 hK)
  change ‖scalePhase b h (independentRel flow.Φ s q z w)‖ ≤ _
  rw [← scalePhaseCLM_apply]
  exact hgron.trans (by
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hKq) (norm_nonneg _))

#print axioms sge_field_lip_pos
#print axioms sge_scaledField_lip
#print axioms sge_scaledFlow_lipschitz

end RieszChaos.ProofsB
