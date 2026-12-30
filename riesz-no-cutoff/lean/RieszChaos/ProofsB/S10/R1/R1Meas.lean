module

public import RieszChaos.ProofsB.S10.R1.R1Engine
public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S3.GoodMeasure
public import RieszChaos.ProofsB.S9.MicJExpect
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
/-!
# Measurability and elementary bounds for the S10 `r = 1` row engine
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma predictionJKernel_eq_integral_bracket
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      ∫ u in (0 : ℝ)..(signH row N),
        predictionJBracket row N lval Φ s z z' u := by
  unfold predictionJKernel predictionJBracket
  rfl

lemma measurable_predictionJBracket_phasepair_of_signRow
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionJBracket row N lval flow.Φ s p.2.1 p.2.2 p.1) := by
  have hrel : Measurable (fun p : ℝ × (Phase × Phase) =>
      independentRel flow.Φ s p.1 p.2.1 p.2.2) :=
    measurable_independentRel_phasepair flow s
  have hY : Measurable (fun p : ℝ × (Phase × Phase) =>
      position (independentRel flow.Φ s p.1 p.2.1 p.2.2)) :=
    measurable_fst.comp hrel
  have hW : Measurable (fun p : ℝ × (Phase × Phase) =>
      velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) :=
    measurable_snd.comp hrel
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRadius row N lval hθ).continuous.measurable.comp hW
  have hρ : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRho row N lval (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hW
  have hBpow : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ))) := by
    have hpc : Continuous (fun x : ℝ => x ^ (2 - (row.d : ℝ))) := by
      refine continuous_id.rpow_const (fun x => ?_)
      right
      have hd := predictionRow_d_lt_one row hrow
      linarith
    exact hpc.measurable.comp hB
  have hM : Measurable (fun p : ℝ × (Phase × Phase) =>
      predictionM row N lval
        (position (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    (measurable_predictionM row N lval).comp (hY.prodMk hW)
  have h3B : Measurable (fun p : ℝ × (Phase × Phase) =>
      (3 : ℝ) * predictionRadius row N lval
        (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))) :=
    measurable_const.mul hB
  have hset : MeasurableSet {p : ℝ × (Phase × Phase) |
      ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
        3 * predictionRadius row N lval
          (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))} :=
    measurableSet_le hY.norm h3B
  have hind : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  have hufst : Measurable (fun p : ℝ × (Phase × Phase) => p.1) := measurable_fst
  have hfrac : Measurable (fun p : ℝ × (Phase × Phase) =>
      (if ‖position (independentRel flow.Φ s p.1 p.2.1 p.2.2)‖ ≤
          3 * predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2))
        then (1 : ℝ) else 0) /
        (predictionRho row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) *
          predictionRadius row N lval
            (velocity (independentRel flow.Φ s p.1 p.2.1 p.2.2)) ^ (2 - (row.d : ℝ)))) :=
    hind.div (hρ.mul hBpow)
  exact (hufst.mul hM).add hfrac

lemma measurable_predictionJKernel_phasepair_of_signRow
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase => predictionJKernel row N lval flow.Φ s q.1 q.2) := by
  have hbr := measurable_predictionJBracket_phasepair_of_signRow flow s hrow hN hl
  have hfun : Measurable (fun p : ℝ × (Phase × Phase) =>
      ∫ r in (0 : ℝ)..p.1,
        predictionJBracket row N lval flow.Φ s p.2.1 p.2.2 r) :=
    measurable_intervalIntegral_zero
      (f := fun (r : ℝ) (q : Phase × Phase) =>
        predictionJBracket row N lval flow.Φ s q.1 q.2 r) hbr
  have hpair : Measurable (fun q : Phase × Phase => (signH row N, q)) :=
    measurable_const.prodMk measurable_id
  have hcomp : Measurable (fun q : Phase × Phase =>
      ∫ r in (0 : ℝ)..(signH row N),
        predictionJBracket row N lval flow.Φ s q.1 q.2 r) := by
    have h := hfun.comp hpair
    simpa only [Function.comp_def] using h
  have heq : (fun q : Phase × Phase =>
      ∫ r in (0 : ℝ)..(signH row N),
        predictionJBracket row N lval flow.Φ s q.1 q.2 r) =
      fun q : Phase × Phase => predictionJKernel row N lval flow.Φ s q.1 q.2 := by
    funext q
    exact (predictionJKernel_eq_integral_bracket row N lval flow.Φ s q.1 q.2).symm
  rwa [heq] at hcomp

lemma measurable_predictionJKernelOffDiag_phasepair_of_signRow
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) :
    Measurable (fun q : Phase × Phase =>
      predictionJKernelOffDiag row N lval flow.Φ s q.1 q.2) := by
  have hK := measurable_predictionJKernel_phasepair_of_signRow flow s hrow hN hl
  have hEq : MeasurableSet {q : Phase × Phase | q.2 = q.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  have h : Measurable (fun q : Phase × Phase =>
      if q.2 = q.1 then (0 : ℝ) else predictionJKernel row N lval flow.Φ s q.1 q.2) :=
    Measurable.ite hEq (measurable_const : Measurable fun _ : Phase × Phase => (0 : ℝ)) hK
  simpa [predictionJKernelOffDiag] using h

/-! ## Pointwise comparison `|Q - K| ≤ C |K|` -/

lemma predictionQ_sub_kernel_le_normK
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (row : ScalesRow), IsSignScaleRow row → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ Y W : Pos,
          ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖ ≤
            C * ‖rieszKernel α Y‖ := by
  obtain ⟨Cq, hCq0, hCq⟩ := predictionQ_norm_le_bracket_uniform hα hχ
  refine ⟨Cq + 1, by linarith, ?_⟩
  intro row hrow N hN lval hl hlh Y W
  by_cases hY : Y = 0
  · subst hY
    have hQ0 : predictionQ α χ row N lval 0 W = 0 := by
      apply predictionQ_eq_zero_of_norm_le hχ row hN hl
      rw [norm_zero]
      exact (predictionRadius_pos row hN hl W).le
    simp [hQ0, rieszKernel_zero, hCq0]
  · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
    have hbase : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
    have hle : predictionRadius row N lval W + ‖Y‖ ≥ ‖Y‖ := by linarith
    have hpow : (predictionRadius row N lval W + ‖Y‖) ^ (-α) ≤ ‖Y‖ ^ (-α) := by
      refine Real.rpow_le_rpow_of_nonpos hYpos hle (by linarith [hα.pos])
    have hQle : ‖predictionQ α χ row N lval Y W‖ ≤ Cq * ‖Y‖ ^ (-α) := by
      calc ‖predictionQ α χ row N lval Y W‖
          ≤ Cq * (predictionRadius row N lval W + ‖Y‖) ^ (-α) := hCq row hrow hN hl hlh Y W
        _ ≤ Cq * ‖Y‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow hCq0
    have hKnorm : ‖rieszKernel α Y‖ = ‖Y‖ ^ (-α) := norm_rieszKernel α hY
    rw [hKnorm]
    have htri := norm_sub_le (predictionQ α χ row N lval Y W) (rieszKernel α Y)
    calc ‖predictionQ α χ row N lval Y W - rieszKernel α Y‖
        ≤ ‖predictionQ α χ row N lval Y W‖ + ‖rieszKernel α Y‖ := htri
      _ ≤ Cq * ‖Y‖ ^ (-α) + ‖Y‖ ^ (-α) := by
          rw [hKnorm]
          linarith
      _ = (Cq + 1) * ‖Y‖ ^ (-α) := by ring

/-! ## Atomlessness of the one-particle law -/

lemma volume_pos_singleton_eq_zero (x : Pos) : (volume : Measure Pos) {x} = 0 := by
  classical
  let e : Pos ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e (volume : Measure Pos) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hvol_pi : (volume : Measure (Fin 3 → ℝ)) {e x} = 0 := by
    have hset : ({e x} : Set (Fin 3 → ℝ)) =
        Set.univ.pi (fun i => ({e x i} : Set ℝ)) := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_pi, Set.mem_univ,
        true_implies]
      constructor
      · intro h; subst h; intro i; rfl
      · intro h; funext i; exact h i
    rw [hset, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) (by simp)
  have hpre : e ⁻¹' {e x} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective h, fun h => by rw [h]⟩
  calc (volume : Measure Pos) {x}
      = (volume : Measure Pos) (e ⁻¹' {e x}) := by rw [hpre]
    _ = (Measure.map e (volume : Measure Pos)) {e x} := by
        rw [Measure.map_apply e.measurable (measurableSet_singleton _)]
    _ = (volume : Measure (Fin 3 → ℝ)) {e x} := by rw [hmp.map_eq]
    _ = 0 := hvol_pi

lemma vlasovMeasure_singleton_eq_zero {f : ℝ → Phase → ℝ} (s : ℝ) (z : Phase) :
    vlasovMeasure f s {z} = 0 := by
  unfold vlasovMeasure
  rw [withDensity_apply _ (measurableSet_singleton z)]
  have hvol : (volume : Measure Phase) {z} = 0 := by
    have hz : ({z} : Set Phase) = ({z.1} : Set Pos) ×ˢ ({z.2} : Set Pos) := by
      ext p
      simp only [Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
    rw [hz]
    change ((volume : Measure Pos).prod (volume : Measure Pos))
      (({z.1} : Set Pos) ×ˢ ({z.2} : Set Pos)) = 0
    rw [Measure.prod_prod, volume_pos_singleton_eq_zero z.1, zero_mul]
  exact setLIntegral_measure_zero {z} _ hvol

end RieszChaos.ProofsB.S10.R1
