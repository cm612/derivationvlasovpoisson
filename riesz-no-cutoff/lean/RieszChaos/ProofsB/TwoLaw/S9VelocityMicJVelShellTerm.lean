module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S9.Velocity.MicJVelShellTerm
public import RieszChaos.ProofsB.TwoLaw.ProofsBeApplyCent
public import RieszChaos.ProofsB.TwoLaw.S9VelocityMicJVelFlowBasic
public import RieszChaos.ProofsB.TwoLaw.ShellVisits

/-! Version for two laws of
`RieszChaos.ProofsB.S9.Velocity.MicJVelShellTerm`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma micJVel_weighted_force_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α)
    {d Cw h0w : ℝ} (hCw0 : 0 ≤ Cw)
    (hweighted : ∀ r h s u, 0 < r → r ≤ h → 0 < h → h ≤ h0w → s ∈ Set.Icc (0 : ℝ) T →
      0 ≤ u → u ≤ h → ∀ (ζ : Pos) (zi : Phase),
        ∫⁻ zj : Phase, ENNReal.ofReal
            (Set.indicator {zj : Phase |
                ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
              (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj)
          ∂(vlasovMeasure lawD s)
          ≤ ENNReal.ofReal (Cw * r ^ 3 * (r + u) ^ (-2 + d)))
    {r h s u : ℝ} (hr : 0 < r) (hrh : r ≤ h) (hh : 0 < h) (hh0 : h ≤ h0w)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hu0 : 0 ≤ u) (huh : u ≤ h) (hu1 : u ≤ 1)
    (ζ : Pos) (zi : Phase) :
    ∫ zj : Phase,
        (if ‖position (flow.Φ (s + u) s zi) -
              position (flow.Φ (s + u) s zj)‖ ≤ 2 * r then (1 : ℝ) else 0) *
          ‖rieszKernel α (position zj - ζ)‖ ∂(vlasovMeasure lawD s)
      ≤ Cw * r ^ 3 * (r + u) ^ (-2 + d) := by
  classical
  have hsuprof : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu0], by linarith [hs.2, hu1]⟩
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hFlowCont : Continuous (fun zj : Phase => flow.Φ (s + u) s zj) :=
    RieszChaos.ProofsB.flow_two_time_continuous_gen hframe hsprof hsuprof
  have hpos_cont : Continuous (fun p : Phase => position p) := by
    simpa [position] using (continuous_fst : Continuous (fun p : Phase => p.1))
  let A : Set Phase := {zj : Phase |
    ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖ ≤ 2 * r}
  have hAmeas : MeasurableSet A := by
    have h1 : Measurable (fun zj : Phase =>
        ‖position (flow.Φ (s + u) s zi) - position (flow.Φ (s + u) s zj)‖) :=
      ((continuous_const.sub (hpos_cont.comp hFlowCont)).norm).measurable
    exact measurableSet_le h1 measurable_const
  let G : Phase → ℝ := fun zj => A.indicator (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  have hKint : Integrable (fun zj : Phase => ‖rieszKernel α (position zj - ζ)‖)
      (vlasovMeasure lawD s) := by
    simpa [position] using (hKr s hsprof ζ).1
  have hKmeas : Measurable (fun zj : Phase => ‖rieszKernel α (position zj - ζ)‖) := by
    have h1 : Measurable (fun zj : Phase => position zj - ζ) :=
      (hpos_cont.sub continuous_const).measurable
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp h1).norm
  have hGmeas : Measurable G := hKmeas.indicator hAmeas
  have hGnonneg : 0 ≤ᵐ[vlasovMeasure lawD s] G :=
    Eventually.of_forall (fun zj => Set.indicator_nonneg (fun _ _ => norm_nonneg _) zj)
  have hGint : Integrable G (vlasovMeasure lawD s) :=
    Integrable.mono' hKint hGmeas.aestronglyMeasurable
      (Eventually.of_forall (fun zj => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) zj)]
        exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) zj))
  have hGr : (fun zj : Phase =>
        (if ‖position (flow.Φ (s + u) s zi) -
              position (flow.Φ (s + u) s zj)‖ ≤ 2 * r then (1 : ℝ) else 0) *
          ‖rieszKernel α (position zj - ζ)‖) = G := by
    funext zj
    dsimp only [G]
    by_cases h : zj ∈ A
    · rw [Set.indicator_of_mem h]
      have hraw : ‖position (flow.Φ (s + u) s zi) -
          position (flow.Φ (s + u) s zj)‖ ≤ 2 * r := h
      rw [if_pos hraw, one_mul]
    · rw [Set.indicator_of_notMem h]
      have hraw : ¬ (‖position (flow.Φ (s + u) s zi) -
          position (flow.Φ (s + u) s zj)‖ ≤ 2 * r) := h
      rw [if_neg hraw, zero_mul]
  have hofReal : ENNReal.ofReal (∫ zj, G zj ∂(vlasovMeasure lawD s)) =
      ∫⁻ zj, ENNReal.ofReal (G zj) ∂(vlasovMeasure lawD s) :=
    ofReal_integral_eq_lintegral_ofReal hGint hGnonneg
  have hlbound := hweighted r h s u hr hrh hh hh0 hs hu0 huh ζ zi
  have hG_eq : (fun zj : Phase => ENNReal.ofReal (G zj)) =
      fun zj : Phase => ENNReal.ofReal
        (Set.indicator A (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj) := by
    funext zj
    by_cases h : zj ∈ A <;> simp [G, h]
  rw [hG_eq] at hofReal
  have hrew : (∫ zj : Phase,
        (if ‖position (flow.Φ (s + u) s zi) -
              position (flow.Φ (s + u) s zj)‖ ≤ 2 * r then (1 : ℝ) else 0) *
          ‖rieszKernel α (position zj - ζ)‖ ∂(vlasovMeasure lawD s)) =
      ∫ zj, G zj ∂(vlasovMeasure lawD s) := by rw [hGr]
  rw [hrew, ← ENNReal.ofReal_le_ofReal_iff]
  · rw [hofReal]
    exact hlbound
  · have hnonneg : 0 ≤ Cw * r ^ 3 * (r + u) ^ (-2 + d) := by
      have hp : 0 ≤ (r + u) ^ (-2 + d) := Real.rpow_nonneg (by linarith [hr, hu0]) _
      positivity
    exact hnonneg

noncomputable def micJVelShellTerm_gen (lawD : ℝ → Phase → ℝ) (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ z' : Phase, micJVelShellIntegrand flow row N lval s z ζ k (u, z') ∂(vlasovMeasure lawD s)

lemma measurable_micJVelShellTerm_gen {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) :
    Measurable (micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k) := by
  have hmeas_int := measurable_micJVelShellIntegrand (f := f) flow row hN hl s z ζ k
  exact hmeas_int.stronglyMeasurable.integral_prod_right'.measurable

lemma micJVelShellTerm_nonneg_gen {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (s : ℝ) (z : Phase) (ζ : Pos) (k : ℕ) (u : ℝ) :
    0 ≤ micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k u := by
  unfold micJVelShellTerm_gen micJVelShellIntegrand
  refine integral_nonneg (fun z' => ?_)
  exact mul_nonneg
    (micJVelShellCoeff_nonneg hrow hN hl flow.Φ s z k u z')
    (norm_nonneg _)

lemma micJVelShellTerm_intervalIntegrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd1 : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (z : Phase) (ζ : Pos) (k : ℕ) :
    IntervalIntegrable (micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k) volume
      (0 : ℝ) (signH row N) := by
  classical
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθle : predictionTheta row N lval ≤ 1 :=
    predictionTheta_le_one_s1 hd1 hN hl hlh
  have hρpos : ∀ (u : ℝ) (z' : Phase),
      0 < predictionRho row N lval
        (velocity (independentRel flow.Φ s u z z')) := fun u z' =>
    predictionRho_pos row N lval _ hθ
  have hρle : ∀ (u : ℝ) (z' : Phase),
      predictionRho row N lval
        (velocity (independentRel flow.Φ s u z z')) ≤ 1 := fun u z' =>
    predictionRho_le_one hd1 hN hl hlh _
  have hcoeff_nn : 0 ≤ 2 * (micJVelU k)⁻¹ *
      (micJVelC row lval k) ^ (-(2 - (row.d : ℝ))) := by
    have h1 : 0 < micJVelU k := micJVelU_pos k
    have h2 : 0 < micJVelC row lval k := micJVelC_pos hl k
    have h3 : 0 < (micJVelC row lval k) ^ (-(2 - (row.d : ℝ))) :=
      Real.rpow_pos_of_pos h2 _
    positivity
  have hsetbdd : ∃ Kr : ℝ, 0 ≤ Kr ∧
      ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) ≤ Kr := by
    obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
    refine ⟨Kr, hKr0, ?_⟩
    have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    simpa [position] using (hKr s hsprof ζ).2
  obtain ⟨Kr, hKr0, hKbound⟩ := hsetbdd
  set Cbound : ℝ := 2 * (micJVelU k)⁻¹ *
      (micJVelC row lval k) ^ (-(2 - (row.d : ℝ))) * Kr with hCbound
  have hCbound0 : 0 ≤ Cbound := by
    have := hKr0
    positivity
  have hpoint_bound : ∀ u : ℝ,
      |micJVelShellTerm_gen lawD (f := f) flow row N lval s z ζ k u| ≤ Cbound := by
    intro u
    have hnonneg := micJVelShellTerm_nonneg_gen (lawD := lawD) (f := f) flow row hrow hN hl s z ζ k u
    rw [abs_of_nonneg hnonneg]
    unfold micJVelShellTerm_gen
    have hKint : Integrable (fun z' : Phase => ‖rieszKernel α (position z' - ζ)‖)
        (vlasovMeasure lawD s) := by
      obtain ⟨Kr', hKr0', hKr'⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
      have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
      simpa [position] using (hKr' s hsprof ζ).1
    have hmaj_int : Integrable (fun z' : Phase =>
        (2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))) *
          ‖rieszKernel α (position z' - ζ)‖) (vlasovMeasure lawD s) :=
      hKint.const_mul _
    have hmono : ∫ z' : Phase,
          (micJVelShellCoeff row N lval flow.Φ s z k (u, z') *
            ‖rieszKernel α (position z' - ζ)‖) ∂(vlasovMeasure lawD s) ≤
        ∫ z' : Phase,
          (2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))) *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) := by
      refine integral_mono_of_nonneg ?_ hmaj_int ?_
      · refine Eventually.of_forall (fun z' => ?_)
        exact mul_nonneg (micJVelShellCoeff_nonneg hrow hN hl flow.Φ s z k u z') (norm_nonneg _)
      · refine Eventually.of_forall (fun z' => ?_)
        have hle := micJVelShellCoeff_le_bound hrow hd1 hN hl hlh flow.Φ s z k u z'
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    calc ∫ z' : Phase,
          micJVelShellCoeff row N lval flow.Φ s z k (u, z') *
            ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s)
        ≤ ∫ z' : Phase,
            (2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))) *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) := hmono
      _ = (2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))) *
            ∫ z' : Phase, ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure lawD s) :=
          integral_const_mul _ _
      _ ≤ (2 * (micJVelU k)⁻¹ * (micJVelC row lval k) ^ (-(2 - (row.d : ℝ)))) * Kr :=
          mul_le_mul_of_nonneg_left hKbound hcoeff_nn
      _ = Cbound := by rw [hCbound]
  have hmeas := measurable_micJVelShellTerm_gen (lawD := lawD) (f := f) flow row hN hl s z ζ k
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cbound)) ?_ ?_
  · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  · filter_upwards with u
    exact hpoint_bound u

lemma micJVel_set_kernel_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) (hα : IsRieszExponent α)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ζ : Pos)
    {E : Set Phase} (hE : MeasurableSet E) :
    Integrable (fun zj : Phase => E.indicator
      (fun zj => ‖rieszKernel α (position zj - ζ)‖) zj) (vlasovMeasure lawD s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨Kr, hKr0, hKr⟩ := RieszChaos.Proofs.be_K_norm_bound_gen hbase hα
  have hKint : Integrable (fun zj : Phase => ‖rieszKernel α (position zj - ζ)‖)
      (vlasovMeasure lawD s) := by
    simpa [position] using (hKr s hsprof ζ).1
  exact hKint.indicator hE

lemma measurableSet_micJVelForceSet_gen
    (flow : IndependentVlasovFlow α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (z : Phase) (k : ℕ) :
    MeasurableSet (micJVelForceSet (f := f) flow row N lval s z k u) := by
  have hcont := micJVel_indPath_contDiff_gen (f := f) hframe hs hu0 hu1
  have hpos_cont : Continuous (fun q : Phase => position q) := by
    simpa [position] using (continuous_fst : Continuous (fun q : Phase => q.1))
  have hvel_cont : Continuous (fun q : Phase => velocity q) := by
    simpa [velocity] using (continuous_snd : Continuous (fun q : Phase => q.2))
  have hYcont : Continuous (fun z' : Phase =>
      position (independentRel flow.Φ s u z z')) := by
    have h1 : Continuous (fun z' : Phase => position (independentPath flow.Φ s u z')) :=
      hpos_cont.comp hcont.continuous
    have heq : (fun z' : Phase => position (independentRel flow.Φ s u z z')) =
        fun z' => position (independentPath flow.Φ s u z) -
          position (independentPath flow.Φ s u z') := by
      funext z'
      simp [independentRel, independentPath, position]
    rw [heq]
    exact continuous_const.sub h1
  have hWcont : Continuous (fun z' : Phase =>
      velocity (independentRel flow.Φ s u z z')) := by
    have h1 : Continuous (fun z' : Phase => velocity (independentPath flow.Φ s u z')) :=
      hvel_cont.comp hcont.continuous
    have heq : (fun z' : Phase => velocity (independentRel flow.Φ s u z z')) =
        fun z' => velocity (independentPath flow.Φ s u z) -
          velocity (independentPath flow.Φ s u z') := by
      funext z'
      simp [independentRel, independentPath, velocity]
    rw [heq]
    exact continuous_const.sub h1
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρmeas : Measurable (fun z' : Phase =>
      predictionRho row N lval (velocity (independentRel flow.Φ s u z z'))) :=
    (contDiff_predictionRho row N lval hθ).continuous.measurable.comp hWcont.measurable
  have hBmeas : Measurable (fun z' : Phase =>
      predictionRadius row N lval (velocity (independentRel flow.Φ s u z z'))) :=
    (contDiff_predictionRadius row N lval hθ).continuous.measurable.comp hWcont.measurable
  have hshell_meas : MeasurableSet {z' : Phase |
      velocity (independentRel flow.Φ s u z z') ∈ micJVelShellSet row N lval k} := by
    have hset : {z' : Phase |
        velocity (independentRel flow.Φ s u z z') ∈ micJVelShellSet row N lval k} =
        {z' : Phase |
          (1 / 2 : ℝ) ^ (k + 1) <
              predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ∧
            predictionRho row N lval (velocity (independentRel flow.Φ s u z z')) ≤
              (1 / 2 : ℝ) ^ k} := by
      ext z'
      simp [micJVelShellSet]
    rw [hset]
    exact (measurableSet_lt measurable_const hρmeas).inter
      (measurableSet_le hρmeas measurable_const)
  have hYmeas : Measurable (fun z' : Phase =>
      ‖position (independentRel flow.Φ s u z z')‖) := hYcont.norm.measurable
  have hcond2 : MeasurableSet {z' : Phase |
      ‖position (independentRel flow.Φ s u z z')‖ ≤
        3 * predictionRadius row N lval
          (velocity (independentRel flow.Φ s u z z'))} :=
    measurableSet_le hYmeas (hBmeas.const_mul 3)
  exact hshell_meas.inter hcond2

end RieszChaos
