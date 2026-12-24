module
public import RepulsiveChaos.Long.Affine.Kappa
public import RepulsiveChaos.Fast.Passage.Kinetic

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- The force ratio `scaledForce / scaledR` is continuous on the window for a pair `i ≠ j`. -/
theorem scaledForce_ratio_contOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) {i j : Fin n} (hij : i ≠ j) :
    ContinuousOn (fun τ => scaledForce p a H τ i j / scaledR a H τ i j) (Icc 0 (H * s)) := by
  have hH0 : 0 < H := speedScale_pos hH
  have hR : ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H * s)) :=
    scaledR_continuousOn p a ha H s hH0 hs i j
  have hpos : ∀ τ ∈ Icc (0:ℝ) (H * s), 0 < scaledR a H τ i j := fun τ hτ =>
    StressChord.scaledR_pos_of_mem ha hH hs hij hτ
  have hF : ContinuousOn (fun τ => scaledForce p a H τ i j) (Icc 0 (H * s)) := by
    unfold scaledForce dimForce
    refine ContinuousOn.div_const ?_ _
    have h1 : ContinuousOn (fun τ => scaledR a H τ i j ^ (1 - p.sigma)) (Icc 0 (H * s)) :=
      hR.rpow_const (fun τ hτ => Or.inl (hpos τ hτ).ne')
    have h2 : ContinuousOn (fun τ => scaledR a H τ i j ^ (-2:ℝ)) (Icc 0 (H * s)) :=
      hR.rpow_const (fun τ hτ => Or.inl (hpos τ hτ).ne')
    exact continuousOn_const.mul (continuous_min.comp_continuousOn (h1.prodMk h2))
  exact hF.div hR (fun τ hτ => (hpos τ hτ).ne')

/-- Each marked weight is integrable on the window. -/
theorem markedWeight_integrableOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    IntegrableOn (fun τ => markedWeight p a H τ i j) (Icc 0 (H * s)) := by
  by_cases hij : i = j
  · subst hij
    have hc : (fun τ => markedWeight p a H τ i i) = fun _ => ell p H := by
      funext τ; simp [markedWeight]
    rw [hc]
    exact integrableOn_const
  · have hH0 : 0 < H := speedScale_pos hH
    have hg := scaledForce_ratio_contOn ha hH hs hij
    have hW : ContinuousOn (fun τ => ‖scaledW a H τ i j‖) (Icc 0 (H * s)) :=
      scaledW_continuousOn ha H s hH0 hs i j
    have hS : IsClosed ((Icc (0:ℝ) (H * s)) ∩ (fun τ => ‖scaledW a H τ i j‖) ⁻¹' Iic 3) :=
      hW.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hind : IntegrableOn
        (((Icc (0:ℝ) (H * s)) ∩ (fun τ => ‖scaledW a H τ i j‖) ⁻¹' Iic 3).indicator
          (fun τ => scaledForce p a H τ i j / scaledR a H τ i j)) (Icc 0 (H * s)) :=
      (hg.integrableOn_Icc).indicator hS.measurableSet
    refine hind.congr_fun (fun τ hτ => ?_) measurableSet_Icc
    unfold markedWeight
    simp [hij, Set.indicator_apply, hτ]

/-- The chord is jointly continuous in the parameter and both endpoints. -/
theorem chord_joint_contOn {d : ℕ} {S : Set (ℝ × ℝ)} {A B : ℝ × ℝ → Space d}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun q : ℝ × ℝ => chord q.2 (A q) (B q)) S := by
  have hc : Continuous (fun x : ℝ × (Space d × Space d) => chord x.1 x.2.1 x.2.2) := by
    unfold chord; fun_prop
  exact hc.comp_continuousOn (continuous_snd.continuousOn.prodMk (hA.prodMk hB))

/-- Metric energy composed with two continuous arguments. -/
theorem energy_joint_contOn {d : ℕ} {S : Set (ℝ × ℝ)} {A B : ℝ × ℝ → Space d}
    {E : Space d × Space d → ℝ} (hE : Continuous E) (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun q : ℝ × ℝ => E (A q, B q)) S :=
  hE.comp_continuousOn (hA.prodMk hB)

/-- The chord integral of the metric energy is continuous in time on the window. -/
theorem metricChord_contOn {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d+1) → ℝ} (hφ : ConvexLip φ) (i j : Fin n) :
    ContinuousOn (fun τ => metricChord p a P H τ b φ i j) (Icc 0 (H * s)) := by
  have hH0 : 0 < H := speedScale_pos hH
  have hab : (0:ℝ) ≤ H * s := mul_nonneg hH0.le hs.1
  obtain ⟨-, hZi, -, -, -, -⟩ := StressChord.chord_frame_facts p a ha hH hs P b i
  obtain ⟨-, hZj, -, -, -, -⟩ := StressChord.chord_frame_facts p a ha hH hs P b j
  have hE : Continuous (fun q : Space (d+1) × Space (d+1) =>
      metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p) q.1 q.2) :=
    metricEnergy_cont (by omega) hφ _ _ _ (by unfold metricRadius; positivity)
      (by unfold metricKappa; positivity)
  set S : Set (ℝ × ℝ) := Icc 0 (H * s) ×ˢ Icc (0:ℝ) 1 with hSdef
  have hZi' : ContinuousOn (fun q : ℝ × ℝ => frameZ a P H q.1 b i) S :=
    hZi.comp continuousOn_fst (fun q hq => hq.1)
  have hZj' : ContinuousOn (fun q : ℝ × ℝ => frameZ a P H q.1 b j) S :=
    hZj.comp continuousOn_fst (fun q hq => hq.1)
  have hc1 : ContinuousOn (fun q : ℝ × ℝ =>
      chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j)) S :=
    chord_joint_contOn hZi' hZj'
  have hFq : ContinuousOn (fun q : ℝ × ℝ =>
      metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
        (chord q.2 (frameZ a P H q.1 b i) (frameZ a P H q.1 b j))
        (frameZ a P H q.1 b i - frameZ a P H q.1 b j)) S :=
    energy_joint_contOn hE hc1 (hZi'.sub hZj')
  unfold metricChord
  exact continuousOn_param_integral (F := fun τ u =>
      metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
        (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
        (frameZ a P H τ b i - frameZ a P H τ b j)) hab hFq

/-- Each cost summand `frameChi * (kinetic + marked chords)` is integrable on the window. -/
theorem cost_summand_integrableOn {n d : ℕ} {p : StressParams} {a : StressPaths n}
    (ha : StressData p a) (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) {φ : Space (d+1) → ℝ} (hφ : ConvexLip φ) (i : Fin n) :
    IntegrableOn (fun τ => frameChi a H τ b i *
      (metricKinetic p a P H τ b φ i + ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b φ i l))
      (Icc 0 (H * s)) := by
  have hH0 : 0 < H := speedScale_pos hH
  have hfc : ContinuousOn (fun τ => frameChi a H τ b i) (Icc 0 (H * s)) := by
    unfold frameChi
    exact velocityWeight_continuous.comp_continuousOn
      ((pressure_scaledV_cont p a ha H s hH hs i).sub continuousOn_const)
  have hkin : IntegrableOn (fun τ => frameChi a H τ b i * metricKinetic p a P H τ b φ i)
      (Icc 0 (H * s)) :=
    (weightedKinetic_cont p a ha P H s hH hs b φ hφ i).integrableOn_Icc
  have hterm : ∀ l, IntegrableOn (fun τ =>
      (markedWeight p a H τ i l * metricChord p a P H τ b φ i l) * frameChi a H τ b i)
      (Icc 0 (H * s)) := fun l =>
    ((markedWeight_integrableOn ha hH hs i l).mul_continuousOn
      (metricChord_contOn ha P hH hs b hφ i l) isCompact_Icc).mul_continuousOn hfc isCompact_Icc
  have hsum : IntegrableOn (fun τ =>
      ∑ l, (markedWeight p a H τ i l * metricChord p a P H τ b φ i l) * frameChi a H τ b i)
      (Icc 0 (H * s)) :=
    integrable_finsetSum _ (fun l _ => hterm l)
  have key : (fun τ => frameChi a H τ b i *
      (metricKinetic p a P H τ b φ i + ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b φ i l))
      = fun τ => frameChi a H τ b i * metricKinetic p a P H τ b φ i +
          ∑ l, (markedWeight p a H τ i l * metricChord p a P H τ b φ i l) * frameChi a H τ b i := by
    funext τ
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [key]
  exact hkin.add hsum

end RepulsiveChaos
