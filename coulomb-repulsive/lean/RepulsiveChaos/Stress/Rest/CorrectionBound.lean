module
public import RepulsiveChaos.Stress.Chord.Weights
public import RepulsiveChaos.Stress.Chord.CorrectionLocal
public import RepulsiveChaos.Stress.Chord.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- B1 reduction. The local second derivative estimate (F1) is given by the
Chord group; the entire frame-summed bound is uniform in the number of frames. -/
theorem correctionIntegrand_sum_le_of_locBound (D : ℝ) (hD : 0 ≤ D)
    (hLoc : ∀ {d : ℕ} (P : CoordinateProj d) (b : Frame) (v n : Pos),
      ‖locSecond P b v n‖ ≤ D * velocityWeight (v-frameVec b) * (1+‖v-frameVec b‖)*‖n‖*‖n‖) :
    ∃ CI : ℝ, 0 < CI ∧ ∀ {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d),
      c.Valid → ∀ i j : Fin n, ‖scaledN a H τ i j‖ = 1 →
        ∑ b ∈ c.frames, |correctionIntegrand a P H τ c b i j| ≤ CI := by
  obtain ⟨B,hB,hframe⟩ := StressChord.frame_sum 1
  refine ⟨D*B+1,by positivity,?_⟩
  intro n d a P H τ c hc i j hn
  let V : ℝ → Pos := fun u => chord u (scaledV a H τ i) (scaledV a H τ j)
  let G : Frame → ℝ → ℝ := fun b u => velocityWeight (V u-frameVec b)*(1+‖V u-frameVec b‖)
  have hV : Continuous V := by unfold V chord; fun_prop
  have hG (b : Frame) : Continuous (G b) := by
    exact (velocityWeight_continuous.comp (hV.sub continuous_const)).mul
      (continuous_const.add ((hV.sub continuous_const).norm))
  have hG0 (b : Frame) (u : ℝ) : 0 ≤ G b u := by
    dsimp [G]
    exact mul_nonneg ((StressChord.velocityWeight_facts.2.1 _).1.le) (by positivity)
  have hGI (b : Frame) : IntegrableOn (G b) (Icc (0:ℝ) 1) volume :=
    (hG b).continuousOn.integrableOn_compact isCompact_Icc
  have hψ := StressChord.stressPsi_facts.2.1 (scaledW a H τ i j)
  have hpair (b : Frame) (hb : b ∈ c.frames) :
      |correctionIntegrand a P H τ c b i j| ≤ D*(∫ u in Icc (0:ℝ) 1,G b u) := by
    let F := fun u => inner ℝ (locSecond P b (V u) (scaledN a H τ i j))
      (gradient (c.test b) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j)))
    have hF (u : ℝ) : ‖F u‖ ≤ D*G b u := by
      have hgrad := StressChord.norm_gradient_le (hc b hb)
        (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
      have hloc := hLoc P b (V u) (scaledN a H τ i j)
      rw [hn,mul_one,mul_one] at hloc
      calc
        _ ≤ ‖locSecond P b (V u) (scaledN a H τ i j)‖ *
            ‖gradient (c.test b) (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))‖ := norm_inner_le_norm _ _
        _ ≤ ‖locSecond P b (V u) (scaledN a H τ i j)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hgrad
        _ ≤ _ := by dsimp [G]; nlinarith only [hloc]
    have hI : ‖∫ u in Icc (0:ℝ) 1,F u‖ ≤ ∫ u in Icc (0:ℝ) 1,D*G b u :=
      norm_integral_le_of_norm_le ((hGI b).const_mul D) (Eventually.of_forall hF)
    change |stressPsi (scaledW a H τ i j)*(∫ u in Icc (0:ℝ) 1,F u)| ≤ _
    rw [abs_mul,abs_of_nonneg hψ.1,← Real.norm_eq_abs]
    calc
      _ ≤ ‖∫ u in Icc (0:ℝ) 1,F u‖ := mul_le_of_le_one_left (norm_nonneg _) hψ.2
      _ ≤ _ := by rw [← integral_const_mul]; exact hI
  have hsum : ∀ u, ∑ b ∈ c.frames,G b u ≤ B := by
    intro u
    have h := hframe c.frames (V u)
    simpa only [G,pow_one,mul_comm] using h
  have hIntSum : (∑ b ∈ c.frames,∫ u in Icc (0:ℝ) 1,G b u) ≤ B := by
    rw [← integral_finsetSum _ (fun b _ => hGI b)]
    calc
      _ ≤ ∫ _u in Icc (0:ℝ) 1,B := by
        apply integral_mono_ae
        · exact integrable_finsetSum _ (fun b _ => hGI b)
        · exact integrableOn_const (by simp [Real.volume_Icc])
        · exact Eventually.of_forall hsum
      _ = B := by simp [integral_const, measureReal_def, Real.volume_Icc]
  calc
    _ ≤ ∑ b ∈ c.frames,D*(∫ u in Icc (0:ℝ) 1,G b u) := Finset.sum_le_sum hpair
    _ = D*(∑ b ∈ c.frames,∫ u in Icc (0:ℝ) 1,G b u) := by rw [Finset.mul_sum]
    _ ≤ D*B := mul_le_mul_of_nonneg_left hIntSum hD
    _ ≤ _ := by linarith

/-- B1: the exact frame-summed correction bound using the verified F1 estimate. -/
theorem correctionIntegrand_sum_le :
    ∃ CI : ℝ, 0 < CI ∧ ∀ {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (c : FrameTests d),
      c.Valid → ∀ i j : Fin n, ‖scaledN a H τ i j‖ = 1 →
        ∑ b ∈ c.frames, |correctionIntegrand a P H τ c b i j| ≤ CI := by
  obtain ⟨_,_,_,D,hD,hLoc⟩ := StressChord.locA_facts
  exact correctionIntegrand_sum_le_of_locBound D hD (fun P b v n => (hLoc P b v n n n).2.2.1)

end RepulsiveChaos.StressRest
