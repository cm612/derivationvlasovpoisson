module
public import RepulsiveChaos.Fast.Passage.AffineFrame
public import RepulsiveChaos.Fast.Count.Exterior

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem metricEnergy_nn {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    (R κ : ℝ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (z h : Space d) : 0 ≤ metricEnergy φ center R κ z h := by
  unfold metricEnergy
  apply Finset.sum_nonneg
  intro k _
  have ha := softmax_admissible_nonneg hd hφ center hR (show 0 ≤ (2:ℝ)^k*κ by positivity)
  exact quad_nonneg_of_convex ha.1.1 ha.2.1 _ _

theorem metricEnergy_cont {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ) (center : Space d)
    (R κ : ℝ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) : Continuous (fun q : Space d × Space d => metricEnergy φ center R κ q.1 q.2) := by
  unfold metricEnergy
  apply continuous_finsetSum
  intro k _
  exact quad_continuous (softmax_admissible_nonneg hd hφ center hR (show 0 ≤ (2:ℝ)^k*κ by positivity)).2.1

theorem metricKinetic_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (i : Fin n) :
    ContinuousOn (fun τ => metricKinetic p a P H τ b φ i) (Icc 0 (H*s)) := by
  obtain ⟨_,hZ,hV,_,_,_⟩ := StressChord.chord_frame_facts p a ha hH hs P b i
  have hE : Continuous (fun q : Space (d+1) × Space (d+1) =>
      metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p) q.1 q.2) :=
    metricEnergy_cont (by omega) hφ _ _ _ (by unfold metricRadius; positivity) (by unfold metricKappa; positivity)
  have hP : ContinuousOn (fun τ => (frameZ a P H τ b i,frameH a P H τ b i)) (Icc 0 (H*s)) := hZ.prodMk hV
  have hh := hE.comp_continuousOn hP
  exact hh

theorem metricKinetic_nn {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (i : Fin n) :
    0 ≤ metricKinetic p a P H τ b φ i :=
  metricEnergy_nn (by omega) hφ _ _ _ (by unfold metricRadius; positivity) (by unfold metricKappa; positivity) _ _

theorem metricChord_nn {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (i j : Fin n) :
    0 ≤ metricChord p a P H τ b φ i j := by
  unfold metricChord
  exact integral_nonneg (fun _ => metricEnergy_nn (by omega) hφ _ _ _ (by unfold metricRadius; positivity) (by unfold metricKappa; positivity) _ _)

theorem weightedKinetic_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (i : Fin n) :
    ContinuousOn (fun τ => frameChi a H τ b i*metricKinetic p a P H τ b φ i) (Icc 0 (H*s)) := by
  apply ContinuousOn.mul
  · unfold frameChi
    exact velocityWeight_continuous.comp_continuousOn ((pressure_scaledV_cont p a ha H s hH hs i).sub continuousOn_const)
  · exact metricKinetic_cont p a ha P H s hH hs b φ hφ i

noncomputable def kineticRow {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (tests : FrameTests d) (i : Fin n) : ℝ :=
  ∑ b ∈ tests.frames,frameChi a H τ b i*metricKinetic p a P H τ b (tests.test b) i

theorem kineticRow_nn {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H τ : ℝ) (tests : FrameTests d) (hc : ∀ b ∈ tests.frames, ConvexLip (tests.test b)) (i : Fin n) :
    0 ≤ kineticRow p a P H τ tests i := by
  unfold kineticRow
  exact Finset.sum_nonneg fun b hb => mul_nonneg (velocityWeight_nonneg _) (metricKinetic_nn p a P H τ b _ (hc b hb) i)

theorem kineticRow_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (tests : FrameTests d) (hc : ∀ b ∈ tests.frames, ConvexLip (tests.test b)) (i : Fin n) :
    ContinuousOn (fun τ => kineticRow p a P H τ tests i) (Icc 0 (H*s)) := by
  unfold kineticRow
  exact continuousOn_finsetSum _ fun b hb => weightedKinetic_cont p a ha P H s hH hs b _ (hc b hb) i

/-- The marked kinetic part alone is bounded by the same action-family majorant. -/
theorem kineticRow_integral_bound (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), p.D=D → N₀ ≤ p.N →
    StressData p a → ∀ (P : CoordinateProj d) H s, (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ tests : FrameTests d, (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
      (∫ τ in Icc 0 (H*s),∑ i,kineticRow p a P H τ tests i) ≤ C*logScale p.N*stressJReal p a s := by
  obtain ⟨C,hC,N₀,hcount⟩ := metricScaleCount_le D hD
  refine ⟨2*Real.exp 3*C,by positivity,N₀,?_⟩
  intro n d p a hp hN ha P H s hd hH hs hJ tests hc
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  have hHp := StressChord.speedScale_pos hH
  have hNp : 0 < (p.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ha.valid.1)
  have hR : 0 < metricRadius p := by unfold metricRadius; positivity
  have hκ : 0 < metricKappa p := by unfold metricKappa; positivity
  let F (k : ℕ) : FrameTests d := ⟨tests.frames,fun b => softmaxTest (tests.test b) (frameCenter a P H b)
    (metricRadius p) ((2:ℝ)^k*metricKappa p)⟩
  have hF (k : ℕ) : (F k).Valid := softmax_frameTests_valid p a P H _ _ hR (by positivity) tests hc
  have hI : IntegrableOn (fun τ => 2*Real.exp 3 * ∑ k ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
      ∑ b ∈ (F k).frames,actionDensity p a P H τ b ((F k).test b)) (Icc 0 (H*s)) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k _
    apply integrable_finsetSum
    intro b hb
    exact ((action_facts p a ha P H s hH hs (F k) (hF k)).1 b hb).1
  have hh (τ : ℝ) : (∑ i,kineticRow p a P H τ tests i) ≤ 2*Real.exp 3 * ∑ k ∈ Finset.range
      (metricScaleCount (metricRadius p) (metricKappa p)),∑ b ∈ (F k).frames,actionDensity p a P H τ b ((F k).test b) := by
    refine le_trans ?_ (marked_density_le p a P H τ tests hc hlam hHp)
    unfold kineticRow
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro b hb
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (velocityWeight_nonneg _)
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro j _
    rw [marked_pair_identity]
    split
    · exact le_rfl
    · exact mul_nonneg (scaledStress_nonneg hlam a H τ i j) (setIntegral_nonneg measurableSet_Icc
        (fun u _ => metricEnergy_nn (by omega) (hc b hb) _ _ _ hR.le hκ.le _ _))
  have hbound := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun τ => Finset.sum_nonneg fun i _ => kineticRow_nn p a P H τ tests hc i)) hI (Filter.Eventually.of_forall hh)
  exact hbound.trans ((marked_integral_le p a ha P H s hd hH hs hJ tests hc).trans (by
    calc
      _ ≤ 2*Real.exp 3*(C*logScale p.N)*stressJReal p a s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcount p hp hN) (by positivity)) ENNReal.toReal_nonneg
      _ = _ := by ring))

end RepulsiveChaos
