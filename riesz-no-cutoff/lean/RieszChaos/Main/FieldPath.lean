module

public import RieszChaos.Main.ProcessData

/-!
# Collision-safe empirical field paths

This module supplies the common field component used by `theo:process` and
`cor:zero`.  The empirical path is proved continuous for every collision-free
initial configuration, using joint `C¹` characteristics and tests.  The
path-valued variable defaults to zero on the collision set, which is null
under the initial product law.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RieszChaos

/-- The collision set is measurable. -/
lemma measurableSet_collisionSet (N : ℕ) : MeasurableSet (collisionSet N) := by
  have hpos : ∀ i : Fin N, Continuous (fun Z : Config N => position (Z i)) := by
    intro i
    exact (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp (continuous_apply i)
  have hset : collisionSet N = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      {Z : Config N | position (Z i) = position (Z j)} := by
    ext Z
    simp [collisionSet]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (isClosed_eq (hpos i) (hpos j)).measurableSet

/-- The initial product law assigns zero mass to the collision set. -/
theorem initialProductLaw_collisionSet_eq_zero {N : ℕ} {fin : Phase → ℝ}
    (hfin : Measurable fin) : initialProductLaw fin N (collisionSet N) = 0 := by
  rw [initialProductLaw_eq_withDensity hfin,
    withDensity_apply _ (measurableSet_collisionSet N)]
  rw [Measure.restrict_zero_set (volume_collisionSet_eq_zero N), lintegral_zero_measure]

/-- Continuity of one empirical field component along a collision-free
trajectory, in real time on `[0,T]`. -/
theorem continuousOn_processFieldAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    (φ : ProcessTest f T) {Z : Config N} (hZ : IsCollisionFree Z) :
    ContinuousOn (fun t : ℝ => processFieldAt D S t (φ.toFun t) Z)
      (processTimeInterval T) := by
  let F : ℝ × Phase → ℝ := fun p => φ.toFun p.1 (backwardCharacteristic D.Φ p.1 p.2)
  have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × Phase => backwardCharacteristic D.Φ p.1 p.2)
      ((processTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    apply D.frame.characteristics.contDiffOn_backward.mono
    exact Set.prod_mono_left (Set.Icc_subset_Icc (by linarith [_hT]) (by linarith))
  have hF : ContDiffOn ℝ 1 F
      ((processTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    apply φ.contDiff.comp (contDiffOn_fst.prodMk hΦ)
    intro p hp
    exact hp
  have hScont : ContinuousOn (fun t : ℝ => S t Z) (processTimeInterval T) := by
    intro t ht
    exact (hS.deriv t Z hZ).continuousAt.continuousWithinAt
  have hpath : ∀ i : Fin N, ContinuousOn (fun t : ℝ => F (t, (S t Z) i))
      (processTimeInterval T) := by
    intro i
    apply hF.continuousOn.comp (continuousOn_id.prodMk ((continuous_apply i).comp_continuousOn hScont))
    intro t ht
    exact ⟨ht, Set.mem_univ _⟩
  unfold processFieldAt pulledBackEmpiricalField empiricalField vlasovPullback
  apply ContinuousOn.const_mul
  have hfun : (fun x : ℝ => ∑ i : Fin N,
      φ.toFun x (backwardCharacteristic D.Φ x (S x Z i))) =
      ∑ i : Fin N, (fun x : ℝ => F (x, (S x Z) i)) := by
    funext t
    simp [F, backwardCharacteristic]
  rw [hfun]
  exact Finset.sum_induction
    (fun i : Fin N => fun t : ℝ => F (t, (S t Z) i))
    (fun f : ℝ → ℝ => ContinuousOn f (processTimeInterval T))
    (fun f g hf hg => hf.add hg) continuousOn_const (fun i hi => hpath i)

/-- The finite vector of empirical field components is continuous on the
collision-free set. -/
theorem continuous_processFieldComponent {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N} (hZ : IsCollisionFree Z) :
    Continuous (fun t : processTimeInterval T => fun k : Fin m =>
      processFieldAt D S t.1 ((φ k).toFun t.1) Z) := by
  let g : ℝ → (Fin m → ℝ) := fun t k => processFieldAt D S t ((φ k).toFun t) Z
  change Continuous (Set.domRestrict (processTimeInterval T) g)
  apply continuousOn_iff_continuous_domRestrict.mp
  apply continuousOn_pi'
  intro k
  exact continuousOn_processFieldAt hT D S hS (φ k) hZ

/-- A collision-safe empirical field path.  On the collision set it defaults
to the zero continuous map; on collision-free configurations it is the path
proved continuous by `continuous_processFieldComponent`. -/
noncomputable def processFieldPath {α T : ℝ} {f : ℝ → Phase → ℝ}
    (_hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (_hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) (Z : Config N) :
    C(processTimeInterval T, Fin m → ℝ) := by
  classical
  exact if hZ : IsCollisionFree Z then
    if h : Continuous (fun t : processTimeInterval T => fun k : Fin m =>
        processFieldAt D S t.1 ((φ k).toFun t.1) Z) then
      ⟨fun t : processTimeInterval T => fun k : Fin m =>
        processFieldAt D S t.1 ((φ k).toFun t.1) Z, h⟩
    else 0
  else 0

/-- On collision-free configurations the field path has the explicit value
proved continuous by `continuous_processFieldComponent`. -/
theorem processFieldPath_eq_of_collisionFree {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N} (hZ : IsCollisionFree Z) :
    processFieldPath hT D S hS φ Z = ⟨fun t : processTimeInterval T =>
      fun k : Fin m => processFieldAt D S t.1 ((φ k).toFun t.1) Z,
      continuous_processFieldComponent hT D S hS φ hZ⟩ := by
  classical simp [processFieldPath, hZ, continuous_processFieldComponent hT D S hS φ hZ]

/-- On the collision set the field path is the zero default. -/
theorem processFieldPath_of_mem_collisionSet {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 < T) (D : LinearisedData α T f)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow α S)
    {m : ℕ} (φ : Fin m → ProcessTest f T) {Z : Config N}
    (hZ : Z ∈ collisionSet N) : processFieldPath hT D S hS φ Z = 0 := by
  have hnot : ¬ IsCollisionFree Z := fun hfree =>
    (isCollisionFree_iff_not_mem_collisionSet Z).mp hfree hZ
  classical simp [processFieldPath, hnot]

end RieszChaos
