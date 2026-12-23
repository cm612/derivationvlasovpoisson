module

public import VPFPChaos.Infra.ODE.LocalExistence
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniqueness of pathwise particle solutions

Decision C4 and gate G1 (`isParticleSol_unique`). A particle solution `Z` on `[0,T]` gives the
phase-space state `phaseOf Z t i = (X_i(t), V_i(t) - c w_i(t))`, which solves the ODE with the
field `partField` (`Field.lean`). Two solutions with the same start are then equal by the
one-sided Gronwall uniqueness of Mathlib, on the compact set of their trajectories, which lies in
`𝒪` (where the field is Lipschitz).

Main declarations: `phaseOf`, `force_congr_pos`, `phaseOf_hasDerivWithinAt`,
`isParticleSol_unique`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

/-- The phase-space state of a particle path: `phaseOf Z t i = (X_i(t), V_i(t) - c w_i(t))` with
`c = √(2σ)`. -/
noncomputable def phaseOf (I : Interaction) (N : ℕ) (w : Fin N → C(ℝ≥0, Pos))
    (Z : ℝ → Config N) (t : ℝ) : Config N :=
  fun i => ((Z t i).1, (Z t i).2 - Real.sqrt (2 * I.σ) • noiseAt (w i) t)

/-- The force depends on the configuration only through the positions. -/
theorem force_congr_pos {I : Interaction} {N : ℕ} {z z' : Config N}
    (h : ∀ i, (z i).1 = (z' i).1) (i : Fin N) : force I N z i = force I N z' i := by
  unfold force
  simp only [h]

/-- FTC for a function continuous on `[0,T]`: the integral from `0` has derivative `f t` within
`[0,T]` at every `t ∈ [0,T]`. The integrand is extended by clamping, which is continuous on `ℝ`. -/
theorem hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {T : ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) T)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => ∫ u in (0 : ℝ)..s, f u) (f t) (Icc (0 : ℝ) T) t := by
  set clamp : ℝ → ℝ := fun u => max 0 (min u T) with hclamp
  have hclampC : Continuous clamp := by fun_prop
  have hclampI : ∀ u, clamp u ∈ Icc (0 : ℝ) T := fun u =>
    ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_right _ _)⟩
  have hclampId : ∀ u ∈ Icc (0 : ℝ) T, clamp u = u := fun u hu => by
    simp only [hclamp]
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hg : Continuous (fun u => f (clamp u)) := hf.comp_continuous hclampC hclampI
  have hdiff : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, f (clamp u)) (f (clamp t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hcongr : ∀ s ∈ Icc (0 : ℝ) T, (∫ u in (0 : ℝ)..s, f u) = ∫ u in (0 : ℝ)..s, f (clamp u) := by
    intro s hs
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Icc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hs.1] at hu
      exact ⟨hu.1, hu.2.trans hs.2⟩
    simp only [hclampId u hu']
  have h1 : HasDerivWithinAt (fun s => ∫ u in (0 : ℝ)..s, f u) (f (clamp t)) (Icc (0 : ℝ) T) t :=
    hdiff.hasDerivWithinAt.congr (fun s hs => hcongr s hs) (hcongr t ht)
  rwa [hclampId t ht] at h1


/-- The phase-space state of a particle solution solves the ODE `partField` on `[0,T]`. -/
theorem phaseOf_hasDerivWithinAt {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T : ℝ≥0} {Z : ℝ → Config N} (hZ : IsParticleSol I w z0 T Z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (phaseOf I N w Z) (partField I N w t (phaseOf I N w Z t))
      (Icc (0 : ℝ) T) t := by
  have hcontV : ∀ i, ContinuousOn (fun s => (Z s i).2) (Icc (0 : ℝ) T) := fun i =>
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hZ.continuousOn)
  have hcontF : ∀ i, ContinuousOn (fun s => force I N (Z s) i) (Icc (0 : ℝ) T) := fun i =>
    (continuous_apply i).comp_continuousOn
      ((force_contDiffOn I N).continuousOn.comp hZ.continuousOn
        (fun s hs => hZ.mem_collisionFree s hs))
  have hpos : ∀ i, ∀ s ∈ Icc (0 : ℝ) T,
      (phaseOf I N w Z s i).1 = (z0 i).1 + ∫ u in (0 : ℝ)..s, (Z u i).2 := fun i s hs => by
    simp only [phaseOf]
    exact hZ.position i s hs
  have hvel : ∀ i, ∀ s ∈ Icc (0 : ℝ) T,
      (phaseOf I N w Z s i).2 = (z0 i).2 + ∫ u in (0 : ℝ)..s, force I N (Z u) i := fun i s hs => by
    simp only [phaseOf]
    rw [hZ.velocity i s hs, add_sub_cancel_right]
  have hd1 : ∀ i, HasDerivWithinAt (fun s => (phaseOf I N w Z s i).1) ((Z t i).2)
      (Icc (0 : ℝ) T) t := fun i => by
    have hI := hasDerivWithinAt_integral_Icc (hcontV i) ht
    exact (hI.const_add (z0 i).1).congr (fun s hs => hpos i s hs) (hpos i t ht)
  have hd2 : ∀ i, HasDerivWithinAt (fun s => (phaseOf I N w Z s i).2) (force I N (Z t) i)
      (Icc (0 : ℝ) T) t := fun i => by
    have hI := hasDerivWithinAt_integral_Icc (hcontF i) ht
    exact (hI.const_add (z0 i).2).congr (fun s hs => hvel i s hs) (hvel i t ht)
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have hprod := (hd1 i).prodMk (hd2 i)
  have hf : force I N (phaseOf I N w Z t) i = force I N (Z t) i :=
    force_congr_pos (fun _ => rfl) i
  convert hprod using 1
  simp only [partField, phaseOf, sub_add_cancel, hf]

/-- Uniqueness of pathwise particle solutions on `[0,T]` (decision C6: uniqueness on `[0,T]`). Two
solutions with the same start agree on `[0,T]`: their phase-space states solve the same ODE
with a field Lipschitz on the compact set of their trajectories, which lies in `𝒪`. -/
theorem isParticleSol_unique (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T : ℝ≥0} {Z Z' : ℝ → Config N}
    (h : IsParticleSol I w z0 T Z) (h' : IsParticleSol I w z0 T Z') :
    ∀ t ∈ Set.Icc (0 : ℝ) T, Z t = Z' t := by
  have hScont : ContinuousOn (phaseOf I N w Z) (Icc (0 : ℝ) T) := fun t ht =>
    (phaseOf_hasDerivWithinAt h ht).continuousWithinAt
  have hS'cont : ContinuousOn (phaseOf I N w Z') (Icc (0 : ℝ) T) := fun t ht =>
    (phaseOf_hasDerivWithinAt h' ht).continuousWithinAt
  set Kc : Set (Config N) := phaseOf I N w Z '' Icc (0 : ℝ) T ∪ phaseOf I N w Z' '' Icc (0 : ℝ) T
    with hKcdef
  have hKc : IsCompact Kc :=
    (isCompact_Icc.image_of_continuousOn hScont).union (isCompact_Icc.image_of_continuousOn hS'cont)
  have hKsub : Kc ⊆ collisionFree I.geom N := by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · intro i j hij
      simpa [phaseOf] using h.mem_collisionFree t ht i j hij
    · intro i j hij
      simpa [phaseOf] using h'.mem_collisionFree t ht i j hij
  obtain ⟨M, hM⟩ := partField_lipschitzOn I N w hKc hKsub
  have ha : phaseOf I N w Z 0 = phaseOf I N w Z' 0 := by
    have e1 : Z 0 = z0 := h.start
    have e2 : Z' 0 = z0 := h'.start
    unfold phaseOf
    rw [e1, e2]
  have hnhds : ∀ t ∈ Ico (0 : ℝ) T, Icc (0 : ℝ) T ∈ 𝓝[Ici t] t := fun t ht =>
    mem_of_superset (Ico_mem_nhdsGE ht.2) fun x hx => ⟨le_trans ht.1 hx.1, hx.2.le⟩
  have hf' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (phaseOf I N w Z)
      (partField I N w t (phaseOf I N w Z t)) (Ici t) t := fun t ht =>
    (phaseOf_hasDerivWithinAt h ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht)
  have hg' : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (phaseOf I N w Z')
      (partField I N w t (phaseOf I N w Z' t)) (Ici t) t := fun t ht =>
    (phaseOf_hasDerivWithinAt h' ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hnhds t ht)
  have hv : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith M (partField I N w t) Kc :=
    fun t _ => hM t
  have hfs : ∀ t ∈ Ico (0 : ℝ) T, phaseOf I N w Z t ∈ Kc := fun t ht =>
    Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hgs : ∀ t ∈ Ico (0 : ℝ) T, phaseOf I N w Z' t ∈ Kc := fun t ht =>
    Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun t => partField I N w t)
    (s := fun _ => Kc) (K := M) (a := 0) (b := T) hv hScont hf' hfs hS'cont hg' hgs ha
  intro t ht
  funext i
  have hi := congrFun (huniq ht) i
  simp only [phaseOf, Prod.mk.injEq] at hi
  exact Prod.ext hi.1 (sub_left_inj.1 hi.2)

end VPFPChaos
