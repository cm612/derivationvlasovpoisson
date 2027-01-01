module

public import VPFPChaos.Tracking.F1.ScaledBasic
public import VPFPChaos.Infra.ODE.Measurability
public import VPFPChaos.Tracking.S1.NuZeroExists

/-!
# Block F1: a measurable canonical solution

For a positive diffusivity, the particle solution of the `1/N`-scaled interaction is unique.
The canonical representative `pathMap` of the solution is a.e. measurable as a function of
the initial configuration and the noises (`pathMap_aemeasurable_of`).  This file packages that
representative and proves that every solution of `trkF1_IsSolN` agrees with it on `[0,T]`
almost everywhere.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Evaluation of an element of the cemetery path space at a fixed time. -/
noncomputable def trkF1_pathVal {Tnn : ℝ≥0} (u : Icc (0 : ℝ) (Tnn : ℝ)) :
    CemPath Tnn → Phase :=
  Sum.elim (fun f : C(Icc (0 : ℝ) (Tnn : ℝ), Phase) => f u) (fun _ => 0)

/-- Measurability of `trkF1_pathVal`. -/
lemma trkF1_pathVal_measurable {Tnn : ℝ≥0} (u : Icc (0 : ℝ) (Tnn : ℝ)) :
    Measurable (trkF1_pathVal u) := by
  unfold trkF1_pathVal
  refine Measurable.sumElim ?_ measurable_const
  exact ContinuousMap.measurable_eval u

/-- The canonical measurable solution path evaluated at time `u`. -/
noncomputable def trkF1_Zcan (I : Interaction) {n : ℕ} (Tnn : ℝ≥0)
    (ω : Config n × Noise n) (u : Icc (0 : ℝ) (Tnn : ℝ)) : Config n :=
  fun i => trkF1_pathVal u (pathMap I Tnn ω.1 ω.2 i)

/-- Almost-everywhere measurability of each time slice of the canonical solution. -/
lemma trkF1_Zcan_aemeasurable {I : Interaction} {n : ℕ} {Tnn : ℝ≥0}
    (μ : Measure (Config n)) [IsProbabilityMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (u : Icc (0 : ℝ) (Tnn : ℝ)) :
    AEMeasurable (fun ω : Config n × Noise n => trkF1_Zcan I Tnn ω u)
      (μ.prod (Measure.pi fun _ : Fin n => W)) := by
  classical
  have hpath := pathMap_aemeasurable_of I Tnn μ W hW
  have hcoord : Measurable (fun Y : Fin n → CemPath Tnn =>
      fun i => trkF1_pathVal u (Y i)) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (trkF1_pathVal_measurable u).comp (measurable_pi_apply i)
  exact hcoord.comp_aemeasurable hpath

/-- Any solution of `trkF1_IsSolN` with zero initial noise agrees on `[0,T]` with the canonical
representative. -/
lemma trkF1_Zcan_eq_of_isSolN {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {ν : ℝ} (hν : 0 < ν) {Tnn : ℝ≥0} {z0 : Config n}
    {w : Noise n} {Z : ℝ → Config n}
    (hZ : trkF1_IsSolN N ν (Tnn : ℝ) z0 w Z)
    (hw0 : ∀ i, noiseAt (w i) 0 = 0) :
    ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (Tnn : ℝ)),
      Z t = trkF1_Zcan (trkF1_scaledI N n hN hn ν hν) Tnn (z0, w) ⟨t, ht⟩ := by
  intro t ht
  let I := trkF1_scaledI N n hN hn ν hν
  have hpart : IsParticleSol I w z0 Tnn Z :=
    (trkF1_isSolN_iff_isParticleSol N n hN hn ν hν Tnn z0 w Z hw0).mp hZ
  have hw0' : ∀ i, w i 0 = 0 := fun i => by simpa [noiseAt] using hw0 i
  have hlife : (Tnn : ℝ≥0∞) < lifetime I w z0 :=
    VPFPChaos.Tracking.S1.trkS1_lt_lifetime_of_isParticleSol hpart hw0'
  have hsol : IsParticleSol I w z0 Tnn (solOf I hlife) := solOf_spec I hlife
  have huniq : Z t = solOf I hlife t := isParticleSol_unique I hpart hsol t ht
  unfold trkF1_Zcan
  have hpath : pathMap I Tnn z0 w =
      fun i => Sum.inl ⟨fun s => solOf I hlife (s : ℝ) i,
        continuousOn_pi.mp hsol.continuousOn i |>.domRestrict⟩ := by
    unfold pathMap
    simp [hlife]
  rw [hpath]
  funext i
  unfold trkF1_pathVal
  change Z t i = solOf I hlife t i
  rw [huniq]

end VPFPChaos.Tracking.F1
