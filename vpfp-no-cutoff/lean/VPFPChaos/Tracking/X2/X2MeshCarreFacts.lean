module

public import VPFPChaos.Tracking.X2.X2MeshPathFacts
public import VPFPChaos.Tracking.X2.MartingaleGrad
public import VPFPChaos.Tracking.X2.PathContinuity

/-!
# X2: measurability and local continuity of the carré-du-champ densities

This module uses the closed forms of the velocity gradients from
`MartingaleGrad.lean` to prove that `trkX2_carreH` and `trkX2_carreE` are
Borel measurable and continuous at every collision-free configuration, and that
the clamped canonical path is jointly measurable in time and sample.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S1 CoulombCutoff
  MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal


/-- Continuity at a point of a finite sum of functions continuous at that point. -/
private lemma trkX2_continuousAt_finset_sum {α E ι : Type*} [TopologicalSpace α]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → α → E} {x : α}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i s hi ih =>
      have hfun : (fun y => ∑ j ∈ insert i s, f j y) =
          fun y => f i y + ∑ j ∈ s, f j y := by
        funext y
        rw [Finset.sum_insert hi]
      rw [hfun]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Closed form of `trkX2_carreH` as a finite sum of rational terms. -/
lemma trkX2_carreH_eq_sum (N : ℕ) (J : Finset (Fin N)) (z : Config N) :
    trkX2_carreH N J z =
      ∑ i : Fin N, if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0 := by
  unfold trkX2_carreH
  exact Finset.sum_congr rfl fun i _ => trkX2_slice_H_gradient_norm_sq N J z i

/-- Closed form of `trkX2_carreE` as a finite sum of rational terms. -/
lemma trkX2_carreE_eq_sum {N : ℕ} (hN : 0 < N) (z : Config N) :
    trkX2_carreE N z =
      ∑ i : Fin N, ‖(z i).2‖ ^ 2 / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
  unfold trkX2_carreE
  exact Finset.sum_congr rfl fun i _ => trkX2_slice_energy_gradient_norm_sq hN z i

/-- `trkX2_H` is Borel measurable. -/
lemma trkX2_measurable_H (N : ℕ) (J : Finset (Fin N)) :
    Measurable (trkX2_H N J) := by
  unfold trkX2_H
  fun_prop

/-- `trkX2_energyR` is Borel measurable. -/
lemma trkX2_measurable_energyR (N : ℕ) :
    Measurable (trkX2_energyR N) := by
  unfold trkX2_energyR
  fun_prop

/-- `trkX2_carreH` is Borel measurable. -/
lemma trkX2_measurable_carreH (N : ℕ) (J : Finset (Fin N)) :
    Measurable (trkX2_carreH N J) := by
  have hEq : trkX2_carreH N J = fun z : Config N =>
      ∑ i : Fin N, if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0 := by
    funext z
    exact trkX2_carreH_eq_sum N J z
  rw [hEq]
  have hH := trkX2_measurable_H N J
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hi : i ∈ J
  · simp only [hi, ite_true]
    exact ((by fun_prop : Measurable fun z : Config N => ‖(z i).2‖ ^ 2)).div hH
  · simp only [hi, ite_false]
    exact measurable_const

/-- `trkX2_carreE` is Borel measurable. -/
lemma trkX2_measurable_carreE {N : ℕ} (hN : 0 < N) :
    Measurable (trkX2_carreE N) := by
  have hEq : trkX2_carreE N = fun z : Config N =>
      ∑ i : Fin N, ‖(z i).2‖ ^ 2 / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
    funext z
    exact trkX2_carreE_eq_sum hN z
  rw [hEq]
  have hE := trkX2_measurable_energyR N
  refine Finset.measurable_sum _ fun i _ => ?_
  have hvel : Measurable fun z : Config N => ‖(z i).2‖ ^ 2 := by fun_prop
  have hden : Measurable fun z : Config N =>
      (N : ℝ) ^ 2 * (1 + trkX2_energyR N z) :=
    measurable_const.mul (measurable_const.add hE)
  exact hvel.div hden

/-- `trkX2_carreH` is continuous at every collision-free configuration. -/
lemma trkX2_carreH_continuousAt (N : ℕ) (J : Finset (Fin N)) {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContinuousAt (trkX2_carreH N J) z0 := by
  have hHcont : ContinuousAt (fun z : Config N => trkX2_H N J z) z0 :=
    (trkX2_H_contDiffAt J hno).continuousAt
  have hHne : trkX2_H N J z0 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (trkX2_one_le_H N J z0))
  have hEq : trkX2_carreH N J = fun z : Config N =>
      ∑ i : Fin N, if i ∈ J then ‖(z i).2‖ ^ 2 / trkX2_H N J z else 0 := by
    funext z
    exact trkX2_carreH_eq_sum N J z
  rw [hEq]
  refine trkX2_continuousAt_finset_sum _ fun i _ => ?_
  by_cases hi : i ∈ J
  · simp only [hi, ite_true]
    have hvel : ContinuousAt (fun z : Config N => ‖(z i).2‖ ^ 2) z0 := by
      have hcont : Continuous fun z : Config N => ‖(z i).2‖ ^ 2 :=
        (((continuous_snd.comp (continuous_apply i)).norm).pow 2)
      exact hcont.continuousAt
    exact hvel.div hHcont hHne
  · simp only [hi, ite_false]
    exact continuousAt_const

/-- `trkX2_carreE` is continuous at every collision-free configuration. -/
lemma trkX2_carreE_continuousAt {N : ℕ} (hN : 0 < N) {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContinuousAt (trkX2_carreE N) z0 := by
  have hEcont : ContinuousAt (fun z : Config N => 1 + trkX2_energyR N z) z0 :=
    continuousAt_const.add (trkX2_energyR_contDiffAt hno).continuousAt
  have hEne : (N : ℝ) ^ 2 * (1 + trkX2_energyR N z0) ≠ 0 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hEpos : 0 < 1 + trkX2_energyR N z0 := by
      have h0 := trkX2_energyR_nonneg N z0
      linarith
    positivity
  have hEq : trkX2_carreE N = fun z : Config N =>
      ∑ i : Fin N, ‖(z i).2‖ ^ 2 / ((N : ℝ) ^ 2 * (1 + trkX2_energyR N z)) := by
    funext z
    exact trkX2_carreE_eq_sum hN z
  rw [hEq]
  refine trkX2_continuousAt_finset_sum _ fun i _ => ?_
  have hvel : ContinuousAt (fun z : Config N => ‖(z i).2‖ ^ 2) z0 := by
    have hcont : Continuous fun z : Config N => ‖(z i).2‖ ^ 2 :=
      (((continuous_snd.comp (continuous_apply i)).norm).pow 2)
    exact hcont.continuousAt
  refine hvel.div ?_ hEne
  exact continuousAt_const.mul hEcont

/-- The clamped canonical path is jointly measurable in time and sample. -/
lemma trkX2_canZ_joint_measurable {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)] {N : ℕ} :
    Measurable fun q : ℝ × (Config N × Noise N) =>
      trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener q.2 (max 0 (min q.1 T)) := by
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  have hclamp_mem : ∀ u : ℝ, max 0 (min u T) ∈ Icc (0 : ℝ) T := by
    intro u
    constructor
    · exact le_max_left _ _
    · exact max_le hT.le (min_le_right _ _)
  have hcont : ∀ p : Config N × Noise N, Continuous fun u : ℝ =>
      trkX2_canZ I T hT μ hμ W hData.wiener p (max 0 (min u T)) := by
    intro p
    have hc := trkX2_canZ_continuous I T hT μ hμ W hData.wiener p
    have hclamp_cont : Continuous fun u : ℝ => max 0 (min u T) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hcomp := hc.comp_continuous hclamp_cont hclamp_mem
    simpa [Function.comp_def] using hcomp
  have hmeas : ∀ u : ℝ, Measurable fun p : Config N × Noise N =>
      trkX2_canZ I T hT μ hμ W hData.wiener p (max 0 (min u T)) := by
    intro u
    exact trkX2_canZ_measurable I T hT μ hμ W hData.wiener (hclamp_mem u)
  have h := Dynkin.joint_of_cont (U := Config N) (N := N)
    (F := fun u p => trkX2_canZ I T hT μ hμ W hData.wiener p (max 0 (min u T)))
    hcont hmeas
  simpa [I, μ, hμ] using h

/-- Gluing lemma: a function which almost everywhere equals a measurable function on
each set of an increasing almost-everywhere cover is almost-everywhere strongly
measurable. -/
lemma trkX2_aestronglyMeasurable_of_good_cover {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {F : ℕ → Ω → ℝ} {Ev : ℕ → Set Ω}
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hEv : ∀ n, MeasurableSet (Ev n))
    (hcover : ∀ᵐ ω ∂P, ∃ n0, ∀ n ≥ n0, ω ∈ Ev n)
    (heq : ∀ n, ∀ᵐ ω ∂P, ω ∈ Ev n → X ω = F n ω) :
    AEStronglyMeasurable X P := by
  let G : ℕ → Ω → ℝ := fun n => (Ev n).indicator (F n)
  have hG : ∀ n, AEStronglyMeasurable (G n) P := fun n =>
    (hF n).indicator (hEv n)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (X ω)) := by
    filter_upwards [hcover, ae_all_iff.mpr heq] with ω hcov hall
    obtain ⟨n0, hn0⟩ := hcov
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hmem := hn0 n hn
    have hEq := hall n hmem
    change X ω = (Ev n).indicator (F n) ω
    rw [Set.indicator_of_mem hmem, hEq]
  exact aestronglyMeasurable_of_tendsto_ae atTop hG hlim

/-- The time integral of a measurable function of the canonical path is strongly
measurable as a function of the sample. -/
lemma trkX2_carre_interval_aestronglyMeasurable {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)] {N : ℕ}
    {carre : Config N → ℝ} (hcarre_meas : Measurable carre)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    StronglyMeasurable fun p : Config N × Noise N =>
      ∫ u in s..t, carre (trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener p (Real.toNNReal u)) := by
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  have hjoint : Measurable fun q : (Config N × Noise N) × ℝ =>
      carre (trkX2_canZ I T hT μ hμ W hData.wiener q.1 (max 0 (min q.2 T))) := by
    have h1 := trkX2_canZ_joint_measurable (T := T) (C0 := C0) (m := m) (κ := κ)
      (ν := ν) hT hν (fIn := fIn) (W := W) (E := E) (γ := γ) hData (N := N)
    have h2 : Measurable fun q : (Config N × Noise N) × ℝ =>
        (max 0 (min q.2 T), q.1) := by
      refine Measurable.prodMk ?_ measurable_fst
      exact (continuous_const.max (continuous_snd.min continuous_const)).measurable
    have h3 : Measurable fun q : (Config N × Noise N) × ℝ =>
        ((q.2, q.1) : ℝ × (Config N × Noise N)) := by
      refine Measurable.prodMk measurable_snd measurable_fst
    have h4 : Measurable fun q : (Config N × Noise N) × ℝ =>
        trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener q.1 (max 0 (min q.2 T)) := by
      have hcomp := h1.comp h3
      have heqfun : (fun q : (Config N × Noise N) × ℝ =>
          trkX2_canZ (wholeI ν hν) T hT
            (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
            hData.wiener q.1 (max 0 (min q.2 T))) =
          (fun q : ℝ × (Config N × Noise N) =>
            trkX2_canZ (wholeI ν hν) T hT
              (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
              hData.wiener q.2 (max 0 (min q.1 T))) ∘
            (fun q : (Config N × Noise N) × ℝ => (q.2, q.1)) := by
        funext q
        rfl
      rw [heqfun]
      exact hcomp
    exact hcarre_meas.comp h4
  have hSM : StronglyMeasurable fun q : (Config N × Noise N) × ℝ =>
      carre (trkX2_canZ I T hT μ hμ W hData.wiener q.1 (max 0 (min q.2 T))) :=
    hjoint.stronglyMeasurable
  have hIntSM : StronglyMeasurable fun p : Config N × Noise N =>
      ∫ u : ℝ, carre (trkX2_canZ I T hT μ hμ W hData.wiener p (max 0 (min u T)))
        ∂(volume.restrict (Set.Ioc s t)) := by
    have h := hSM.integral_prod_right' (ν := volume.restrict (Set.Ioc s t))
    simpa using h
  have hEq : (fun p : Config N × Noise N =>
      ∫ u : ℝ, carre (trkX2_canZ I T hT μ hμ W hData.wiener p (max 0 (min u T)))
        ∂(volume.restrict (Set.Ioc s t))) =
      fun p : Config N × Noise N =>
        ∫ u in s..t, carre (trkX2_canZ I T hT μ hμ W hData.wiener p (Real.toNNReal u)) := by
    funext p
    rw [intervalIntegral.integral_of_le hst]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu.1.le
    have huT : u ≤ T := le_trans hu.2 htT
    have hclamp : max 0 (min u T) = u := by
      rw [min_eq_left huT, max_eq_right hu0]
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu0
    rw [hclamp, hcoe]
  rw [← hEq]
  simpa [I, μ, hμ] using hIntSM

end VPFPChaos.Tracking.X2
