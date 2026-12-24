module
public import ThermalChaos.Infra.Flow.Assembly

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_pi_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f : α → ℝ)
    (hf : Measurable f) (N : ℕ) :
    Measure.pi (fun _ : Fin N => μ.withDensity (fun x => ENNReal.ofReal (f x))) =
      (Measure.pi (fun _ : Fin N => μ)).withDensity (fun x => ∏ i, ENNReal.ofReal (f (x i))) := by
  have hm : Measurable (fun z => ENNReal.ofReal (f z)) := ENNReal.measurable_ofReal.comp hf
  haveI : SigmaFinite (μ.withDensity (fun x=>ENNReal.ofReal (f x))) := inferInstance
  refine Measure.pi_eq fun s hs => ?_
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  have hind : (Set.univ.pi s).indicator (fun Z : Fin N→α => ∏ i, ENNReal.ofReal (f (Z i))) =
      fun Z => ∏ i, (s i).indicator (fun z => ENNReal.ofReal (f z)) (Z i) := by
    funext Z
    by_cases hZ : Z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hZ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (Set.mem_univ_pi.1 hZ i)]
    · rw [Set.indicator_of_notMem hZ]
      obtain ⟨i, hi⟩ : ∃ i, Z i ∉ s i := by
        by_contra hcon
        push Not at hcon
        exact hZ (Set.mem_univ_pi.2 hcon)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, CoulombCutoff.lintegral_fin_prod_pi (μ := fun _ : Fin N => μ)
    (fun _ => (s _).indicator (fun z => ENNReal.ofReal (f z)))
    (fun i => hm.indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i),withDensity_apply _ (hs i)]

theorem fe_accel_wrap (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (i : Fin N) :
    particleAcceleration g s Z i =
      particleAcceleration g s (liftConfig g (projectConfig g Z)) i := by
  cases g with
  | trap w => rfl
  | torus =>
    let k := fun j : Fin N=>wrapVec (Z j).1-(Z j).1
    have he : liftConfig .torus (projectConfig .torus Z)=fdShift k Z := by
      funext j
      change (wrapVec (Z j).1,(Z j).2)=((Z j).1+k j,(Z j).2)
      congr 1
      dsimp [k]
      abel
    rw [he]
    exact (fc_shift_invariant s Z k (fun j=>fc_wrap_shift (Z j).1) i).symm

end ThermalChaos.FlowProofs
