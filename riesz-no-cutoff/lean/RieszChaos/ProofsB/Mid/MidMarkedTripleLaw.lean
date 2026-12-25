module
public import RieszChaos.ProofsB.Mid.MidN6TripleCoeff
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- The exact law of three distinct frozen marks for arbitrary
nonnegative measurable coefficients, including singular weights. -/
theorem mid_marked_triple_law {X I : Type} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} [IsProbabilityMeasure μ] (i j k : I)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (G : X×X×X→ℝ≥0∞) (hGm : Measurable G) :
    (∫⁻ y : I→X,G (y i,y j,y k) ∂(Measure.pi fun _ : I=>μ))=
      ∫⁻ q,G q ∂(μ.prod (μ.prod μ)) := by
  let p : Fin 3→I := ![i,j,k]
  have hinj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [p] at *
    all_goals first | exact (hij hab).elim | exact (hij hab.symm).elim | exact (hik hab).elim | exact (hik hab.symm).elim | exact (hjk hab).elim | exact (hjk hab.symm).elim
  have hmap := mid_map_finite_tuple (μ:=μ) hinj
  have hmap2 := be_map_triple (μ:=μ)
  have hpm : Measurable (fun y : I→X=>fun a : Fin 3=>y (p a)) :=
    measurable_pi_iff.mpr (fun a=>measurable_pi_apply (p a))
  have ht : Measurable (fun y : Fin 3→X=>(y 0,y 1,y 2)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  rw [←hmap2,lintegral_map hGm ht,←hmap]
  have hG3 : Measurable (fun a : Fin 3→X=>G (a 0,a 1,a 2)) := hGm.comp ht
  rw [lintegral_map hG3 hpm]
  rfl
end RieszChaos.ProofsB
