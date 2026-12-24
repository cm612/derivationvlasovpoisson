module
public import RepulsiveChaos.Step.Rest.InternalRows
public import RepulsiveChaos.Step.Rest.BootstrapForceBound
public import RepulsiveChaos.Step.Rest.WeightedDwell
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- A retained label has no more incident internal edges than labels in
its own component. -/
theorem incident_card_le_component {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (i : Fin N) :
    ((internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)).card ≤
      (componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).card := by
  let H := (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)
  let other (e : EdgeLabel N) := if e.1=i then e.2 else e.1
  have hsorted (e : EdgeLabel N) (he : e ∈ H) : sortedEdge i (other e)=e := by
    have ⟨hm,hi⟩ := Finset.mem_filter.mp he
    have h := (internalEdges_mem s S hm).2.2.1
    rcases hi with h₁|h₂
    · unfold other sortedEdge
      rw [if_pos h₁,if_pos (h₁ ▸ h)]
      exact Prod.ext h₁.symm rfl
    · have hh : e.1 ≠ i := by rw [← h₂]; exact h.ne
      unfold other sortedEdge
      rw [if_neg hh,if_neg (by rw [← h₂]; exact not_lt_of_ge h.le)]
      exact Prod.ext rfl h₂.symm
  have hinj : Set.InjOn other (H : Set (EdgeLabel N)) := by
    intro e he f hf h
    rw [← hsorted e he,← hsorted f hf,h]
  have hsub : H.image other ⊆ componentLabels (physical s) s.a s.b (stepSide s.tuning N) i := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    have ⟨hm,hi⟩ := Finset.mem_filter.mp he
    have hcomp := (internalEdges_mem s S hm).2.2.2
    unfold componentLabels other
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    split_ifs with h
    · rwa [← h]
    · have h₂ : e.2=i := hi.resolve_left h
      rw [← h₂]
      exact (sameComponent_equiv _ _ _ _).symm hcomp
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- L² incidence bound from finite degree and square budget. -/
theorem incident_square_by_degree {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (w : EdgeLabel N → ℝ)
    (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i ∈ S,(((internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)).card:ℝ) ≤ M) :
    (∑ i ∈ S,(∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),w e)^2) ≤
      2*M*(∑ e ∈ internalEdges s S,(w e)^2) := by
  let H (i : Fin N) := (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)
  change (∑ i ∈ S,(∑ e ∈ H i,w e)^2) ≤ _
  calc
    _ ≤ ∑ i ∈ S,((H i).card:ℝ)*(∑ e ∈ H i,(w e)^2) :=
      Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq
    _ ≤ ∑ i ∈ S,M*(∑ e ∈ H i,(w e)^2) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold H
      rw [incident_sum_twice]
      ring

/-- Under the proved RP6 bootstrap, each incident physical cutoff force
has time integral ≤ 4 Csharp times its impulse price. -/
theorem internal_physical_rows_bound (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool, ∀ i ∈ S,
      (∫ t in Icc s.a s.b, ‖smallInternalRow χ δ σ s (physical s) t i‖) ≤
        C*(∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),edgeImpulse s back e) := by
  obtain ⟨C₀,hC₀,N₀,hDwell⟩ := reference_pair_dwell_sharp δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  obtain ⟨_,_,_,N₁,hboot⟩ := relative_bootstrap δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  refine ⟨4*C₀,by positivity,max (max N₀ N₁) 2,?_⟩
  intro N hN s hs hδs hσs S hS back i hi
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let H := (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)
  let I := Icc s.a s.b
  let k (e : EdgeLabel N) (t : ℝ) := charge N/(edgeRho s back e t)^2
  have hboot' := hboot N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS.2.2.1 back (hS.2.2.2.1 back)
  have hρ (e : EdgeLabel N) (t : ℝ) : 0 < edgeRho s back e t := by unfold edgeRho; rw [hδs]; exact hε.trans_le (le_max_left _ _)
  have hpoint (t : ℝ) (ht : t ∈ I) : ‖smallInternalRow χ δ σ s (physical s) t i‖ ≤
      4*(∑ e ∈ H,k e t) := by
    let A (i j : Fin N) := charge N • radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t i).1-(physical s t j).1)
    have hodd (i j : Fin N) : A j i = -A i j := by
      unfold A
      rw [← neg_sub,small_radial_odd,smul_neg]
    have hzero (j : Fin N) (hne : ¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) : A i j=0 := by
      unfold A
      rw [internal_row_support T pad Cdata cdata Cgeom Kgeom s hs χ hχ δ σ S hS back (physical s) (by simp) t ht i hi j hne,smul_zero]
    have hh := incident_row_norm s S hS.2.2.1.1 A hodd i hi hzero
    change ‖smallInternalRow χ δ σ s (physical s) t i‖ ≤ ∑ e ∈ H,‖A e.1 e.2‖ at hh
    refine hh.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    have he' := (Finset.mem_filter.mp he).1
    have hExt := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he').2.2.1.ne
    have hr : ‖relPosError s back e t‖/edgeRho s back e t ≤ relativeError s back e := hExt.2.2.2.1.2 ⟨t,ht,rfl⟩
    have hsmall := (div_le_iff₀ (hρ e t)).mp (hr.trans (hboot' e he').1.le)
    have hcore := core_force_close (coreRadius δ N) σ hε hσ (by linarith)
      ((physical s t e.1).1-(physical s t e.2).1) ((refStep s back t e.1).1-(refStep s back t e.2).1)
      (by have h := hsmall; unfold relPosError edgeRho pairDist at h; rw [hδs] at h; exact h.trans_eq (by ring))
    unfold A radialForce
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hq,Real.norm_of_nonneg (hχ.range _).1]
    have hcut := (mul_le_mul_of_nonneg_right (hχ.range (‖(physical s t e.1).1-(physical s t e.2).1‖/(stepSide s.tuning N/4))).2
      (norm_nonneg (coreForce (coreRadius δ N) σ ((physical s t e.1).1-(physical s t e.2).1)))).trans (by simpa using hcore)
    exact (mul_le_mul_of_nonneg_left hcut hq).trans_eq (by unfold k edgeRho pairDist; rw [hδs]; ring)
  have hkc (e : EdgeLabel N) (he : e ∈ H) : IntegrableOn (k e) I :=
    (hDwell N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS.2.2.1 back e (Finset.mem_filter.mp he).1).1
  have hsumI : IntegrableOn (fun t => ∑ e ∈ H,k e t) I := integrable_finsetSum _ hkc
  have hc : ContinuousOn (physical s) I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hIc := smallInternalRow_continuousOn T pad Cdata cdata s hs χ hχ (physical s) hc i
  rw [hδs,hσs] at hIc
  have hIi : IntegrableOn (fun t => ‖smallInternalRow χ δ σ s (physical s) t i‖) I :=
    hIc.norm.integrableOn_compact isCompact_Icc
  change (∫ t in I,‖smallInternalRow χ δ σ s (physical s) t i‖) ≤ _
  calc
    _ ≤ ∫ t in I,4*(∑ e ∈ H,k e t) := setIntegral_mono_on hIi (hsumI.const_mul _) measurableSet_Icc hpoint
    _ = 4*(∑ e ∈ H,∫ t in I,k e t) := by rw [integral_const_mul,integral_finsetSum _ hkc]
    _ ≤ 4*(∑ e ∈ H,C₀*edgeImpulse s back e) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e he => (hDwell N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS.2.2.1 back e (Finset.mem_filter.mp he).1).2) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

end RepulsiveChaos.StepRest
