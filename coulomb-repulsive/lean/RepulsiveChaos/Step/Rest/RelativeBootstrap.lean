module
public import RepulsiveChaos.Step.Rest.BootstrapPrefix
public import RepulsiveChaos.Step.Rest.BootstrapAlgebra
public import RepulsiveChaos.Step.Rest.Barrier
public import RepulsiveChaos.Step.Rest.ForceDifference

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- RP6: use the actual relative Duhamel estimate and the finite-edge
barrier, then use the attained maxima in Step.Prices. -/
theorem relative_bootstrap (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      ∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e) := by
  obtain ⟨C,hC,K,N₁,hprefix⟩ := prefix_relative_bound δ σ T pad Cdata cdata Cgeom Kgeom hδ hδ' hσ hσ' hgeom
  obtain ⟨N₂,hsmall⟩ := bootstrap_rhs_small δ T pad Cdata cdata Cgeom C Kgeom K hδ hδ' hgeom hC
  refine ⟨C,hC,K,max N₁ N₂,?_⟩
  intro N hN s hs hδs hσs S hS back hP
  let f (e : EdgeLabel N) (t : ℝ) := ‖relPosError s back e t‖/edgeRho s back e t
  have hab := hs.2.2.2.2.2.2.2.2.2.2.1.1
  have hlaunch : stepLaunch s back=s.a ∨ stepLaunch s back=s.b := by unfold stepLaunch; split_ifs <;> simp
  have hcont (e : EdgeLabel N) (he : e ∈ internalEdges s S) : ContinuousOn (f e) (Icc s.a s.b) := by
    have hN := hs.1
    have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hε : 0 < coreRadius s.δ N := by unfold coreRadius; positivity
    have hnum : ContinuousOn (relPosError s back e) (Icc s.a s.b) :=
      fun t ht => (step_rel_deriv T pad Cdata cdata s hs back e t ht).1.continuousAt.continuousWithinAt
    have hsCopy := hs
    obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
    have hi (i : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back i)
    have hden : ContinuousOn (edgeRho s back e) (Icc s.a s.b) := by
      unfold edgeRho pairDist
      exact (continuousOn_const : ContinuousOn (fun _ : ℝ => coreRadius s.δ N) (Icc s.a s.b)).sup' ((hi e.1).sub (hi e.2)).norm
    exact hnum.norm.div hden (fun t _ => (hε.trans_le (le_max_left _ _)).ne')
  have hstart (e : EdgeLabel N) (he : e ∈ internalEdges s S) : f e (stepLaunch s back)=0 := by
    unfold f relPosError
    rw [refStep_self T pad Cdata cdata s hs back e.1,refStep_self T pad Cdata cdata s hs back e.2,sub_self,norm_zero,zero_div]
  have hstep (t : ℝ) (ht : t ∈ Icc s.a s.b) (htp : ∀ v ∈ uIcc (stepLaunch s back) t,∀ e ∈ internalEdges s S,f e v ≤ 1/2)
      (e : EdgeLabel N) (he : e ∈ internalEdges s S) :
      f e t ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e) :=
    hprefix N ((le_max_left _ _).trans hN) s hs hδs hσs S hS back t ht htp e he
  have hbar := finite_prefix_barrier (internalEdges s S) s.a s.b (stepLaunch s back) hab hlaunch f hcont hstart
    (fun t ht hp e he => (hstep t ht hp e he).trans
      (hsmall N ((le_max_right _ _).trans hN) s hs hδs S hS back hP e he))
  intro e he
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  obtain ⟨t,ht,heq⟩ := hExt.2.2.2.1.1
  change f e t=relativeError s back e at heq
  rw [← heq]
  refine ⟨hbar t ht e he,hstep t ht (fun v hv j hj => (hbar v ?_ j hj).le) e he⟩
  have hl := launch_mem_step T pad Cdata cdata s hs back
  exact ⟨(le_min hl.1 ht.1).trans hv.1,hv.2.trans (max_le hl.2 ht.2)⟩

/-- RP7, exactly the blueprint statement, from the sharper conditional
integrated estimate and the proved simultaneous bootstrap. -/
theorem edge_force_difference (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom → ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
        nearForce χ δ σ N} : Set (Pos → Pos)),
    ∀ e ∈ internalEdges s S,
      IntegrableOn (fun t => charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) (Icc s.a s.b) volume ∧
      (∫ t in Icc s.a s.b, charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
        F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
        C*logScale N^K*edgeImpulse s back e*
          (relativeError s back e+(spacingD N)^3/edgeRadius s back e) := by
  obtain ⟨_,_,_,N₁,hboot⟩ := relative_bootstrap δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C,hC,N₂,hint⟩ := edge_force_difference_of_relative δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  refine ⟨C,hC,1,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs hσs S hS back hP F hF e he
  have hsmall := (hboot N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back hP e he).1
  obtain ⟨hi,hb⟩ := hint N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back hP F hF e he hsmall.le
  refine ⟨hi,hb.trans ?_⟩
  rw [pow_one]
  have hLp := step_logScale_one_le ((le_max_right _ _).trans hN)
  have hbi := edgeImpulse_nn s back e
  have hri := edgeRadius_nn s back e
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C*logScale N*edgeImpulse s back e)
  exact le_add_of_nonneg_right (div_nonneg (by unfold spacingD; positivity) hri)

end RepulsiveChaos.StepRest
