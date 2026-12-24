module
public import RepulsiveChaos.Step.Rest.OrderedRows
public import RepulsiveChaos.Step.Rest.CentredDifference

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Actual internal force difference on the retained rows. Cross-component
terms vanish in both arrays by physical separation and reference-contact
deletion, without assuming any additional path bound. -/
theorem small_pair_difference_sum (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i ∈ S,∑ j ∈ S, ∫ t in Icc s.a s.b, charge N*‖
        radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((physical s t i).1-(physical s t j).1)-
        radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4) ((refStep s back t i).1-(refStep s back t j).1)‖) ≤ C*logScale N^K*spacingD N := by
  obtain ⟨C,hC,K,N₀,hRP⟩ := relative_pair_comparison_assembly δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  refine ⟨2*C,by positivity,K,max N₀ 2,?_⟩
  intro N hN s hs hδs hσs S hS back
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let I := Icc s.a s.b
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let V (i j : Fin N) (t : ℝ) := charge N*‖F ((physical s t i).1-(physical s t j).1)-
      F ((refStep s back t i).1-(refStep s back t j).1)‖
  let w (e : EdgeLabel N) (t : ℝ) := charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
      F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖
  let H (i : Fin N) := (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)
  have ⟨hRP₁,hRP₂⟩ := hRP N ((le_max_left _ _).trans hN) s hs hδs hσs S hS.2.2.1 back (hS.2.2.2.1 back)
  have hF : F ∈ ({coreForce (coreRadius δ N) σ,F,nearForce χ δ σ N} : Set (Pos → Pos)) := by simp
  obtain ⟨hwI,hb⟩ := hRP₂ F hF
  change ∀ e ∈ internalEdges s S,IntegrableOn (w e) I at hwI
  change (∑ e ∈ internalEdges s S,∫ t in I,w e t) ≤ C*logScale N^K*spacingD N at hb
  have hpoint (i : Fin N) (hi : i ∈ S) (t : ℝ) (ht : t ∈ I) :
      (∑ j ∈ S,V i j t) ≤
      ∑ e ∈ H i,w e t := by
    let A (i j : Fin N) := charge N • (F ((physical s t i).1-(physical s t j).1)-
      F ((refStep s back t i).1-(refStep s back t j).1))
    have hodd (i j : Fin N) : A j i=-A i j := by
      unfold A F
      rw [show (physical s t j).1-(physical s t i).1=-((physical s t i).1-(physical s t j).1) by abel,
        show (refStep s back t j).1-(refStep s back t i).1=-((refStep s back t i).1-(refStep s back t j).1) by abel,
        small_radial_odd,small_radial_odd,neg_sub_neg,← neg_sub,smul_neg]
    have hzero (j : Fin N) (hne : ¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) : A i j=0 := by
      unfold A F
      rw [internal_row_support T pad Cdata cdata Cgeom Kgeom s hs χ hχ δ σ S hS back (physical s) (by simp) t ht i hi j hne,
        internal_row_support T pad Cdata cdata Cgeom Kgeom s hs χ hχ δ σ S hS back (refStep s back) (by simp) t ht i hi j hne,sub_self,smul_zero]
    have hh := ordered_incident_row s S hS.2.2.1.1 A hodd i hi hzero (by unfold A; simp [F,radialForce,coreForce])
    have hv (j : Fin N) : ‖A i j‖=V i j t := by unfold A V; rw [norm_smul,Real.norm_of_nonneg hq]
    simp_rw [hv] at hh
    refine hh.trans_eq ?_
    apply Finset.sum_congr rfl
    intro e _
    unfold A w
    rw [norm_smul,Real.norm_of_nonneg hq]
  have hcX : ContinuousOn (physical s) I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hbt,_⟩ := hsCopy
  have hcY : ContinuousOn (refStep s back) I := continuousOn_pi.mpr fun j => refStep_continuousOn s hd.pad_pos htr.1 ha hbt back j
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hFc : Continuous F := (near_radial_facts χ hχ (coreRadius δ N) σ (stepSide s.tuning N/4)
    hε hσ (by linarith)).1
  have hVI (i j : Fin N) : IntegrableOn (V i j) I := by
    have hx (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcX) k)
    have hy (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcY) k)
    exact (continuousOn_const.mul ((hFc.comp_continuousOn ((hx i).sub (hx j))).sub (hFc.comp_continuousOn ((hy i).sub (hy j)))).norm).integrableOn_compact isCompact_Icc
  have hrow (i : Fin N) (hi : i ∈ S) :
      (∑ j ∈ S,∫ t in I,V i j t) ≤ ∑ e ∈ H i,∫ t in I,w e t := by
    have hwI' (e : EdgeLabel N) (he : e ∈ H i) := hwI e (Finset.mem_filter.mp he).1
    rw [← integral_finsetSum _ hwI',← integral_finsetSum _ (fun j _ => hVI i j)]
    exact setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hVI i j)) (integrable_finsetSum _ hwI') measurableSet_Icc (hpoint i hi)
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,V i j t) ≤ _
  calc
    _ ≤ ∑ i ∈ S,∑ e ∈ H i,∫ t in I,w e t := Finset.sum_le_sum hrow
    _ = 2*(∑ e ∈ internalEdges s S,∫ t in I,w e t) := by unfold H; rw [incident_sum_twice]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq (by ring)

end RepulsiveChaos.StepRest
