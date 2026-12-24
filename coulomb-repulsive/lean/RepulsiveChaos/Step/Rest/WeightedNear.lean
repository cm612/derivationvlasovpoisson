module
public import RepulsiveChaos.Step.Rest.OrderedRows
public import RepulsiveChaos.Step.Rest.InternalBudget
public import RepulsiveChaos.Step.Rest.RingDifference
public import RepulsiveChaos.Step.Rest.CentredDifference

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Absolute reference small-cutoff pair row, integrated and counted by
incident prices. Note that it is the sum of norms, not the norm of a sum. -/
theorem small_reference_abs_row (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ,0 < C ∧ ∃ N₀ : ℕ,∀ N ≥ N₀,∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool,∀ i ∈ S,
      (∑ j ∈ S,∫ t in Icc s.a s.b,charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
        ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        C*(∑ e ∈ (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i),edgeImpulse s back e) := by
  obtain ⟨C₀,hC₀,N₀,hsharp⟩ := reference_pair_dwell_sharp δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  refine ⟨4*C₀,by positivity,max N₀ 2,?_⟩
  intro N hN s hs hδs hσs S hS back i hi
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let I := Icc s.a s.b
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let V (i j : Fin N) (t : ℝ) := charge N*‖F ((refStep s back t i).1-(refStep s back t j).1)‖
  let H := (internalEdges s S).filter (fun e => e.1=i ∨ e.2=i)
  let k (e : EdgeLabel N) (t : ℝ) := charge N/(edgeRho s back e t)^2
  have hpoint (t : ℝ) (ht : t ∈ I) : (∑ j ∈ S,V i j t) ≤ 4*(∑ e ∈ H,k e t) := by
    let A (i j : Fin N) := charge N • F ((refStep s back t i).1-(refStep s back t j).1)
    have hodd (i j : Fin N) : A j i=-A i j := by
      unfold A F
      rw [← neg_sub,small_radial_odd,smul_neg]
    have hdiag : A i i=0 := by unfold A F radialForce; simp [coreForce]
    have hzero (j : Fin N) (hne : ¬sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j) : A i j=0 := by
      unfold A F
      rw [internal_row_support T pad Cdata cdata Cgeom Kgeom s hs χ hχ δ σ S hS back (refStep s back) (by simp) t ht i hi j hne,smul_zero]
    have hh := ordered_incident_row s S hS.2.2.1.1 A hodd i hi hzero hdiag
    have heq (i j : Fin N) : ‖A i j‖=V i j t := by unfold A V; rw [norm_smul,Real.norm_of_nonneg hq]
    simp_rw [heq] at hh
    refine hh.trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    let y := (refStep s back t e.1).1-(refStep s back t e.2).1
    have hcore := core_force_close (coreRadius δ N) σ hε hσ (by linarith) y y (by simp; positivity)
    change charge N*‖F y‖ ≤ 4*k e t
    unfold F radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    have hh := (mul_le_mul_of_nonneg_right (hχ.range (‖y‖/(stepSide s.tuning N/4))).2 (norm_nonneg _)).trans (by simpa using hcore)
    exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold k edgeRho pairDist y; rw [hδs]; ring)
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
  have hcF : Continuous F := (near_radial_facts χ hχ (coreRadius δ N) σ (stepSide s.tuning N/4) hε hσ (by linarith)).1
  have hcV (j : Fin N) : IntegrableOn (V i j) I := by
    have hx (k : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back k)
    exact (continuousOn_const.mul (hcF.comp_continuousOn ((hx i).sub (hx j))).norm).integrableOn_compact isCompact_Icc
  have hkI (e : EdgeLabel N) (he : e ∈ H) : IntegrableOn (k e) I :=
    (hsharp N ((le_max_left _ _).trans hN) s hs hδs S hS.2.2.1 back e (Finset.mem_filter.mp he).1).1
  change (∑ j ∈ S,∫ t in I,V i j t) ≤ _
  rw [← integral_finsetSum _ (fun j _ => hcV j)]
  calc
    _ ≤ ∫ t in I,4*(∑ e ∈ H,k e t) := setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hcV j))
      ((integrable_finsetSum _ hkI).const_mul _) measurableSet_Icc hpoint
    _ = 4*(∑ e ∈ H,∫ t in I,k e t) := by rw [integral_const_mul,integral_finsetSum _ hkI]
    _ ≤ 4*(∑ e ∈ H,C₀*edgeImpulse s back e) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e he => (hsharp N ((le_max_left _ _).trans hN) s hs hδs S hS.2.2.1 back e (Finset.mem_filter.mp he).1).2) (by norm_num)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Weighted reference small-core term, requiring the square-error budget
established in CP8 (not present in the isolated CP9 blueprint). -/
theorem weighted_small_reference (δ σ T pad Cdata cdata Cgeom Cerr : ℝ) (Kgeom Kerr : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (herr : 0 ≤ Cerr) :
    ∃ C : ℝ,0 < C ∧ ∃ K N₀ : ℕ,∀ N ≥ N₀,∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i ∈ S,(maxStepError s back i)^2) ≤ Cerr*logScale N^Kerr*spacingD N →
      (∑ i ∈ S,∑ j ∈ S,(maxStepError s back i+maxStepError s back j)*
        (∫ t in Icc s.a s.b,charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖)) ≤ C*logScale N^K*spacingD N := by
  obtain ⟨C₁,hC₁,N₁,hrow⟩ := small_reference_abs_row δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₀,hC₀,N₂,hprice⟩ := edge_price_consequences δ T pad Cdata cdata Cgeom Kgeom hδ hδ' hgeom
  let K := Kerr+Kgeom+2
  refine ⟨C₁*(Cerr+2*Cgeom^2*C₀),by positivity,K,max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs hσs S hS back hsq
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let D := spacingD N
  let L := logScale N
  let d := maxStepError s back
  let I := Icc s.a s.b
  let E := internalEdges s S
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let V (i j : Fin N) := ∫ t in I,charge N*‖F ((refStep s back t i).1-(refStep s back t j).1)‖
  let H (i : Fin N) := E.filter (fun e => e.1=i ∨ e.2=i)
  let b := edgeImpulse s back
  let u := edgeSpeed s back
  let a (i : Fin N) := ∑ e ∈ H i,b e
  have hD : 0 < D := by unfold D spacingD; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN2
  have hLp : 0 < L := by linarith
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hb (e : EdgeLabel N) : 0 ≤ b e := edgeImpulse_nn s back e
  have hsymm (i j : Fin N) : V i j=V j i := by
    unfold V F
    apply integral_congr_ae
    filter_upwards with t
    rw [← neg_sub ((refStep s back t i).1),small_radial_odd,norm_neg]
  have hrow' (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S,V i j) ≤ C₁*a i :=
    hrow N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs hσs S hS back i hi
  have ha (i : Fin N) : 0 ≤ a i := Finset.sum_nonneg fun e _ => hb e
  have hu (e : EdgeLabel N) (he : e ∈ E) : 0 < u e :=
    (step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne).2.2.1
  have hu' (e : EdgeLabel N) (he : e ∈ E) : u e ≤ C₀*L :=
    (hprice N ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S hS.2.2.1 back (hS.2.2.2.1 back) e he).2.1
  have hP := hS.2.2.2.1 back
  have hP₀ : (∑ e ∈ E,(b e)^2/u e) ≤ Cgeom*L^Kgeom*D := by
    have hh : 0 ≤ ∑ e ∈ E,∑ f ∈ E.filter (fun f => f≠e ∧ edgesInSameComponent s e f),D*b e*b f/edgeRadius s back e :=
      Finset.sum_nonneg fun e he => Finset.sum_nonneg fun f hf => div_nonneg (mul_nonneg (mul_nonneg hD.le (hb e)) (hb f)) (edgeRadius_nn s back e)
    exact (le_add_of_nonneg_right hh).trans hP.1
  have hbsq : (∑ e ∈ E,(b e)^2) ≤ C₀*L*(Cgeom*L^Kgeom*D) := by
    calc
      _ ≤ ∑ e ∈ E,(C₀*L)*((b e)^2/u e) := Finset.sum_le_sum fun e he => by
        calc _ = u e*((b e)^2/u e) := by field_simp [(hu e he).ne']
             _ ≤ _ := mul_le_mul_of_nonneg_right (hu' e he) (div_nonneg (sq_nonneg _) (hu e he).le)
      _ = (C₀*L)*(∑ e ∈ E,(b e)^2/u e) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hP₀ (by positivity)
  have hc (i : Fin N) (hi : i ∈ S) : ((H i).card:ℝ) ≤ Cgeom*L := by
    have hh : ((H i).card:ℝ) ≤ (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ) := by
      exact_mod_cast (incident_card_le_component s S i).trans (Nat.le_add_right _ _)
    exact hh.trans (hS.2.2.1.2.2.1 i hi)
  have hasq : (∑ i ∈ S,(a i)^2) ≤ 2*Cgeom^2*C₀*L^(Kgeom+2)*D := by
    exact (incident_square_by_degree s S b (Cgeom*L) (by positivity) hc).trans
      ((mul_le_mul_of_nonneg_left hbsq (by positivity : 0 ≤ 2*(Cgeom*L))).trans_eq (by rw [pow_add]; ring))
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*V i j) ≤ C₁*(Cerr+2*Cgeom^2*C₀)*L^K*D
  rw [ordered_weighted_symm S d V hsymm]
  calc
    _ ≤ 2*(∑ i ∈ S,d i*(C₁*a i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow' i hi) (hd i)) (by norm_num)
    _ = C₁*(∑ i ∈ S,2*d i*a i) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C₁*(∑ i ∈ S,((d i)^2+(a i)^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (d i-a i)]) hC₁.le
    _ ≤ C₁*(Cerr*L^Kerr*D+2*Cgeom^2*C₀*L^(Kgeom+2)*D) := by
      rw [Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hsq hasq) hC₁.le
    _ ≤ C₁*(Cerr*L^K*D+2*Cgeom^2*C₀*L^K*D) := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [K]; omega)) herr) hD.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [K]; omega)) (by positivity)) hD.le)) hC₁.le
    _ = _ := by ring

end RepulsiveChaos.StepRest
