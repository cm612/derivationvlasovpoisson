module
public import RepulsiveChaos.Step.Rest.SmallDifference
public import RepulsiveChaos.Step.Rest.WeightedNear

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Near force split into its small internal cutoff and the exterior ring. -/
theorem near_eq_small_add_ring (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (side : ℝ) (x : Pos) :
    nearForce χ δ σ N x =
      radialForce χ (coreForce (coreRadius δ N) σ) (side/4) x+
        ringKernel χ (coreRadius δ N) σ (radiusR δ N) side x := by
  unfold nearForce ringKernel
  abel

/-- CP9 force difference budget across ALL retained pairs (ordered sum).
It combines RP9 on internal edges and the ring secant estimate. -/
theorem near_difference_sum (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ,0 < C ∧ ∃ K N₀ : ℕ,∀ N ≥ N₀,∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i,maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/spacingD N →
      (∑ i ∈ S,∑ j ∈ S,∫ t in Icc s.a s.b,charge N*‖
        nearForce χ δ σ N ((physical s t i).1-(physical s t j).1)-
        nearForce χ δ σ N ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        C*logScale N^K*spacingD N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hsmall⟩ := small_pair_difference_sum δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  obtain ⟨C₂,hC₂,hring⟩ := ring_difference_sum δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom
  let K := max K₁ (2*Kgeom)
  refine ⟨C₁+C₂,by positivity,K,max N₁ 2,?_⟩
  intro N hN s hs hδs hσs S hS back hsum
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let I := Icc s.a s.b
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let G := ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N)
  let V (B : Pos → Pos) (i j : Fin N) (t : ℝ) := charge N*‖B ((physical s t i).1-(physical s t j).1)-
      B ((refStep s back t i).1-(refStep s back t j).1)‖
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd,htr,_,ha,hb,_⟩ := hsCopy
  have hcF : Continuous F := (near_radial_facts χ hχ (coreRadius δ N) σ _ hε hσ (by linarith)).1
  have hcG : Continuous G := ringKernel_continuous χ hχ (coreRadius δ N) σ _ _ hε hσ (by linarith)
  have hcX : ContinuousOn (physical s) I := (particleFlow_cont_all s.δ s.σ s.initial).continuousOn
  have hcB (B : Pos → Pos) (hB : Continuous B) (i j : Fin N) : IntegrableOn (V B i j) I := by
    have hx (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hcX) k)
    have hy (k : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hd.pad_pos htr.1 ha hb back k)
    exact (continuousOn_const.mul ((hB.comp_continuousOn ((hx i).sub (hx j))).sub (hB.comp_continuousOn ((hy i).sub (hy j)))).norm).integrableOn_compact isCompact_Icc
  have hterm (i j : Fin N) : (∫ t in I,V (nearForce χ δ σ N) i j t) ≤
      (∫ t in I,V F i j t)+(∫ t in I,V G i j t) := by
    have hpt (t : ℝ) : V (nearForce χ δ σ N) i j t ≤ V F i j t+V G i j t := by
      unfold V
      simp_rw [near_eq_small_add_ring χ δ σ N (stepSide s.tuning N)]
      change charge N*‖F _+G _-(F _+G _)‖ ≤ _
      rw [show F ((physical s t i).1-(physical s t j).1)+G ((physical s t i).1-(physical s t j).1)-
        (F ((refStep s back t i).1-(refStep s back t j).1)+G ((refStep s back t i).1-(refStep s back t j).1)) =
        (F ((physical s t i).1-(physical s t j).1)-F ((refStep s back t i).1-(refStep s back t j).1))+
        (G ((physical s t i).1-(physical s t j).1)-G ((refStep s back t i).1-(refStep s back t j).1)) by abel]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hq).trans_eq (by ring)
    rw [← integral_add (hcB F hcF i j) (hcB G hcG i j)]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => mul_nonneg hq (norm_nonneg _))
      ((hcB F hcF i j).add (hcB G hcG i j)) (Filter.Eventually.of_forall hpt)
  have hsmall' := hsmall N ((le_max_left _ _).trans hN) s hs hδs hσs S hS back
  have hring' := hring N hN2 s hs hδs hσs S hS.2.2.1 back hsum
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,V F i j t) ≤ _ at hsmall'
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,V G i j t) ≤ _ at hring'
  change (∑ i ∈ S,∑ j ∈ S,∫ t in I,V (nearForce χ δ σ N) i j t) ≤ _
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ S,((∫ t in I,V F i j t)+(∫ t in I,V G i j t)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (∑ i ∈ S,∑ j ∈ S,∫ t in I,V F i j t)+(∑ i ∈ S,∑ j ∈ S,∫ t in I,V G i j t) := by simp_rw [Finset.sum_add_distrib]
    _ ≤ C₁*logScale N^K₁*spacingD N+C₂*logScale N^(2*Kgeom)*spacingD N := add_le_add hsmall' hring'
    _ ≤ _ := by
      have hL := step_logScale_one_le hN2
      have h₁ : C₁*logScale N^K₁*spacingD N ≤ C₁*logScale N^K*spacingD N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left K₁ (2*Kgeom))) hC₁.le) (by unfold spacingD; positivity)
      have h₂ : C₂*logScale N^(2*Kgeom)*spacingD N ≤ C₂*logScale N^K*spacingD N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right K₁ (2*Kgeom))) hC₂.le) (by unfold spacingD; positivity)
      exact (add_le_add h₁ h₂).trans_eq (by unfold K; ring)

/-- Ring reference cost weighted by the endpoint errors. Here premise 3
is used on the retained reference row; symmetry gives the second endpoint. -/
theorem weighted_ring_reference (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom)
    {N : ℕ} (s : PhysicalStep N) (hs : s.Valid T pad Cdata cdata) (S : Finset (Fin N)) (back : Bool)
    (hsum : (∑ i,maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/spacingD N)
    (hrow : ∀ t ∈ Icc s.a s.b,∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤ Cgeom*logScale N^Kgeom*radiusR δ N) :
    (∑ i ∈ S,∑ j ∈ S,(maxStepError s back i+maxStepError s back j)*
      (∫ t in Icc s.a s.b,charge N*‖ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N)
          ((refStep s back t i).1-(refStep s back t j).1)‖)) ≤
        2*Cgeom^2*logScale N^(2*Kgeom)*radiusR δ N := by
  let D := spacingD N
  let L := logScale N
  let R := radiusR δ N
  let I := Icc s.a s.b
  let d := maxStepError s back
  let G := ringKernel χ (coreRadius δ N) σ R (stepSide s.tuning N)
  let v (i j : Fin N) (t : ℝ) := charge N*‖G ((refStep s back t i).1-(refStep s back t j).1)‖
  let V (i j : Fin N) := ∫ t in I,v i j t
  have hN := hs.1
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < D := by unfold D spacingD; positivity
  have hR : 0 < R := by unfold R radiusR; positivity
  have hL : 1 ≤ L := step_logScale_one_le hN
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hcG : Continuous G := ringKernel_continuous χ hχ _ σ R _ hε hσ (by linarith)
  have hsymm (i j : Fin N) : V i j=V j i := by
    unfold V v G
    apply integral_congr_ae
    filter_upwards with t
    rw [← neg_sub ((refStep s back t i).1),ringKernel_odd,norm_neg]
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hd',htr,_,ha,hb,_⟩ := hsCopy
  have hvI (i j : Fin N) : IntegrableOn (v i j) I := by
    have hy (k : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hd'.pad_pos htr.1 ha hb back k)
    exact (continuousOn_const.mul (hcG.comp_continuousOn ((hy i).sub (hy j))).norm).integrableOn_compact isCompact_Icc
  have hrow' (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S,V i j) ≤ D*(Cgeom*L^Kgeom*R) := by
    unfold V
    rw [← integral_finsetSum _ (fun j _ => hvI i j)]
    have he (t : ℝ) : (∑ j ∈ S,v i j t)=∑ j ∈ S.filter (fun j => j≠i),v i j t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j=i
      · subst j; unfold v G ringKernel radialForce; simp [coreForce]
      · simp [h]
    have hconstI : IntegrableOn (fun _ : ℝ => Cgeom*L^Kgeom*R) I := integrableOn_const (by simp [I])
    calc
      _ ≤ ∫ _ in I,Cgeom*L^Kgeom*R :=
        setIntegral_mono_on (integrable_finsetSum _ fun j _ => hvI i j) hconstI measurableSet_Icc (fun t ht => by rw [he]; exact hrow t ht i hi)
      _ = (s.b-s.a)*(Cgeom*L^Kgeom*R) := by rw [setIntegral_const,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hb.1),smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (step_length_le_spacing T pad Cdata cdata s hs) (by positivity)
  have hsumS : (∑ i ∈ S,d i) ≤ Cgeom*L^Kgeom/D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hd i).trans hsum
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*V i j) ≤ 2*Cgeom^2*L^(2*Kgeom)*R
  rw [ordered_weighted_symm S d V hsymm]
  calc
    _ ≤ 2*(∑ i ∈ S,d i*(D*(Cgeom*L^Kgeom*R))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow' i hi) (hd i)) (by norm_num)
    _ = 2*((∑ i ∈ S,d i)*(D*(Cgeom*L^Kgeom*R))) := by rw [Finset.sum_mul]
    _ ≤ 2*((Cgeom*L^Kgeom/D)*(D*(Cgeom*L^Kgeom*R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumS (by positivity)) (by norm_num)
    _ = _ := by rw [mul_comm (2:ℕ),pow_mul]; field_simp [hD.ne']

/-- Weighted complete near-reference row. The small part uses the CP8
square budget, and the ring uses the stated absolute row premise. -/
theorem weighted_near_reference (δ σ T pad Cdata cdata Cgeom Cerr : ℝ) (Kgeom Kerr : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) (herr : 0 ≤ Cerr) :
    ∃ C : ℝ,0 < C ∧ ∃ K N₀ : ℕ,∀ N ≥ N₀,∀ s : PhysicalStep N,s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ →
      ∀ S : Finset (Fin N),GeometricStepOutput s S Cgeom Kgeom → ∀ back : Bool,
      (∑ i ∈ S,(maxStepError s back i)^2) ≤ Cerr*logScale N^Kerr*spacingD N →
      (∑ i,maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/spacingD N →
      (∀ t ∈ Icc s.a s.b,∀ i ∈ S,
        (∑ j ∈ S.filter (fun j => j ≠ i),
          charge N*‖ringKernel χ (coreRadius δ N) σ (radiusR δ N) (stepSide s.tuning N)
            ((refStep s back t i).1-(refStep s back t j).1)‖) ≤ Cgeom*logScale N^Kgeom*radiusR δ N) →
      (∑ i ∈ S,∑ j ∈ S,(maxStepError s back i+maxStepError s back j)*
        (∫ t in Icc s.a s.b,charge N*‖nearForce χ δ σ N ((refStep s back t i).1-(refStep s back t j).1)‖)) ≤
         C*logScale N^K*radiusR δ N := by
  obtain ⟨C₁,hC₁,K₁,N₁,hsmall⟩ := weighted_small_reference δ σ T pad Cdata cdata Cgeom Cerr Kgeom Kerr χ hχ hδ hδ' hσ hσ' hgeom herr
  let K := max K₁ (2*Kgeom)
  refine ⟨C₁+2*Cgeom^2,by positivity,K,max N₁ 2,?_⟩
  intro N hN s hs hδs hσs S hS back hsq hsum hrow
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let I := Icc s.a s.b
  let d := maxStepError s back
  let R := radiusR δ N
  let F := radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
  let G := ringKernel χ (coreRadius δ N) σ R (stepSide s.tuning N)
  let V (B : Pos → Pos) (i j : Fin N) (t : ℝ) := charge N*‖B ((refStep s back t i).1-(refStep s back t j).1)‖
  have hd (i : Fin N) : 0 ≤ d i := maxStepError_nonneg T pad Cdata cdata s hs back i
  have hsCopy := hs
  obtain ⟨_,_,_,_,_,_,hdata,htr,_,ha,hb,_⟩ := hsCopy
  have hcF : Continuous F := (near_radial_facts χ hχ _ σ _ hε hσ (by linarith)).1
  have hcG : Continuous G := ringKernel_continuous χ hχ _ σ R _ hε hσ (by linarith)
  have hcB (B : Pos → Pos) (hB : Continuous B) (i j : Fin N) : IntegrableOn (V B i j) I := by
    have hy (k : Fin N) := continuous_fst.comp_continuousOn (refStep_continuousOn s hdata.pad_pos htr.1 ha hb back k)
    exact (continuousOn_const.mul (hB.comp_continuousOn ((hy i).sub (hy j))).norm).integrableOn_compact isCompact_Icc
  have hterm (i j : Fin N) : (∫ t in I,V (nearForce χ δ σ N) i j t) ≤
      (∫ t in I,V F i j t)+(∫ t in I,V G i j t) := by
    have hp (t : ℝ) : V (nearForce χ δ σ N) i j t ≤ V F i j t+V G i j t := by
      unfold V
      rw [near_eq_small_add_ring χ δ σ N (stepSide s.tuning N)]
      exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hq).trans_eq (by ring)
    rw [← integral_add (hcB F hcF i j) (hcB G hcG i j)]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => mul_nonneg hq (norm_nonneg _))
      ((hcB F hcF i j).add (hcB G hcG i j)) (Filter.Eventually.of_forall hp)
  have hsmall' := hsmall N ((le_max_left _ _).trans hN) s hs hδs hσs S hS back hsq
  have hring' := weighted_ring_reference δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ' hgeom s hs S back hsum hrow
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,V F i j t)) ≤ _ at hsmall'
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,V G i j t)) ≤ _ at hring'
  change (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,V (nearForce χ δ σ N) i j t)) ≤ _
  have hDR : spacingD N ≤ R := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ S,(d i+d j)*((∫ t in I,V F i j t)+(∫ t in I,V G i j t)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm i j) (add_nonneg (hd i) (hd j))
    _ = (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,V F i j t))+
        (∑ i ∈ S,∑ j ∈ S,(d i+d j)*(∫ t in I,V G i j t)) := by simp_rw [mul_add,Finset.sum_add_distrib]
    _ ≤ C₁*logScale N^K₁*spacingD N+2*Cgeom^2*logScale N^(2*Kgeom)*R := add_le_add hsmall' hring'
    _ ≤ _ := by
      have hL := step_logScale_one_le hN2
      have h₁ : C₁*logScale N^K₁*spacingD N ≤ C₁*logScale N^K*R :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left K₁ (2*Kgeom))) hC₁.le)
          hDR (by unfold spacingD; positivity) (by positivity)
      have h₂ : 2*Cgeom^2*logScale N^(2*Kgeom)*R ≤ 2*Cgeom^2*logScale N^K*R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right K₁ (2*Kgeom))) (by positivity))
          (by unfold R radiusR; positivity)
      exact (add_le_add h₁ h₂).trans_eq (by ring)

end RepulsiveChaos.StepRest
