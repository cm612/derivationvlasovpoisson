module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorIntegrals
public import RepulsiveChaos.Restart.Rest.Coefficient.Degree

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Complement kernel pointwise bound at the step radius. Its small-distance
region vanishes exactly. -/
theorem exteriorKernel_away_cap (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ d : ℝ)
    (hε : 0<ε) (hσ : σ<1) (hd : 0<d) (x : Pos) :
    ‖StepRest.smallExteriorKernel χ ε σ d x‖≤16*d⁻¹^2 := by
  have hd4 : 0<d/4 := by positivity
  rw [StepRest.smallExteriorKernel_eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
  by_cases hx : ‖x‖≤d/4
  · rw [hχ.inner _ ((div_le_one hd4).2 hx),sub_self,zero_mul];positivity
  · have h := coreForce_norm_away ε σ (d/4) hε hσ hd4 x (le_of_not_ge hx)
    refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ.range (‖x‖/(d/4))).1])).trans (h.trans_eq ?_)
    field_simp <;> norm_num

/-- Each individual centred exterior pair row costs O(D), even if the
pair enters the interior at other times. -/
theorem exteriorPair_cap {N : ℕ} (δ σ T pad Cd cd : ℝ) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cd cd f) (hN : 2≤N) (hσ : σ<1)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (t : ℝ) (ht' : t∈Icc 0 T) (Z : Config N) (i j : Fin N) (hij : j≠i) :
    ‖forceRow δ σ f t Z i j-charge N • radialForce χ (coreForce (coreRadius δ N) σ)
      (stepSide tuning N/4) ((Z i).1-(Z j).1)‖≤(16*tuning.c₀⁻¹^2+2*Cd)*spacingD N := by
  let D := spacingD N
  let d := stepSide tuning N
  have hD : 0<D := spacingD_pos (by omega)
  have hD1 : D≤1 := spacingD_le_one N (by omega)
  have hd : 0<d := mul_pos ht.1 hD
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hε : 0<coreRadius δ N := by unfold coreRadius;positivity
  have hq : charge N=D^3 := by unfold charge D spacingD;rw [← Real.rpow_mul_natCast hn.le,show (-1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one]
  have hq0 : 0≤charge N := by unfold charge;positivity
  have hqD : charge N≤D := by
    rw [hq]
    nlinarith only [mul_le_of_le_one_right hD.le hD1,mul_le_of_le_one_right (sq_nonneg D) hD1]
  have hfac : ((N:ℝ)-1)⁻¹≤2*charge N := by
    unfold charge;rw [inv_eq_one_div,inv_eq_one_div,← mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ (by linarith) hn).2 (by linarith)
  have he : forceRow δ σ f t Z i j-charge N • radialForce χ (coreForce (coreRadius δ N) σ)
      (d/4) ((Z i).1-(Z j).1)=charge N • StepRest.smallExteriorKernel χ (coreRadius δ N) σ d ((Z i).1-(Z j).1)-
      ((N:ℝ)-1)⁻¹ • E f t (Z i).1 := by
    unfold forceRow StepRest.smallExteriorKernel
    rw [if_neg hij.symm,smul_sub];abel
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hq0,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  have h₁ := mul_le_mul_of_nonneg_left (exteriorKernel_away_cap χ hχ (coreRadius δ N) σ d hε hσ hd ((Z i).1-(Z j).1)) hq0
  have hqd : charge N*(16*d⁻¹^2)=16*tuning.c₀⁻¹^2*D := by rw [hq];unfold d stepSide D;field_simp [ht.1.ne',hD.ne']
  rw [hqd] at h₁
  have h₂ := mul_le_mul hfac (E_norm_le hf (stop_padded hf ht') (Z i).1) (norm_nonneg (E f t (Z i).1)) (by positivity : 0≤2*charge N)
  have h₃ := mul_le_mul_of_nonneg_left hqD (by have := hf.C_pos;positivity : 0≤2*Cd)
  change _≤(16*tuning.c₀⁻¹^2+2*Cd)*D
  nlinarith only [h₁,h₂,h₃]

/-- A row of impulses over the sources which never contact i. The exterior
instantaneous test differs by just the bounded local pair complements. -/
theorem exterior_impulse_row_bound {N : ℕ} (δ σ T pad Cd cd : ℝ) (f : ℝ → Phase → ℝ)
    (hf : RepulsiveData T pad Cd cd f) (hN : 2≤N) (hσ : 0<σ) (hσ1 : σ<1)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : TransportsReference T pad f φ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (a b : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hlen : b-a≤stepLength tuning N)
    (back : Bool) (Z : Config N) (J : Finset (Fin N)) (i : Fin N) :
    ‖∑ k∈J.filter (fun k=>k≠i ∧ k∉localSet (stepSide tuning N) φ a b Z i),
      impulseAtEnd δ σ N back f φ a b (Z i) (Z k)‖≤
      (∫ t in Icc a b,‖exteriorStepRow χ δ σ (stepSide tuning N) f t (fun j=>φ t b (Z j)) J i‖)+
        (localSet (stepSide tuning N) φ a b Z i).card*(16*tuning.c₀⁻¹^2+2*Cd)*(spacingD N)^2 := by
  let D := spacingD N
  let d := stepSide tuning N
  let Y := fun t j => φ t b (Z j)
  let L := localSet d φ a b Z i
  let J₀ := J.filter (fun j=>j≠i)
  let Jext := J.filter (fun j=>j≠i ∧ j∉L)
  let l := if back then b else a
  let t := if back then a else b
  let C := 16*tuning.c₀⁻¹^2+2*Cd
  have hC : 0≤C := by unfold C;have := hf.C_pos;positivity
  have hD : 0<D := spacingD_pos (by omega)
  have hd : 0<d := mul_pos ht.1 hD
  have hlenD : b-a≤D := hlen.trans ((mul_le_of_le_one_left hd.le ht.2.2.2.1).trans (mul_le_of_le_one_left hD.le ht.2.1))
  have hb' : b∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
  have hY : ContinuousOn Y (Icc a b) := continuousOn_pi.mpr fun j=>
    hφ.1.joint_continuous.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun u hu => ⟨stop_padded hf ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩,stop_padded hf hb',mem_univ _⟩)
  have he : uIcc l t=Icc a b := by cases back <;> simp [l,t,uIcc_of_le hb.1,uIcc_comm]
  have ht' : t∈Icc a b := by cases back <;> simp [t,hb.1]
  let B := fun u j => forceRow δ σ f u (Y u) i j
  let X := fun u j => B u j-charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d/4) ((Y u i).1-(Y u j).1)
  have hBc (j : Fin N) : ContinuousOn (fun u=>B u j) (Icc a b) := by
    have hcont := outer_forceRow_joint (δ:=δ) (σ:=σ) hf (show 1≤N by omega) hσ hσ1 i j
    have hpair : ContinuousOn (fun u : ℝ=>(u,Y u)) (Icc a b) := continuousOn_id.prodMk hY
    have h := hcont.comp_continuousOn' hpair
    apply h.congr
    intro u hu
    change B u j=forceRow δ σ f (tpClamp T u) (Y u) i j
    rw [tpClamp_of_mem ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩]
  have hrowc : ContinuousOn (fun u=>exteriorStepRow χ δ σ d f u (Y u) J i) (Icc a b) := by
    have hpair : ContinuousOn (fun u : ℝ=>(u,Y u)) (Icc a b) := continuousOn_id.prodMk hY
    have h := (exteriorRow_continuousJ (δ:=δ) hf (show 1≤N by omega) hσ hσ1 χ hχ d J i).comp_continuousOn' hpair
    apply h.congr
    intro u hu
    change exteriorStepRow χ δ σ d f u (Y u) J i=exteriorStepRow χ δ σ d f (tpClamp T u) (Y u) J i
    rw [tpClamp_of_mem ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩]
  have hrow (u : ℝ) (hu : u∈Icc a b) : ‖∑ j∈Jext,B u j‖≤‖exteriorStepRow χ δ σ d f u (Y u) J i‖+
      (L.card:ℝ)*C*D := by
    have hE (j : Fin N) (hj : j∈Jext) : B u j=X u j := by
      have hnot := (Finset.mem_filter.mp hj).2.2
      have hne := (Finset.mem_filter.mp hj).2.1
      have hdist : d≤‖(Y u i).1-(Y u j).1‖ := by
        by_contra! h
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,⟨u,hu,h⟩⟩)
      unfold X
      rw [StepRest.small_radial_zero χ hχ δ σ d hd _ (by linarith),smul_zero,sub_zero]
    have hpart : Jext=J₀\L := by ext j;simp [Jext,J₀,Finset.mem_sdiff,and_assoc]
    have hsum : (∑ j∈Jext,B u j)=exteriorStepRow χ δ σ d f u (Y u) J i-
        ∑ j∈J₀∩L,X u j := by
      rw [Finset.sum_congr rfl hE,hpart]
      unfold exteriorStepRow
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : J₀∩L⊆J₀)]
      have hs : J₀\(J₀∩L)=J₀\L := by ext j;simp
      rw [hs,add_sub_cancel_right]
    rw [hsum]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ?_
    have hj (j : Fin N) (hj : j∈J₀∩L) : ‖X u j‖≤C*D :=
      exteriorPair_cap δ σ T pad Cd cd f hf hN hσ1 χ hχ tuning ht u
        ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩ (Y u) i j (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : ((J₀∩L).card:ℝ)≤L.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hC hD.le)).trans_eq (by ring)
  have hI (j : Fin N) : IntervalIntegrable (fun u=>StepRest.phaseWeight D t u (B u j)) volume l t := by
    apply ContinuousOn.intervalIntegrable
    rw [he]
    exact StepRest.phaseWeight_continuousOn D t _ _ (hBc j)
  have heq (j : Fin N) (hj : j∈Jext) : impulseAtEnd δ σ N back f φ a b (Z i) (Z j) =
      ∫ u in l..t,StepRest.phaseWeight D t u (B u j) := by
    have hne := (Finset.mem_filter.mp hj).2.1
    unfold impulseAtEnd B forceRow Y StepRest.phaseWeight
    simp only [if_neg hne.symm,l,t,D]
  rw [Finset.sum_congr rfl heq,← intervalIntegral.integral_finsetSum (fun j _=>hI j)]
  simp_rw [← StepRest.phaseWeight_sum]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hI0 : IntegrableOn (fun u=>‖StepRest.phaseWeight D t u (∑ j∈Jext,B u j)‖) (Icc a b) :=
    (StepRest.phaseWeight_continuousOn D t _ _ (continuousOn_finsetSum _ fun j _=>hBc j)).norm.integrableOn_Icc
  have hI1 : IntegrableOn (fun u=>‖exteriorStepRow χ δ σ d f u (Y u) J i‖+(L.card:ℝ)*C*D) (Icc a b) :=
    hrowc.norm.integrableOn_Icc.add integrableOn_const
  have hsub : uIoc l t⊆Icc a b := by rw [← he];exact uIoc_subset_uIcc
  refine (setIntegral_mono_set hI0 (ae_of_all _ fun _=>norm_nonneg _) (ae_of_all _ fun _ h=>hsub h)).trans ?_
  refine (setIntegral_mono_on hI0 hI1 measurableSet_Icc fun u hu=>?_).trans ?_
  · exact (StepRest.phaseWeight_norm_le D t u hD ((abs_le.mpr ⟨by linarith [ht'.1,hu.2],by linarith [ht'.2,hu.1]⟩).trans hlenD) _).trans (hrow u hu)
  · rw [integral_add hrowc.norm.integrableOn_Icc integrableOn_const,setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hb.1),smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right hlenD (show 0≤(L.card:ℝ)*C*D by positivity)
    change _≤(∫ u in Icc a b,‖exteriorStepRow χ δ σ d f u (Y u) J i‖)+ (L.card:ℝ)*C*D^2
    nlinarith only [h]

end RepulsiveChaos.RestartRest
