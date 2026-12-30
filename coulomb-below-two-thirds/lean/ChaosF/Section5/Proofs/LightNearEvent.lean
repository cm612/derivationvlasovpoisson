module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightNearMoments
public import ChaosF.Section5.Proofs.FutureEndpointTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Separate covers for the two position/velocity components of
the clipped slow-source near row, combined in one endpoint event. -/
theorem light_near_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CM : ℝ)
    (hp : 0 < pad) (hCf : 0 < Cf) (ha : 0 < a) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N ≥ N₀,2 ≤ N → ∀ I : Step N,I.Inner→I.InTime T→
      ∀ back,∀ M : Phase→Phase→Phase,IsRecv CM M →
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w∈G,
        let U := lightNearClipped χ E I back M
        ∃ B : Finset (Fin N),(B.card:ℝ) ≤ 4*likelihoodScale N ∧
          ∀ i,‖(w i).2‖ ≤ logScale N^2 →
            (∀ j∈B,9*(1+Cf)*logScale N^2*I.h < ‖(w i).1-(w j).1‖) →
            ‖∑ j∈univ.erase i,(U (w i) (w j)-∫ y,U (w i) y ∂(RepulsiveChaos.markLaw E.f I.b))‖ ≤ 
              (12*(a+11)+1)*logScale N*tStar N := by
  obtain ⟨C₀,hC₀,Nm,hM₀⟩ := coef_abs_moment T pad Cf cf hp hCf
  let c := max 1 CM
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  let C₁ := c*(12*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)
  have hC₁ : 0 ≤ C₁ := mul_nonneg hc (mul_nonneg (by unfold RepulsiveChaos.ballVol; positivity) (RepulsiveChaos.rhoBound_nonneg hCf.le))
  obtain ⟨N₁,hN₁⟩ := light_near_mean_absorb (2*C₁) (by positivity)
  obtain ⟨N₂,hN₂⟩ := coef_large_absorb (c^2*C₀) 0 (by positivity) le_rfl
  refine ⟨max Nm (max N₁ N₂),?_⟩
  intro E hE hET N hN h2 I hI ht back M hM
  obtain ⟨hh,_,_,hq,hp',_,_,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  have hb : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨hpad,hm,hsym,hmom⟩ := hM₀ E hE hET N (by omega) h2 I.b hb
  have hpad' : I.h < pad := hI.1.symm ▸ hpad
  have hh' : 0 < I.h := hI.1.symm ▸ hh
  have hh1' : I.h ≤ 1 := hI.1.symm ▸ hh1
  have htE : I.InTime E.T := hET ▸ ht
  have hbW : I.b∈paddedWindow E.T pad := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  let μ := RepulsiveChaos.markLaw E.f I.b
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hbW).1
  let U := lightNearClipped χ E I back M
  have hUm : Measurable (Function.uncurry U) := light_near_clipped_meas hχ hE I htE hε h2 back M hM
  have hMom := light_near_component_moments hχ hE h2 I hI htE hε hpad' back M hM C₀ hC₀
    (hI.1.symm ▸ hm) (hI.1.symm ▸ hmom)
  let m := C₁*charge N*I.h^2
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hm' : 2*likelihoodScale N*m ≤ tStar N := by
    have he := hN₁ N (by omega) h2
    apply (div_le_one hts).1
    unfold m
    rw [hI.1]
    have hEq : (2*likelihoodScale N*(C₁*charge N*(scH N)^2))/tStar N=
      (2*C₁)*(likelihoodScale N*charge N*(scH N)^2/tStar N) := by ring
    rwa [hEq]
  have hvar (z : Phase) : (N:ℝ)*∫ y,‖U z y‖^2 ∂μ ≤ (tStar N)^2 := by
    have he := (hN₂ N (by omega) h2).1
    have hqN : (N:ℝ)*charge N=1 := by unfold charge; field_simp
    have h := mul_le_mul_of_nonneg_left (hMom z).2 (by positivity : 0 ≤ (N:ℝ))
    change _ ≤ (N:ℝ)*(c^2*C₀*logScale N^3*charge N^2*I.h) at h
    refine h.trans ?_
    apply (div_le_one (sq_pos_of_pos hts)).1
    rw [hI.1]
    have hEq : (N:ℝ)*(c^2*C₀*logScale N^3*charge N^2*scH N)/(tStar N)^2=
      c^2*C₀*logScale N^3*((N:ℝ)*charge N)*(charge N*scH N/(tStar N)^2) := by ring
    rwa [hEq,hqN,mul_one]
  let ell := 4*(1+Cf)*logScale N^2*I.h
  let rho := 9*(1+Cf)*logScale N^2*I.h
  have hEll : 0 < ell := by unfold ell; positivity [zero_lt_one.trans_le (mid_logScale_one_le N h2)]
  have hRho : 2*ell < rho := by unfold rho; unfold ell at *; nlinarith only [hEll]
  let U₁ := fun x y=>(U x y).1
  let U₂ := fun x y=>(U x y).2
  have hclip (x y : Phase) : ‖U x y‖ ≤ 2*tStar N :=
    (light_near_clipped_bound hχ hE h2 I htE hh' hε hpad' back M hM x y).1
  have hfast (x y : Phase) (hy : logScale N^2 < ‖y.2‖) : U x y=0 := by simp [U,lightNearClipped,not_le_of_gt hy]
  have hloc (x y : Phase) (hx : ‖x.2‖ ≤ logScale N^2) (hne : U x y≠0) : ‖x.1-y.1‖ ≤ ell := by
    by_contra! h
    by_cases hy : ‖y.2‖ ≤ logScale N^2
    · have hz := light_near_raw_local hχ hE h2 I htE hh' hh1' hpad' back x y hx hy h
      apply hne
      unfold U lightNearClipped
      rw [if_pos hy,hz,(hM.linear x).map_zero]
      simp [lightClip,hts.le]
    · exact hne (hfast x y (not_le.mp hy))
  have hcomp (P : Phase→L[ℝ] Pos) (hP : ∀ v,‖P v‖ ≤ ‖v‖) :
      ∃ G : Set (Config N),SampleGood (a+1) 1 (Measure.pi fun _ : Fin N=>μ) G ∧ ∀ w∈G,
        ∃ B : Finset (Fin N),(B.card:ℝ) ≤ 2*likelihoodScale N ∧
          ∀ i,‖(w i).2‖ ≤ logScale N^2→(∀ j∈B,rho < ‖(w i).1-(w j).1‖)→
            ‖∑ j∈univ.erase i,(P (U (w i) (w j))-∫ y,P (U (w i) y) ∂μ)‖ ≤ (12*((a+1)+10)+1)*logScale N*tStar N := by
    have hMproj : Measurable (Function.uncurry (fun x y=>P (U x y))) := by
      have he := P.continuous.measurable.comp hUm
      exact he
    have hUmeasure (x : Phase) : Measurable (U x) := by
      have he := hUm.comp (show Measurable (fun y : Phase=>(x,y)) from measurable_const.prodMk measurable_id)
      exact he
    have hUi (x : Phase) : Integrable (fun y=>‖U x y‖) μ :=
      visit_integrable_bounded μ _ (hUmeasure x).norm _ (fun y=>⟨norm_nonneg _,hclip x y⟩)
    have hUi2 (x : Phase) : Integrable (fun y=>‖U x y‖^2) μ :=
      visit_integrable_bounded μ _ ((hUmeasure x).norm.pow_const 2) _ (fun y=>⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (hclip x y) 2⟩)
    apply light_near_cover (a+1) (by linarith) N h2 μ (fun x y=>P (U x y)) hMproj ell rho m hEll.le hRho
      (fun x y=>(hP _).trans (hclip x y)) (fun x y hy=>by rw [hfast x y hy,map_zero])
      (fun x y hx hne=>hloc x y hx (fun he=>hne (by rw [he,map_zero]))) ?_ ?_ hm0 hm'
    · intro x _
      exact (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (hUi2 x)
        (ae_of_all _ fun y=>pow_le_pow_left₀ (norm_nonneg _) (hP _) 2)) (by positivity)).trans (hvar x)
    · intro x _
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) (hUi x)
        (ae_of_all _ fun y=>hP _)).trans (hMom x).1)
  obtain ⟨G₁,hG₁,hG₁'⟩ := hcomp (ContinuousLinearMap.fst ℝ Pos Pos) norm_fst_le
  obtain ⟨G₂,hG₂,hG₂'⟩ := hcomp (ContinuousLinearMap.snd ℝ Pos Pos) norm_snd_le
  have hG : SampleGood a 1 (productLaw E.f I.b N) (G₁∩G₂) := by
    have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
    refine ⟨hG₁.1.inter hG₂.1,?_⟩
    change (Measure.pi fun _ : Fin N=>μ) (G₁∩G₂)ᶜ ≤ _
    rw [Set.compl_inter,one_mul]
    have h := add_le_add hG₁.2 hG₂.2
    simp only [one_mul] at h
    exact (measure_union_le _ _).trans (h.trans (confidence_two le_rfl hp1))
  refine ⟨G₁∩G₂,hG,?_⟩
  intro w hw
  obtain ⟨B₁,hB₁,hB₁'⟩ := hG₁' w hw.1
  obtain ⟨B₂,hB₂,hB₂'⟩ := hG₂' w hw.2
  let B := B₁∪B₂
  have hB : (B.card:ℝ) ≤ 4*likelihoodScale N := by
    have he : (B.card:ℝ) ≤ (B₁.card:ℝ)+B₂.card := by exact_mod_cast card_union_le B₁ B₂
    linarith
  refine ⟨B,hB,?_⟩
  intro i hi hfar
  have h₁ := hB₁' i hi (fun j hj=>hfar j (mem_union_left _ hj))
  have h₂ := hB₂' i hi (fun j hj=>hfar j (mem_union_right _ hj))
  have hUmeas (x : Phase) : Measurable (U x) := by
    have he := hUm.comp (show Measurable (fun y : Phase=>(x,y)) from measurable_const.prodMk measurable_id)
    exact he
  have hUint (x : Phase) : Integrable (U x) μ := Integrable.of_bound (hUmeas x).aestronglyMeasurable _ (ae_of_all _ fun y=>hclip x y)
  rw [Prod.norm_def]
  apply max_le
  · simp only [Prod.fst_sum,Prod.fst_sub]
    rw [ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ Pos Pos) (hUint (w i))] at h₁
    change ‖∑ j∈univ.erase i,((U (w i) (w j)).1-(∫ y,U (w i) y ∂μ).1)‖ ≤ _ at h₁
    simpa only [show a+1+10=a+11 by ring] using h₁
  · simp only [Prod.snd_sum,Prod.snd_sub]
    rw [ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.snd ℝ Pos Pos) (hUint (w i))] at h₂
    change ‖∑ j∈univ.erase i,((U (w i) (w j)).2-(∫ y,U (w i) y ∂μ).2)‖ ≤ _ at h₂
    simpa only [show a+1+10=a+11 by ring] using h₂

end ChaosF.Proofs
