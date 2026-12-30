module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagTime
public import ChaosF.Section5.Proofs.CentralEdgeScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Conditional two-time positional restriction, with the full
lag retained. For the initial lag, H≥h is used instead. -/
theorem central_near_hit_mean {E : Env} {pad Cf cf B u₀ : ℝ} (hE : E.Good pad Cf cf)
    (hB : 0≤B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow E.T pad → s ∈ paddedWindow E.T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (E.f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(E.φ s t w).1 - (E.φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {t h τ v₀ v r H A : ℝ} (ht : t∈paddedWindow E.T pad)
    (hfuture : t+τ∈paddedWindow E.T pad) (hh : 0<h) (hτ : τ≤u₀)
    (hlag : IsLag h τ v₀ v) (hvτ : v≤τ) (hH : h≤H) (hr : 0<r) (hA : 1≤A) (z : Phase) :
    let μ := markLaw E.f t
    let X := fun w : Phase=>if ‖z.1-w.1‖≤H then (1:ℝ) else 0
    let Y := fun u w=>if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0
    let V := fun w=>∫ u in v₀..v,Y u w
    (∫ w,X w ∂μ)≤coarseMassK Cf cf*H^3 ∧
    (∫ w,X w*V w ∂μ)≤(coarseMassK Cf cf+8*B)*A^3*r^3*H^3/v^2 ∧
    ∀ w,IntegrableOn (fun u=>Y u w) (Ioc v₀ v) := by
  intro μ X Y V
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t ht).1
  have hH' : 0<H := hh.trans_le hH
  have hC : 0≤coarseMassK Cf cf := coarseMassK_nonneg Cf cf hE.data.C_pos.le
  have hv₀ : 0≤v₀ := by
    rcases hlag with ⟨h₀,_⟩|⟨h₀,_,_,_⟩
    · rw [h₀]
    · exact hh.le.trans h₀
  have hvv : v₀≤v := by
    rcases hlag with ⟨h₀,hv⟩|⟨_,hh',_,_⟩
    · rw [h₀,hv]; exact hh.le
    · exact hh'.le
  have hv : 0<v := by
    rcases hlag with ⟨_,hv⟩|⟨h₀,hv,_,_⟩
    · rw [hv]; exact hh
    · exact (hh.trans_le h₀).trans hv
  let cv := fun u : ℝ=>max v₀ (min u v)
  have hcv : Continuous cv := continuous_const.max (continuous_id.min continuous_const)
  have hvw (u : ℝ) : t+cv u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out ht hfuture ⟨by dsimp [cv]; linarith [le_max_left v₀ (min u v)],by dsimp [cv]; linarith [max_le hvv (min_le_right u v)]⟩
  let F := fun u w=>Y (cv u) w
  have hFm : Measurable (Function.uncurry F) := by
    have h₁ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t z) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_const)) (fun p=>⟨hvw _,ht,mem_univ _⟩)
    have h₂ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t p.2) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)) (fun p=>⟨hvw _,ht,mem_univ _⟩)
    exact measurable_const.piecewise (measurableSet_le (h₁.fst.sub h₂.fst).norm.measurable measurable_const) measurable_const
  have hX : ∀ w,0≤X w ∧ X w≤1 := by intro w; unfold X; split <;> norm_num
  have hXm : Measurable X := measurable_const.piecewise (measurableSet_le ((continuous_const.sub continuous_fst).norm.measurable) measurable_const) measurable_const
  have hF (u : ℝ) (w : Phase) : 0≤F u w ∧ F u w≤1 := by unfold F Y; split <;> norm_num
  have hEq (u : ℝ) (hu : u∈Ioc v₀ v) : cv u=u := by unfold cv; rw [min_eq_left hu.2,max_eq_right hu.1.le]
  have hV (w : Phase) : V w=∫ u in Ioc v₀ v,F u w := by
    unfold V
    rw [intervalIntegral.integral_of_le hvv]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu=>by change Y u w=Y (cv u) w; rw [hEq u hu]
  have hX' (w : Phase) : X w=(if im_R E.φ t z w t≤H then (1:ℝ) else 0) := by
    unfold X im_R
    rw [hE.flow.self t ht z,hE.flow.self t ht w]
  have hmass : (∫ w,X w ∂μ)≤coarseMassK Cf cf*H^3 := by simp_rw [hX']; exact central_visit_one_mass hE.data hE.flow ht ht hH' z
  refine ⟨hmass,?_,?_⟩
  · let G := fun u w=>X w*F u w
    have hGm : Measurable (Function.uncurry G) := (hXm.comp measurable_snd).mul hFm
    have hG (u : ℝ) (w : Phase) : 0≤G u w ∧ G u w≤1 :=
      ⟨mul_nonneg (hX w).1 (hF u w).1,(mul_le_mul (hX w).2 (hF u w).2 (hF u w).1 zero_le_one).trans_eq (by ring)⟩
    have he (w : Phase) : X w*V w=∫ u in Ioc v₀ v,G u w := by rw [hV]; exact (integral_const_mul _ _).symm
    simp_rw [he]
    rcases hlag with ⟨h₀,hv'⟩|⟨h₀,hvv',hvu,hvτ'⟩
    · have hmean (u : ℝ) (_ : u∈Ioc v₀ v) : ∫ w,G u w ∂μ≤coarseMassK Cf cf*(A*r)^3 := by
        calc
          _ ≤ ∫ w,F u w ∂μ := integral_mono_of_nonneg (ae_of_all _ fun w=>(hG u w).1)
            (visit_integrable_bounded μ _ (Measurable.comp (f:=fun w : Phase=>(u,w)) hFm (measurable_const.prodMk measurable_id)) 1 (hF u))
            (ae_of_all _ fun w=>mul_le_of_le_one_left (hF u w).1 (hX w).2)
          _ ≤ _ := central_visit_one_mass hE.data hE.flow ht (hvw u) (show 0<A*r by positivity) z
      refine (central_diag_time_mean μ hvv G 1 _ zero_le_one hGm hG hmean).trans ?_
      rw [h₀,hv',sub_zero]
      have hH3 : h^3≤H^3 := pow_le_pow_left₀ hh.le hH 3
      apply (le_div_iff₀ (by positivity)).mpr
      have ht := mul_le_mul_of_nonneg_left hH3 (show 0≤coarseMassK Cf cf*A^3*r^3 by positivity)
      nlinarith only [ht,show 0≤8*B*A^3*r^3*H^3 by positivity]
    · have hmean (u : ℝ) (hu : u∈Ioc v₀ v) : ∫ w,G u w ∂μ≤8*B*H^3*(A*r)^3/v^3 := by
        have hsep : t<t+u := by linarith [hu.1,h₀,hh]
        have hsep' : t+u-t≤u₀ := by linarith [hu.2,hvτ,hτ]
        have huW : t+u∈paddedWindow E.T pad := by have := hvw u; rwa [hEq _ hu] at this
        have hprod := ie_pair_real hE.data hE.flow hB H2 ht ht huW hsep hsep' hH' (show 0<A*r by positivity) z
        have he' (w : Phase) : G u w=(if im_R E.φ t z w t≤H then (1:ℝ) else 0)*
              (if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0) := by
          unfold G F Y
          rw [hX',hEq _ hu]
        simp_rw [he']
        refine hprod.trans ?_
        have hden : 0<u := hh.trans_le (h₀.trans hu.1.le)
        have hden' : v≤2*u := by linarith [hu.1,hvu]
        have heq : t+u-t=u := by ring
        rw [heq]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hB).trans ?_
        have hden3 := pow_le_pow_left₀ hv.le hden' 3
        calc
          _ = B*H^3*(A*r)^3/u^3 := by ring
          _ ≤ B*H^3*(A*r)^3/(v/2)^3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith : v/2≤u) 3)
          _ = _ := by field_simp; ring
      refine (central_diag_time_mean μ hvv G 1 _ zero_le_one hGm hG hmean).trans ?_
      have heq : (v-v₀)*(8*B*H^3*(A*r)^3/v^3)≤v*(8*B*H^3*(A*r)^3/v^3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine heq.trans ?_
      calc
        _ = 8*B*A^3*r^3*H^3/v^2 := by field_simp
        _ ≤ _ := by gcongr; linarith
  · intro w
    have hi := (central_time_integral_facts hvv F 1 zero_le_one hFm hF).2.2.2 w
    exact hi.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu=>by dsimp only [F]; rw [hEq _ hu])

end ChaosF.Proofs
