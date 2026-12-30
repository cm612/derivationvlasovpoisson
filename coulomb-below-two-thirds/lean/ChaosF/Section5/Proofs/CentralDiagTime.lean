module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDiagForce
public import ChaosF.Section5.Proofs.CentralDiagFubini
public import ChaosF.Section5.Proofs.CentralDiagLag

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- Mixed past/future integrations with the conditional mean at the
actual issuing mark. The clamp is used for measurability only. -/
theorem central_diag_time {E : Env} {pad Cf cf B u₀ : ℝ} (hE : E.Good pad Cf cf)
    {N K : ℕ} (hε : 0<E.ε N) (hK : 4/E.ε N≤(2:ℝ)^K) (hB : 0≤B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow E.T pad → s ∈ paddedWindow E.T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (E.f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(E.φ s t w).1 - (E.φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    {t h τ v₀ v r A : ℝ} (ht : t∈paddedWindow E.T pad) (hpast : t-h∈paddedWindow E.T pad)
    (hfuture : t+τ∈paddedWindow E.T pad) (hh : 0<h) (hv₀ : 0≤v₀) (hvv : v₀≤v)
    (hvτ : v≤τ) (hsmall : h+τ≤u₀) (hr : 0<r) (hA : 1≤A) (z : Phase) :
    let μ := markLaw E.f t
    let P := fun w : Phase=>∫ s in (0:ℝ)..h,‖E.K N ((E.φ (t-s) t z).1-(E.φ (t-s) t w).1)‖
    let V := fun w : Phase=>∫ u in v₀..v,if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0
    let J := ∫ s in (0:ℝ)..h,∫ u in v₀..v,((r+s+u)^2)⁻¹
    (∫ w,P w ∂μ)≤2*(1+4*coarseMassK Cf cf*K)*h ∧
    (∫ w,V w ∂μ)≤coarseMassK Cf cf*(A*r)^3*(v-v₀) ∧
    (∫ w,P w*V w ∂μ)≤2*A^3*r^3*(coarseMassK Cf cf*h*(v-v₀)+16*B*K*J) ∧
    Measurable P ∧ Measurable V ∧ (∀ w,0≤P w ∧ P w≤(2/(E.ε N)^2)*h) ∧ (∀ w,0≤V w ∧ V w≤v-v₀) ∧
    (∀ w,IntegrableOn (fun u=>if im_R E.φ t z w (t+u)≤A*r then (1:ℝ) else 0) (Ioc v₀ v)) := by
  intro μ P V J
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t ht).1
  let ν₁ := volume.restrict (Ioc 0 h)
  let ν₂ := volume.restrict (Ioc v₀ v)
  letI : IsFiniteMeasure ν₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  letI : IsFiniteMeasure ν₂ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let cp := fun s : ℝ=>max 0 (min s h)
  let cv := fun u : ℝ=>max v₀ (min u v)
  have hcp : Continuous cp := continuous_const.max (continuous_id.min continuous_const)
  have hcv : Continuous cv := continuous_const.max (continuous_id.min continuous_const)
  have hpw (s : ℝ) : t-cp s∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out hpast ht ⟨by dsimp [cp]; linarith [max_le hh.le (min_le_right s h)],by dsimp [cp]; linarith [le_max_left (0:ℝ) (min s h)]⟩
  have hvw (u : ℝ) : t+cv u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out ht hfuture ⟨by dsimp [cv]; linarith [le_max_left v₀ (min u v)],by dsimp [cv]; linarith [max_le hvv (min_le_right u v)]⟩
  let F := fun s w=>‖E.K N ((E.φ (t-cp s) t z).1-(E.φ (t-cp s) t w).1)‖
  let H := fun u w=>if im_R E.φ t z w (t+cv u)≤A*r then (1:ℝ) else 0
  have hFc : Continuous (Function.uncurry F) := by
    have h₁ : Continuous (fun p : ℝ×Phase=>E.φ (t-cp p.1) t z) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.sub hcp).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_const)) (fun p=>⟨hpw _,ht,mem_univ _⟩)
    have h₂ : Continuous (fun p : ℝ×Phase=>E.φ (t-cp p.1) t p.2) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.sub hcp).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)) (fun p=>⟨hpw _,ht,mem_univ _⟩)
    exact ((pointwise_core_cont hE.cut hε).comp (h₁.fst.sub h₂.fst)).norm
  have hHm : Measurable (Function.uncurry H) := by
    have h₁ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t z) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_const)) (fun p=>⟨hvw _,ht,mem_univ _⟩)
    have h₂ : Continuous (fun p : ℝ×Phase=>E.φ (t+cv p.1) t p.2) :=
      hE.flow.joint_continuous.comp_continuous (((continuous_const.add hcv).comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)) (fun p=>⟨hvw _,ht,mem_univ _⟩)
    exact measurable_const.piecewise (measurableSet_le (h₁.fst.sub h₂.fst).norm.measurable measurable_const) measurable_const
  let R := 2/(E.ε N)^2
  have hF (s : ℝ) (w : Phase) : 0≤F s w ∧ F s w≤R := by
    refine ⟨norm_nonneg _,(cap_core_bound hE.cut hε _).trans ?_⟩
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ hε.le (le_max_left _ _) 2
  have hH (u : ℝ) (w : Phase) : 0≤H u w ∧ H u w≤1 := by unfold H; split <;> norm_num
  have hpEq (s : ℝ) (hs : s∈Ioc 0 h) : cp s=s := by unfold cp; rw [min_eq_left hs.2,max_eq_right hs.1.le]
  have hvEq (u : ℝ) (hu : u∈Ioc v₀ v) : cv u=u := by unfold cv; rw [min_eq_left hu.2,max_eq_right hu.1.le]
  have heP (w : Phase) : P w=∫ s in Ioc 0 h,F s w := by
    unfold P
    rw [intervalIntegral.integral_of_le hh.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [F]
    rw [hpEq s hs]
  have heV (w : Phase) : V w=∫ u in Ioc v₀ v,H u w := by
    unfold V
    rw [intervalIntegral.integral_of_le hvv]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only [H]
    rw [hvEq u hu]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp_rw [heP]
    have he := central_diag_time_mean μ hh.le F R _ (by positivity) hFc.measurable hF
      (fun s hs=>(central_diag_force_moments hE hε hK hB H2 ht (hpw s) z).1)
    exact he.trans_eq (by ring)
  · simp_rw [heV]
    have he := central_diag_time_mean μ hvv H 1 _ zero_le_one hHm hH
      (fun u hu=>central_visit_one_mass hE.data hE.flow ht (hvw u) (show 0<A*r by positivity) z)
    exact he.trans_eq (by ring)
  · simp_rw [heP,heV]
    let C := coarseMassK Cf cf
    have hC : 0≤C := coarseMassK_nonneg Cf cf hE.data.C_pos.le
    let b := fun p : ℝ×ℝ=>2*A^3*r^3*(C+16*B*K/((r+p.1+p.2)^2))
    have hb : Integrable b (ν₁.prod ν₂) := by
      rw [Measure.prod_restrict]
      have hcont : ContinuousOn b (Icc 0 h×ˢ Icc v₀ v) := by
        apply continuousOn_const.mul
        apply continuousOn_const.add
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro p hp
        exact pow_ne_zero 2 (ne_of_gt (show 0<r+p.1+p.2 by linarith [hp.1.1,hp.2.1,hv₀]))
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hh' : ∀ᵐ p ∂(ν₁.prod ν₂),p.1∈Ioc 0 h ∧ p.2∈Ioc v₀ v := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    have htest := central_diag_product_le μ ν₁ ν₂ F H R 1 (by positivity) zero_le_one hFc.measurable hHm hF hH b hb
      (by filter_upwards [hh'] with p hp
          have hsep : t-cp p.1<t+cv p.2 := by rw [hpEq _ hp.1,hvEq _ hp.2]; linarith [hp.1.1,hp.2.1,hv₀]
          have hsep' : t+cv p.2-(t-cp p.1)≤u₀ := by rw [hpEq _ hp.1,hvEq _ hp.2]; linarith [hp.1.2,hp.2.2,hvτ]
          have hmean := (central_diag_force_moments hE hε hK hB H2 ht (hpw p.1) z).2 _ (hvw p.2) (A*r) (by positivity) hsep hsep'
          apply hmean.trans
          unfold b
          rw [hpEq _ hp.1,hvEq _ hp.2]
          have he : t+p.2-(t-p.1)=p.1+p.2 := by ring
          rw [he]
          have hden : 0<r+p.1+p.2 := by linarith [hp.1.1,hp.2.1,hv₀]
          have hden' : r+p.1+p.2≤A*r+(p.1+p.2) := by nlinarith only [mul_le_mul_of_nonneg_right hA hr.le]
          have hterm := div_le_div_of_nonneg_left (show 0≤16*B*K*(A*r)^3 by positivity) (by positivity : 0<(r+p.1+p.2)^2)
            (pow_le_pow_left₀ hden.le hden' 2)
          calc
            _ ≤ 2*(C*(A*r)^3+16*B*K*(A*r)^3/(r+p.1+p.2)^2) := by dsimp [C]; linarith only [hterm]
            _ = _ := by ring)
    refine htest.trans_eq ?_
    rw [integral_prod _ hb]
    -- split the smooth scalar majorant into the constant and the inverse-square integral
    have hi : Integrable (fun p : ℝ×ℝ=>((r+p.1+p.2)^2)⁻¹) (ν₁.prod ν₂) := by
      rw [Measure.prod_restrict]
      have hcont : ContinuousOn (fun p : ℝ×ℝ=>((r+p.1+p.2)^2)⁻¹) (Icc 0 h×ˢ Icc v₀ v) := by
        apply ContinuousOn.inv₀ (by fun_prop)
        intro p hp
        exact pow_ne_zero 2 (ne_of_gt (show 0<r+p.1+p.2 by linarith [hp.1.1,hp.2.1,hv₀]))
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [←integral_prod _ hb]
    unfold b
    simp_rw [show ∀ p : ℝ×ℝ,16*B*(K:ℝ)/(r+p.1+p.2)^2=16*B*(K:ℝ)*((r+p.1+p.2)^2)⁻¹ from fun p=>by ring]
    rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const_mul,integral_prod _ hi]
    have hν₁ : ν₁.real univ=h := by rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hh.le]
    have hν₂ : ν₂.real univ=v-v₀ := by rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hvv)]
    rw [Measure.real_def,Measure.prod_apply MeasurableSet.univ]
    simp only [preimage_univ,lintegral_const,ENNReal.toReal_mul,smul_eq_mul]
    change 2*A^3*r^3*((ν₂ univ).toReal*(ν₁ univ).toReal*C+16*B*K*(∫ s in Ioc 0 h,∫ u in Ioc v₀ v,((r+s+u)^2)⁻¹))=_
    change 2*A^3*r^3*(ν₂.real univ*ν₁.real univ*C+16*B*K*(∫ s in Ioc 0 h,∫ u in Ioc v₀ v,((r+s+u)^2)⁻¹))=_
    rw [hν₁,hν₂]
    -- convert the real interval integrals and compute their length
    unfold J
    rw [intervalIntegral.integral_of_le hh.le]
    simp_rw [intervalIntegral.integral_of_le hvv]
    ring

  · rw [show P=(fun w=>∫ s in Ioc 0 h,F s w) from funext heP]
    exact (central_time_integral_facts hh.le F R (by positivity) hFc.measurable hF).1
  · rw [show V=(fun w=>∫ u in Ioc v₀ v,H u w) from funext heV]
    exact (central_time_integral_facts hvv H 1 zero_le_one hHm hH).1
  · intro w
    rw [heP w]
    obtain ⟨_,h₁,h₂,_⟩ := central_time_integral_facts hh.le F R (by positivity) hFc.measurable hF
    exact ⟨h₁ w,by simpa only [sub_zero,R] using h₂ w⟩
  · intro w
    rw [heV w]
    obtain ⟨_,h₁,h₂,_⟩ := central_time_integral_facts hvv H 1 zero_le_one hHm hH
    exact ⟨h₁ w,by simpa only [one_mul] using h₂ w⟩
  · intro w
    have hi := (central_time_integral_facts hvv H 1 zero_le_one hHm hH).2.2.2 w
    exact hi.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu=>by dsimp [H]; rw [hvEq u hu])

end ChaosF.Proofs
