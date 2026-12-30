module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureOneTest
public import ChaosF.Section5.Proofs.VisitWeightFubini

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem future_one_mean (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) :
    ∃ C : ℝ,0<C ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ H : ℝ,0≤H →
        (∀ w∈Icc (-H) H,t₀+w∈paddedWindow T (pad/2)) →
        ∀ (r v : ℝ),0<r → 0<v → ∀ back vel x,
        (∫ y,futureOneKernel E t₀ H r v back vel x y ∂markLaw E.f t₀)≤
          C*H*r^2*v*(if vel then v^3 else 1) := by
  obtain ⟨M,hM,hvel⟩ := vp_vel_lint cf hcf
  let D := 8*|Cf| * M * sp_C0+64*|Cf| * sp_C0^2+1
  have hD : 0<D := by positivity [sp_C0_nonneg]
  refine ⟨4*D,by positivity,?_⟩
  intro E hE hET t₀ ht₀ H hH hW r v hr hv back vel x
  have hf : BaseData T pad Cf cf E.f := by rw [← hET]; exact hE.data
  have hφ : ReferenceFlow T pad E.f E.φ := by rw [← hET]; exact hE.flow
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (w : ℝ) (hw : w∈Icc (-H) H) : t₀+w∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW w hw).1],by linarith [(hW w hw).2]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  let g := fun y t=>futureOneIndicator E t₀ H r v back vel ((x,y),t)
  have hg : Measurable (Function.uncurry g) :=
    (future_one_indicator_meas hE ht₀W hH hW' r v back vel).comp (by fun_prop)
  have hgb (y : Phase) (t : ℝ) : 0≤g y t ∧ g y t≤1 := by
    dsimp only [g,futureOneIndicator]
    split <;> split <;> norm_num
  let m := D*r^3*(if vel then v^3 else 1)
  have hm : 0≤m := by cases vel <;> simp [m] <;> positivity
  have hmean (s : ℝ) : ∫ y,g y s ∂μ≤m := by
    let t := (if back then -1 else 1)*RepulsiveChaos.tpClamp H s
    have ht : t∈Icc (-H) H := by
      have hh := RepulsiveChaos.tpClamp_mem hH s
      cases back <;> dsimp [t] <;> norm_num <;> exact ⟨by linarith [hh.1,hh.2],by linarith [hh.1,hh.2]⟩
    have htW : t₀+t∈Icc (-pad/2) (T+pad/2) := ⟨by linarith [(hW t ht).1],(hW t ht).2.le⟩
    let z := ref E.φ t₀ t x
    let W := {y : Phase | ‖(ref E.φ t₀ t y).1-z.1‖≤2*r ∧
        (vel=true → ‖(ref E.φ t₀ t y).2-z.2‖≤2*v)}
    have hEq : (fun y=>g y s) = W.indicator (fun _=> (1:ℝ)) := by
      funext y
      dsimp only [g,futureOneIndicator,W,z,Set.indicator,Set.mem_setOf_eq,t]
      rw [norm_sub_rev ((ref E.φ t₀ _ x).1),norm_sub_rev ((ref E.φ t₀ _ x).2)]
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> rfl
    have hφm : Measurable (fun y : Phase=>ref E.φ t₀ t y) :=
      (RepulsiveChaos.tp_phi_continuous hE.flow (hW' t ht) ht₀W).measurable
    have h₁ : MeasurableSet {y : Phase | ‖(ref E.φ t₀ t y).1-z.1‖≤2*r} :=
      measurableSet_le (hφm.fst.sub measurable_const).norm measurable_const
    have h₂ : MeasurableSet {y : Phase | ‖(ref E.φ t₀ t y).2-z.2‖≤2*v} :=
      measurableSet_le (hφm.snd.sub measurable_const).norm measurable_const
    have hWm : MeasurableSet W := by
      cases vel
      · simpa [W] using h₁
      · convert h₁.inter h₂ using 1
        ext y; simp [W]
    rw [hEq,integral_indicator hWm,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def]
    have hC : 0≤Cf := hf.C_pos.le
    cases vel
    · have hbox := vp_box_marg T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ t htW z.1 (2*r) (by positivity) M hM hvel
      have hW' : W={y : Phase | ‖(ref E.φ t₀ t y).1-z.1‖≤2*r} := by ext y; simp [W]
      rw [hW'] 
      have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hbox
      rw [ENNReal.toReal_ofReal (by positivity [sp_C0_nonneg])] at h
      refine h.trans ?_
      have hh : 8*Cf*M*sp_C0≤D := by unfold D; rw [abs_of_nonneg hC]; nlinarith [show 0≤64*Cf*sp_C0^2 by positivity]
      calc
        _ = (8*Cf*M*sp_C0)*r^3 := by ring
        _ ≤ _ := by simpa [m] using mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le 3)
    · have hbox := vp_box_mass T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ t htW z (2*r) (2*v) (by positivity) (by positivity)
      have hW' : W={y : Phase | ‖(ref E.φ t₀ t y).1-z.1‖≤2*r ∧ ‖(ref E.φ t₀ t y).2-z.2‖≤2*v} := by ext y; simp [W]
      rw [hW']
      have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hbox
      rw [ENNReal.toReal_ofReal (by positivity [sp_C0_nonneg])] at h
      refine h.trans ?_
      have hh : 64*Cf*sp_C0^2≤D := by unfold D; rw [abs_of_nonneg hC]; nlinarith [show 0≤8*Cf*M*sp_C0 by positivity [sp_C0_nonneg]]
      calc
        _ = (64*Cf*sp_C0^2)*r^3*v^3 := by ring
        _ ≤ _ := by simpa [m] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le 3)) (pow_nonneg hv.le 3)
  have ⟨hI,hIm⟩ := visit_fubini_mean μ 0 H hH g hg
    (fun y t=>⟨(hgb y t).1,(hgb y t).2.trans (by norm_num)⟩) m hmean
  have hEq (y : Phase) : futureOneOccupation E t₀ H r v back vel x y=∫ t in Icc 0 H,g y t := by
    rw [integral_Icc_eq_integral_Ioc]; rfl
  have hnon (y : Phase) : 0≤futureOneOccupation E t₀ H r v back vel x y := by
    rw [hEq]; exact integral_nonneg fun t=>(hgb y t).1
  have hdom (y : Phase) : futureOneKernel E t₀ H r v back vel x y≤(4*v/r)*(∫ t in Icc 0 H,g y t) := by
    rw [← hEq]
    unfold futureOneKernel
    split
    · next h =>
      have hh := (div_le_iff₀ (show 0<4*v by positivity)).mp h
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hr).mpr
      nlinarith only [hh]
    · exact mul_nonneg (by positivity) (hnon y)
  have hcmp := integral_mono_of_nonneg (μ:=μ) (f:=futureOneKernel E t₀ H r v back vel x)
    (Eventually.of_forall fun y=>by unfold futureOneKernel; split <;> norm_num)
    (hI.const_mul (4*v/r)) (Eventually.of_forall hdom)
  rw [integral_const_mul] at hcmp
  refine hcmp.trans ((mul_le_mul_of_nonneg_left hIm (by positivity)).trans_eq ?_)
  unfold m
  field_simp
  ring

end ChaosF.Proofs
