module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureMatrixIntegrate

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal
set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem future_matrix_pointwise_moments {E : Env} {T pad Cf cf t₀ h d d₀ C₁ M C₂ : ℝ}
    (hE : E.Good pad Cf cf) (hET : E.T=T) (hp : 0<pad) (hT : 0<T)
    (ht₀ : t₀∈Icc 0 T) (hh : 0<h) (hhd : h≤min 1 d₀)
    (hd : 0<d) (hd1 : d≤1) (hM : 0≤M)
    (hvel : ∫⁻ v : Pos,ENNReal.ofReal (Real.exp (-cf*‖v‖))≤ENNReal.ofReal M)
    (hC₂ : 1≤C₂) (hC₁₂ : C₁≤C₂) (hCfM : Cf*M*sp_C0≤C₂)
    (hW : ∀ t∈Icc 0 h,t₀-t∈paddedWindow T (pad/2))
    (hpair : ∀ t s : ℝ,t₀+t∈paddedWindow T (pad/2) → t₀+s∈paddedWindow T (pad/2) → |t-s|≤d₀ →
      ∀ (x : Phase) (Y R : ℝ),d/4≤Y → d/4≤R →
      (markLaw E.f t₀ {z : Phase | ‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t z).1‖≤Y ∧
        ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s z).1‖≤R}).toReal/(Y^3*R^3)≤C₁*((d+|t-s|)^3)⁻¹)
    (K : ℕ) (hK : 2/d≤(2:ℝ)^K) (hK' : (2:ℝ)^K≤4/d)
    (x : Phase) (t s : ℝ) (ht : t∈Ioc 0 h) (hs : s∈Ioc 0 h) :
    let A := fun p : ℝ×Phase=>futureMatrixIntegrand E t₀ h d x p.2 p.1
    (∫ y,A (t,y) ∂markLaw E.f t₀)≤1+8*C₂*K ∧
    (∫ y,A (t,y)*A (s,y) ∂markLaw E.f t₀)≤64*C₂*((K:ℝ)+1)^2*((d+|t-s|)^3)⁻¹ := by
  have hf : BaseData T pad Cf cf E.f := by rw [← hET]; exact hE.data
  have hφ : ReferenceFlow T pad E.f E.φ := by rw [← hET]; exact hE.flow
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW t ht).1],by linarith [(hW t ht).2]⟩
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  let A := fun p : ℝ×Phase=>futureMatrixIntegrand E t₀ h d x p.2 p.1
  have hpre (t : ℝ) (ht : t∈Ioc 0 h) (R : ℝ) (hR : 0<R) :
      (μ {z : Phase | ‖(ref E.φ t₀ (-t) x).1-(ref E.φ t₀ (-t) z).1‖≤R}).toReal≤C₂*R^3 := by
    have htW : t₀+(-t)∈Icc (-pad/2) (T+pad/2) := ⟨by linarith [(hW t (Ioc_subset_Icc_self ht)).1],by linarith [(hW t (Ioc_subset_Icc_self ht)).2]⟩
    have hh := vp_box_marg T pad Cf cf E.f hf E.φ hφ hp hT t₀ ht₀ (-t) htW (ref E.φ t₀ (-t) x).1 R hR.le M hM hvel
    have hReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hh
    rw [ENNReal.toReal_ofReal (by positivity [hf.C_pos.le,sp_C0_nonneg])] at hReal
    have hEq : {z : Phase | ‖(ref E.φ t₀ (-t) x).1-(ref E.φ t₀ (-t) z).1‖≤R}=
        {z : Phase | ‖(ref E.φ t₀ (-t) z).1-(ref E.φ t₀ (-t) x).1‖≤R} := by ext z; change ‖(ref E.φ t₀ (-t) x).1-(ref E.φ t₀ (-t) z).1‖≤R ↔ ‖(ref E.φ t₀ (-t) z).1-(ref E.φ t₀ (-t) x).1‖≤R; rw [norm_sub_rev]
    rw [hEq]
    refine hReal.trans ?_
    have hc := hCfM
    calc
      _ = (Cf*M*sp_C0)*R^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  let X := fun z : Phase=>‖(ref E.φ t₀ (-t) x).1-(ref E.φ t₀ (-t) z).1‖
  let Y := fun z : Phase=>‖(ref E.φ t₀ (-s) x).1-(ref E.φ t₀ (-s) z).1‖
  have htW : t₀+(-t)∈paddedWindow T (pad/2) := by rw [← sub_eq_add_neg]; exact hW t (Ioc_subset_Icc_self ht)
  have hsW : t₀+(-s)∈paddedWindow T (pad/2) := by rw [← sub_eq_add_neg]; exact hW s (Ioc_subset_Icc_self hs)
  have hXm : Measurable X := (measurable_const.sub (RepulsiveChaos.tp_phi_continuous hE.flow (hW' t (Ioc_subset_Icc_self ht)) ht₀W).measurable.fst).norm
  have hYm : Measurable Y := (measurable_const.sub (RepulsiveChaos.tp_phi_continuous hE.flow (hW' s (Ioc_subset_Icc_self hs)) ht₀W).measurable.fst).norm
  have hsep : |t-s|≤h := abs_le.mpr ⟨by linarith [ht.1,ht.2,hs.1,hs.2],by linarith [ht.1,ht.2,hs.1,hs.2]⟩
  have hXY (r u : ℝ) (hr : d/4≤r) (hu : d/4≤u) :
      (μ {z | X z≤r ∧ Y z≤u}).toReal/(r^3*u^3)≤C₂*((d+|t-s|)^3)⁻¹ := by
    have hsep' : |-t-(-s)|=|t-s| := by rw [show -t-(-s)= -(t-s) by ring,abs_neg]
    have h := hpair (-t) (-s) htW hsW (by rw [hsep']; exact hsep.trans (hhd.trans (min_le_right _ _))) x r u hr hu
    rw [hsep'] at h
    exact h.trans (mul_le_mul_of_nonneg_right hC₁₂ (by positivity))
  have h := future_matrix_dyadic_moments μ d |t-s| C₂ hd hd1 (abs_nonneg _) (hsep.trans (hhd.trans (min_le_left _ _))) hC₂
    K hK hK' X Y hXm hYm (fun z=>norm_nonneg _) (fun z=>norm_nonneg _) (hpre t ht) (hpre s hs) hXY
  simpa only [A,futureMatrixIntegrand,RepulsiveChaos.tpClamp_of_mem (Ioc_subset_Icc_self ht),RepulsiveChaos.tpClamp_of_mem (Ioc_subset_Icc_self hs),X,Y] using h

end ChaosF.Proofs
