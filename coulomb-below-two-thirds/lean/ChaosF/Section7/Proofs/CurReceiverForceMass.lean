module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Setting.Basic
public import RepulsiveChaos.Step.Exterior.Mean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory RepulsiveChaos

/-- Raw force moments for any measurable Coulomb exterior truncation.
The second moment integrates the fourth-power tail, not the square
of its pointwise cap. -/
theorem cur_receiver_force_mass {T pad C c : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (K : Pos→Pos) (hKm : Measurable K) (r : ℝ) (hr : 0<r)
    (hcap : ∀ x,‖K x‖≤16/r^2)
    (hpoint : ∀ x,‖K x‖≤(‖x‖^2)⁻¹) (hzero : ∀ x,‖x‖≤r/4→K x=0)
    (z : Pos) :
    (∫ w : Phase,‖K (z-w.1)‖ ∂markLaw f t)≤rhoBound C c*(3*ballVol)+1 ∧
    (∫ w : Phase,‖K (z-w.1)‖^2 ∂markLaw f t)≤12*rhoBound C c*ballVol/r := by
  classical
  let ρ := CoulombCutoff.spatialDensity f t
  let M := rhoBound C c
  have hM : 0≤M := rhoBound_nonneg hf.C_pos.le
  have hρ0 := fun y : Pos=>dns_spatial_nonneg hf.toDensData ht y
  have hρb := fun y : Pos=>dns_spatial_le hf.toDensData ht y
  have hρi := dns_spatial_integrable hf.toDensData ht
  have hρmass := dns_spatial_integral hf.toDensData ht
  have hB (x : Pos) : ‖‖K x‖‖≤16/r^2 := by rw [norm_norm]; exact hcap x
  have hB₂ (x : Pos) : ‖‖K x‖^2‖≤(16/r^2)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcap x) 2
  have h₁ := dns_phaseLaw_mean hf.toDensData ht z hKm.norm hB
  have h₂ := dns_phaseLaw_mean hf.toDensData ht z (hKm.norm.pow_const 2) hB₂
  change (∫ w : Phase,‖K (z-w.1)‖ ∂phaseLaw f t)≤_ ∧ (∫ w : Phase,‖K (z-w.1)‖^2 ∂phaseLaw f t)≤_
  rw [h₁, h₂]
  simp only [smul_eq_mul]
  let A := fun x : Pos=>if ‖x‖≤1 then (‖x‖^2)⁻¹ else 0
  let B := fun x : Pos=>if r/4<‖x‖ then (‖x‖^4)⁻¹ else 0
  have hAi : Integrable A := integrable_inv_sq_ball 1
  have hBi : Integrable B := integrable_inv_fourth_tail (r:=r/4) (by positivity)
  have hAi' : (∫ y,A (z-y))=3*ballVol := by
    rw [integral_sub_left_eq_self (μ:=volume) A z]
    unfold A
    rw [integral_inv_sq_ball zero_le_one]
    ring
  have hBi' : (∫ y,B (z-y))=3*ballVol*(r/4)⁻¹ := by
    rw [integral_sub_left_eq_self (μ:=volume) B z]
    unfold B
    exact integral_inv_fourth_tail (by positivity)
  have hA (x : Pos) : ‖K x‖≤A x+1 := by
    unfold A
    by_cases hx : ‖x‖≤1
    · rw [ite_eq_left hx]; linarith [hpoint x]
    · rw [ite_eq_right hx,zero_add]
      exact (hpoint x).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_ge hx)))
  have hB' (x : Pos) : ‖K x‖^2≤B x := by
    unfold B
    by_cases hx : r/4<‖x‖
    · rw [ite_eq_left hx]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpoint x) 2).trans_eq (by rw [inv_pow]; congr 1; ring)
    · rw [ite_eq_right hx,hzero x (le_of_not_gt hx),norm_zero]
      norm_num
  refine ⟨?_,?_⟩
  · have hI₁ : Integrable (fun y=>M*A (z-y)) := (hAi.comp_sub_left z).const_mul M
    have hval : (∫ y,M*A (z-y)+ρ y)=M*(3*ballVol)+1 := by
      calc
        _ = (∫ y,M*A (z-y))+(∫ y,ρ y) := by exact integral_add hI₁ hρi
        _ = _ := by rw [integral_const_mul,hAi',hρmass]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y=>mul_nonneg (hρ0 y) (norm_nonneg _)) (hI₁.add hρi)
      (ae_of_all _ fun y=>?_)).trans_eq hval
    have hA0 : 0≤A (z-y) := by unfold A; split <;> positivity
    have hh := mul_le_mul_of_nonneg_left (hA (z-y)) (hρ0 y)
    have hh' := mul_le_mul_of_nonneg_right (hρb y) hA0
    change ρ y*‖K (z-y)‖≤M*A (z-y)+ρ y
    change ρ y*‖K (z-y)‖≤ρ y*(A (z-y)+1) at hh
    change ρ y*A (z-y)≤M*A (z-y) at hh'
    nlinarith only [hh,hh']
  · have hI₂ : Integrable (fun y=>M*B (z-y)) := (hBi.comp_sub_left z).const_mul M
    refine (integral_mono_of_nonneg (ae_of_all _ fun y=>mul_nonneg (hρ0 y) (sq_nonneg _)) hI₂
      (ae_of_all _ fun y=>mul_le_mul (hρb y) (hB' (z-y)) (sq_nonneg _) hM)).trans_eq ?_
    rw [integral_const_mul,hBi']
    field_simp
    ring

/-- Compactly supported inverse-square force mass, uniform over the
centre. Used for the absolute remainder between the two exterior
cutoffs. -/
theorem cur_receiver_near_mass {T pad C c : ℝ} {f : ℝ→Phase→ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t∈paddedWindow T pad)
    (K : Pos→Pos) (hKm : Measurable K) (R A M : ℝ) (hR : 0≤R) (hA : 0≤A)
    (hcap : ∀ x,‖K x‖≤M) (hpoint : ∀ x,‖K x‖≤A*(‖x‖^2)⁻¹)
    (hzero : ∀ x,R<‖x‖→K x=0) (z : Pos) :
    (∫ w : Phase,‖K (z-w.1)‖ ∂markLaw f t)≤
      A*rhoBound C c*(3*ballVol)*R := by
  classical
  have hB (x : Pos) : ‖‖K x‖‖≤M := by rw [norm_norm]; exact hcap x
  have h := dns_phaseLaw_mean hf.toDensData ht z hKm.norm hB
  change (∫ w : Phase,‖K (z-w.1)‖ ∂phaseLaw f t)≤_
  rw [h]
  simp only [smul_eq_mul]
  let Q := fun x : Pos=>if ‖x‖≤R then (‖x‖^2)⁻¹ else 0
  have hQi : Integrable Q := integrable_inv_sq_ball R
  have hQi' : (∫ y,Q (z-y))=3*ballVol*R := by
    rw [integral_sub_left_eq_self (μ:=volume) Q z]
    unfold Q
    rw [integral_inv_sq_ball hR]
  have hM : 0≤rhoBound C c := rhoBound_nonneg hf.C_pos.le
  have hQ (x : Pos) : ‖K x‖≤A*Q x := by
    unfold Q
    by_cases hx : ‖x‖≤R
    · rw [ite_eq_left hx]; exact hpoint x
    · rw [ite_eq_right hx,hzero x (lt_of_not_ge hx),norm_zero,mul_zero]
  have hI : Integrable (fun y=>A*rhoBound C c*Q (z-y)) := (hQi.comp_sub_left z).const_mul _
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun y=>mul_nonneg (dns_spatial_nonneg hf.toDensData ht y) (norm_nonneg _)) hI
    (ae_of_all _ fun y=>?_)).trans_eq ?_
  · have hh := mul_le_mul (dns_spatial_le hf.toDensData ht y) (hQ (z-y)) (norm_nonneg _) hM
    exact hh.trans_eq (by ring)
  · rw [integral_const_mul,hQi']
    ring

end ChaosF.Proofs
