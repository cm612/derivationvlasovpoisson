module
public import ChaosF.Section5.Proofs.FutureMatrixProjection

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S3

/-- A past matrix edge attached to a future encounter has improved
cap q/(h d² max(d/h, relative speed at zero)). Both the low-speed
trivial cap and the high-speed co-moving projection are included. -/
theorem future_matrix_hit_cap {E : Env} {pad Cf cf t₀ h τ d q r : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad)
    (hh : 0<h) (hτ : 0≤τ) (hd : 0<d) (hq : 0≤q) (hr : 0≤r) (hrd : r≤d/h)
    (hW : ∀ t∈Icc (-h) τ,t₀+t∈paddedWindow E.T pad)
    (hsmall₁ : Cf*(h+τ)≤1/16) (hsmall₂ : Cf*(h+τ)^2≤1/16)
    (x y : Phase) (s : ℝ) (hs : s∈Icc 0 τ)
    (hHit : ‖(ref E.φ t₀ s x).1-(ref E.φ t₀ s y).1‖≤r) :
    futureMatrixKernel E t₀ h d q x y≤16*q/(h*d^2*max (d/h) ‖x.2-y.2‖) := by
  let X := fun t=> (ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1
  let V := fun t=> (ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2
  let F := fun t=>RepulsiveChaos.E E.f (t₀+t) (ref E.φ t₀ t x).1-RepulsiveChaos.E E.f (t₀+t) (ref E.φ t₀ t y).1
  let w := ‖x.2-y.2‖
  have hV0 : V 0=x.2-y.2 := by unfold V; simp only [ref,add_zero,hE.flow.self t₀ ht₀ x,hE.flow.self t₀ ht₀ y]
  have hW' (t : ℝ) (ht : t∈Icc 0 h) : t₀-t∈paddedWindow E.T pad := by
    rw [sub_eq_add_neg]; apply hW; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  by_cases hw : w≤d/h
  · rw [max_eq_left hw]
    have hcap := (future_matrix_kernel_facts hE ht₀ hh hW' hd hq).2.2 x y
    refine hcap.2.trans ?_
    have ht : h*d^2*(d/h)=d^3 := by field_simp
    rw [ht]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hw' : d/h≤w := le_of_not_ge hw
    have hwpos : 0<w := (div_pos hd hh).trans_le hw'
    rw [max_eq_right hw']
    have hXd (t : ℝ) (ht : t∈Icc (-h) τ) : HasDerivAt X (V t) t :=
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) x)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) y))
    have hVd (t : ℝ) (ht : t∈Icc (-h) τ) : HasDerivAt V (F t) t :=
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) x)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (sp_ref_deriv E.T pad E.f E.φ hE.flow t₀ t ht₀ (hW t ht) y))
    have hFb (t : ℝ) (ht : t∈Icc (-h) τ) : ‖F t‖≤Cf*‖X t‖ :=
      sp_E_lip E.T pad Cf cf E.f hE.data (t₀+t) (hW t ht) _ _
    have hstab : ∀ t∈Icc (-h) τ,‖V t-V 0‖≤w/4 :=
      future_matrix_speed (X:=X) (V:=V) (F:=F) (a:=-h) (b:=τ) (o:=0) (t:=s)
        Cf r w ⟨by linarith,hτ⟩ ⟨by linarith [hs.1],hs.2⟩ hE.data.C_pos.le
        (by convert hsmall₁ using 1; ring) (by convert hsmall₂ using 1; ring) hr hwpos (hrd.trans hw')
        hXd hVd hFb hHit (by rw [hV0])
    have htSub : Icc (-h) 0⊆Icc (-h) τ := Icc_subset_Icc_right hτ
    have hVc : ContinuousOn V (Icc (-h) 0) := fun t ht=>(hVd t (htSub ht)).continuousAt.continuousWithinAt
    have hproj := future_matrix_projection (X:=X) (V:=V) (a:=-h) (b:=0) (by linarith) d hd (V 0)
      (by rw [hV0]; exact hwpos) (fun t ht=>hXd t (htSub ht)) hVc (fun t ht=>by rw [hV0] at *; exact hstab t (htSub ht))
    let G := fun t : ℝ=>((max d ‖X t‖)^3)⁻¹
    have hEq : (∫ t in Ioc 0 h,futureMatrixIntegrand E t₀ h d x y t)=∫ t in (-h)..0,G t := by
      rw [← intervalIntegral.integral_of_le hh.le]
      calc
        _ = ∫ t in (0:ℝ)..h,G (-t) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hh.le] at ht
          simp only [futureMatrixIntegrand,RepulsiveChaos.tpClamp_of_mem ht,G,X]
        _ = _ := by simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (a:=(0:ℝ)) (b:=h) (f:=G))
    unfold futureMatrixKernel
    rw [hEq]
    have hh' : (∫ t in (-h)..0,G t)≤16/(w*d^2) := by simpa only [G,hV0,w] using hproj
    exact (mul_le_mul_of_nonneg_left hh' (div_nonneg hq hh.le)).trans_eq (by ring)

end ChaosF.Proofs
