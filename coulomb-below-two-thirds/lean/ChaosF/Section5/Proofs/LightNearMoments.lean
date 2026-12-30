module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightNearCover

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

set_option maxHeartbeats 700000 in
/-- Both components of the actual clipped near vector satisfy the
same first and second moment bounds, uniformly over receiving maps. -/
theorem light_near_component_moments {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (hε : 0 < E.ε N) (hpad : I.h < pad) (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M)
    (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hm : Measurable (Function.uncurry (coefAbsImpulse E N Cf I.h I.b)))
    (hmom : ∀ z,∫ y,(coefAbsImpulse E N Cf I.h I.b z y)^2 ∂(RepulsiveChaos.markLaw E.f I.b) ≤ C₀*logScale N^3*charge N^2*I.h) :
    let U := lightNearClipped χ E I back M
    let c := max 1 CM
    let μ := RepulsiveChaos.markLaw E.f I.b
    ∀ z, (∫ y,‖U z y‖ ∂μ) ≤ c*(12*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)*charge N*I.h^2 ∧
      (∫ y,‖U z y‖^2 ∂μ) ≤ c^2*C₀*logScale N^3*charge N^2*I.h := by
  intro U c μ z
  obtain ⟨hh,_,_,hq,_,_,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have hh' : 0 < I.h := hI.1.symm ▸ hh
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hcW : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hb).1
  let V := fun y=>c*coefNearAbs χ E N I.h (4*I.h) I.b z y
  let W := fun y=>c*coefAbsImpulse E N Cf I.h I.b z y
  have hV (y : Phase) := coef_near_abs_le (d:=4*I.h) hχ hE hε hh' (by positivity) hb hcW z y
  have hW (y : Phase) := coef_abs_bound hE hε hh' hb hcW z y
  have hV0 (y : Phase) : 0 ≤ V y := mul_nonneg hc (hV y).1
  have hW0 (y : Phase) : 0 ≤ W y := mul_nonneg hc (hW y).1
  have hVW (y : Phase) : V y ≤ W y := mul_le_mul_of_nonneg_left (hV y).2 hc
  have hUB (y : Phase) : ‖U z y‖ ≤ V y := (light_near_clipped_bound hχ hE hN I ht hh' hε hpad back M hM z y).2
  let b := c*(charge N*(2/(E.ε N)^2*I.h)+2*Cf*charge N*I.h)
  have hWb (y : Phase) : W y ≤ b := mul_le_mul_of_nonneg_left (hW y).2 hc
  have hVm : Measurable V := by
    have hMnear := coef_near_abs_meas (d:=4*I.h) hχ hE hε hh' hb hcW
    have hMnear' := hMnear.comp (show Measurable (fun y : Phase=>(z,y)) from measurable_const.prodMk measurable_id)
    exact measurable_const.mul hMnear'
  have hWm : Measurable W := by
    have hMfull := hm.comp (show Measurable (fun y : Phase=>(z,y)) from measurable_const.prodMk measurable_id)
    exact measurable_const.mul hMfull
  have hVi : Integrable V μ := visit_integrable_bounded μ _ hVm b (fun y=>⟨hV0 y,(hVW y).trans (hWb y)⟩)
  have hWi : Integrable (fun y=>W y^2) μ := visit_integrable_bounded μ _ (hWm.pow_const 2) (b^2)
    (fun y=>⟨sq_nonneg _,pow_le_pow_left₀ (hW0 y) (hWb y) 2⟩)
  constructor
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hVi (ae_of_all _ hUB)).trans ?_
    unfold V
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (coef_near_abs_mean hχ hE hε hh' (by positivity : 0 < 4*I.h) hb hcW z) hc).trans_eq (by ring)
  · calc
      _ ≤ ∫ y,W y^2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) hWi
        (ae_of_all _ fun y=>pow_le_pow_left₀ (norm_nonneg _) ((hUB y).trans (hVW y)) 2)
      _ = c^2*(∫ y,(coefAbsImpulse E N Cf I.h I.b z y)^2 ∂μ) := by unfold W; simp_rw [mul_pow,integral_const_mul]
      _ ≤ c^2*(C₀*logScale N^3*charge N^2*I.h) := mul_le_mul_of_nonneg_left (hmom z) (sq_nonneg _)
      _ = _ := by ring

end ChaosF.Proofs
