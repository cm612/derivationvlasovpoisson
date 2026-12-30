module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CoefClassDefs

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem coef_near_kernel_moments {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) (hN : 2 ≤ N) {t : ℝ}
    (htW : t∈paddedWindow E.T pad) (hcW : t-scH N∈paddedWindow E.T pad)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hm : Measurable (Function.uncurry (coefAbsImpulse E N Cf (scH N) t)))
    (hmom : ∀ x,∫ y,(coefAbsImpulse E N Cf (scH N) t x y)^2 ∂(RepulsiveChaos.markLaw E.f t) ≤ C₀*logScale N^3*charge N^2*scH N) :
    let c := max 1 CM
    let A := c*(3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf)
    let D := c^2*C₀
    let W := coefNearKernel χ E N Cf CM t
    let s := tStar N+coefExteriorCap Cf CM N
    let μ := RepulsiveChaos.markLaw E.f t
    Measurable (Function.uncurry W) ∧ (∀ x y,0 ≤ W x y ∧ W x y ≤ s) ∧ (∀ x y,W x y=W y x) ∧
      (∀ x,∫ y,W x y ∂μ ≤ A*charge N*scH N*scd N) ∧
      (∀ x,∫ y,W x y^2 ∂μ ≤ D*logScale N^3*charge N^2*scH N) := by
  intro c A D W s μ
  let h := scH N
  let d := scd N
  let L := logScale N
  let q := charge N
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have hCf := hE.data.C_pos
  obtain ⟨hh,_,hd,hq,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  obtain ⟨hts,_,_⟩ := coef_large_scales N hN
  have hs : 0 < s := by unfold s coefExteriorCap; positivity
  have hA : 0 ≤ A := mul_nonneg hc.le (mul_nonneg (by unfold RepulsiveChaos.ballVol; positivity) (RepulsiveChaos.rhoBound_nonneg hCf.le))
  have hD : 0 < D := by unfold D; positivity
  have hL : 1 ≤ L := mid_logScale_one_le N hN
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t htW).1
  let U := fun x y=>c*coefNearAbs χ E N h d t x y
  have hUm : Measurable (Function.uncurry U) := measurable_const.mul (coef_near_abs_meas hχ hE hε hh htW hcW)
  have hWm : Measurable (Function.uncurry W) := measurable_const.min hUm
  have hUl (x y : Phase) := coef_near_abs_le hχ hE hε hh hd htW hcW x y
  have hU0 (x y : Phase) : 0 ≤ U x y := mul_nonneg hc.le (hUl x y).1
  have hWb (x y : Phase) : 0 ≤ W x y ∧ W x y ≤ s := ⟨le_min hs.le (hU0 x y),min_le_left _ _⟩
  have hWle (x y : Phase) : W x y ≤ U x y := min_le_right _ _
  have hWs (x y : Phase) : W x y=W y x := by unfold W coefNearKernel; rw [coef_near_abs_symm]
  let m₁ := A*q*h*d
  let m₂ := D*L^3*q^2*h
  have hm₁0 : 0 ≤ m₁ := by unfold m₁; positivity
  have hm₂0 : 0 ≤ m₂ := by unfold m₂; positivity
  have hb (x y : Phase) : U x y ≤ c*(q*(2/(E.ε N)^2*h)+2*Cf*q*h) :=
    mul_le_mul_of_nonneg_left ((hUl x y).2.trans (coef_abs_bound hE hε hh htW hcW x y).2) hc.le
  have hUi (x : Phase) : Integrable (U x) μ := by
    have hmeas : Measurable (U x) := by
      have he := hUm.comp (show Measurable (fun y : Phase=>(x,y)) from measurable_const.prodMk measurable_id)
      exact he
    exact visit_integrable_bounded μ _ hmeas _ (fun y=>⟨hU0 x y,hb x y⟩)
  have hmean (x : Phase) : ∫ y,W x y ∂μ ≤ m₁ := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun y=>(hWb x y).1) (hUi x) (ae_of_all _ fun y=>hWle x y)).trans ?_
    unfold U
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (coef_near_abs_mean hχ hE hε hh hd htW hcW x) hc.le).trans_eq (by unfold m₁ A; ring)
  have hsecond (x : Phase) : ∫ y,W x y^2 ∂μ ≤ m₂ := by
    let V := coefAbsImpulse E N Cf h t
    have hV (y : Phase) := coef_abs_bound hE hε hh htW hcW x y
    have hVm : Measurable (V x) := by
      have he := hm.comp (show Measurable (fun y : Phase=>(x,y)) from measurable_const.prodMk measurable_id)
      exact he
    have hVi : Integrable (fun y=>(c*V x y)^2) μ :=
      visit_integrable_bounded μ _ ((measurable_const.mul hVm).pow_const 2) _ (fun y=>⟨sq_nonneg _,
        pow_le_pow_left₀ (mul_nonneg hc.le (hV y).1) (mul_le_mul_of_nonneg_left (hV y).2 hc.le) 2⟩)
    calc
      _ ≤ ∫ y,(c*V x y)^2 ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) hVi
        (ae_of_all _ fun y=>pow_le_pow_left₀ (hWb x y).1 ((hWle x y).trans (mul_le_mul_of_nonneg_left (hUl x y).2 hc.le)) 2)
      _ = c^2*(∫ y,V x y^2 ∂μ) := by simp_rw [mul_pow,integral_const_mul]
      _ ≤ c^2*(C₀*L^3*q^2*h) := mul_le_mul_of_nonneg_left (hmom x) (sq_nonneg _)
      _ = _ := by unfold m₂ D; ring
  exact ⟨hWm,hWb,hWs,hmean,hsecond⟩

end ChaosF.Proofs
