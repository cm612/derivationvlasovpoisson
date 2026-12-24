module
public import ChaosF.Section5.Proofs.FutureMatrixDominated
public import ChaosF.Section5.Proofs.FuturePriceMin

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter Finset ChaosF.S3

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Full-horizon integrand monotonicity in the past interval. -/
theorem future_actual_matrix_integral_mono {E : Env} {pad Cf cf t₀ h d l : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hh : 0<h)
    (hd : 0<d) (hW : ∀ t∈Icc 0 h,t₀-t∈paddedWindow E.T pad)
    (hl : l≤h) (x y : Phase) :
    0≤(∫ t in Ioc 0 l,futureMatrixIntegrand E t₀ h d x y t) ∧
    (∫ t in Ioc 0 l,futureMatrixIntegrand E t₀ h d x y t)≤
      ∫ t in Ioc 0 h,futureMatrixIntegrand E t₀ h d x y t := by
  let g := futureMatrixIntegrand E t₀ h d x y
  have hgm := future_matrix_integrand_meas hE ht₀ hh.le hW d
  have hm : Measurable (fun t : ℝ=>((x,y),t)) := measurable_const.prodMk measurable_id
  have hcomp := hgm.comp hm
  have hgm' : Measurable g := by
    exact hcomp
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) h)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have hi : Integrable g (volume.restrict (Ioc 0 h)) :=
    visit_integrable_bounded (volume.restrict (Ioc 0 h)) g hgm' (d^3)⁻¹
      (future_matrix_integrand_bounds E t₀ h d hd x y)
  exact ⟨integral_nonneg fun t=>(future_matrix_integrand_bounds E t₀ h d hd x y t).1,
    setIntegral_mono_set hi (Eventually.of_forall fun t=>(future_matrix_integrand_bounds E t₀ h d hd x y t).1)
      (Eventually.of_forall fun t ht=>⟨ht.1,ht.2.trans hl⟩)⟩

set_option maxHeartbeats 600000 in
/-- The actual interval Bker is dominated by the full nominal past
horizon at the endpoint, in either reference orientation. -/
theorem future_actual_matrix {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h)
    (hd : 0<I.d) (back : Bool) (x y : Phase)
    (hW : ∀ t∈Icc 0 I.h,I.b-t∈paddedWindow E.T pad) :
    0≤I.Bker E back I.d x y ∧ I.Bker E back I.d x y≤
      futureMatrixKernel E I.b I.h I.d (charge N) (I.path E back I.b x) (I.path E back I.b y) := by
  let X := I.path E back I.b x
  let Y := I.path E back I.b y
  let f := fun u => (max I.d ‖(I.path E back u x).1-(I.path E back u y).1‖ ^ 3)⁻¹
  let g := futureMatrixIntegrand E I.b I.h I.d X Y
  have hq : 0≤charge N := by unfold charge; positivity
  have hp := hE.data.pad_pos
  have hb : I.b∈paddedWindow E.T pad := by
    exact ⟨by linarith [hI.start,hI.order],by linarith [hI.stop]⟩
  have hwin (u : ℝ) (hu : u∈Icc I.a I.b) : u∈paddedWindow E.T pad :=
    ⟨by linarith [hI.start,hu.1],by linarith [hI.stop,hu.2]⟩
  have hf : I.from' back∈Icc I.a I.b := by cases back <;> simp [Step.from',hI.order]
  have hg (t : ℝ) (ht : t∈Icc 0 (I.b-I.a)) : g t=f (I.b-t) := by
    have ht' : t∈Icc 0 I.h := ⟨ht.1,ht.2.trans hI.length⟩
    have hu : I.b-t∈Icc I.a I.b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have he (z : Phase) : ref E.φ I.b (-RepulsiveChaos.tpClamp I.h t) (I.path E back I.b z)=I.path E back (I.b-t) z := by
      rw [RepulsiveChaos.tpClamp_of_mem ht']
      unfold ref Step.path
      rw [← sub_eq_add_neg,hE.flow.comp _ (hwin _ hu) _ hb _ (hwin _ hf) z]
    simp only [g,f,futureMatrixIntegrand,X,Y,he]
  have heq : (∫ u in I.a..I.b,f u)=∫ t in Ioc 0 (I.b-I.a),g t := by
    have he := intervalIntegral.integral_comp_sub_left f I.b (a:=0) (b:=I.b-I.a)
    rw [sub_zero,show I.b-(I.b-I.a)=I.a by ring] at he
    rw [← he,← intervalIntegral.integral_of_le (sub_nonneg.mpr hI.order)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (sub_nonneg.mpr hI.order)] at ht
    exact (hg t ht).symm
  have hmono := future_actual_matrix_integral_mono (E:=E) (t₀:=I.b) (h:=I.h) (d:=I.d) (l:=I.b-I.a) hE hb hh hd hW hI.length X Y
  unfold Step.Bker futureMatrixKernel
  change 0≤charge N/I.h*(∫ u in I.a..I.b,f u) ∧
    charge N/I.h*(∫ u in I.a..I.b,f u)≤charge N/I.h*(∫ t in Ioc 0 I.h,g t)
  rw [heq]
  exact ⟨mul_nonneg (div_nonneg hq hh.le) hmono.1,
    mul_le_mul_of_nonneg_left hmono.2 (div_nonneg hq hh.le)⟩
end ChaosF.Proofs
