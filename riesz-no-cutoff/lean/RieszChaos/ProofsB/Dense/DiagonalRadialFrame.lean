module

public import RieszChaos.ProofsB.Dense.DiagonalRelative
public import RieszChaos.ProofsB.Dense.DiagonalRadialDefs
public import RieszChaos.ProofsB.Dense.DiagonalTimeIntegral
public import RieszChaos.ProofsB.Dense.RelativeLagTonelli

/-! # The radial (L^2) bound on the retained initial phase cells -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1700000 in
/-- On one velocity block the (L^2) radial accumulated force, weighted
by the squared score aperture, costs (O(t ξ^7log m)). All constraints
on the retained set are in physical coordinates at the earlier time. -/
theorem dense_diagonal_radial_frame_on {τ : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase}
    (hComp : ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, ∀ z : Phase, Φ t s (Φ s 0 z) = Φ t 0 z)
    (hPush : ∀ s ∈ Icc 0 τ, MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
    (hp : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)))
    {m ξ t R F : ℝ} (hm : 2 ≤ m) (hξ : 0<ξ) (hξ1 : ξ ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (htτ : 2*t ≤ τ) (hR : 0 ≤ R) (hF : 0 ≤ F) (v₀ : Pos)
    [SFinite (vlasovMeasure f 0)]
    (hSf : ∀ s∈Ioc 0 t, SFinite (vlasovMeasure f s))
    (hfm : ∀ s∈Ioc 0 t, Measurable (f s))
    (hΦm : Measurable (fun z : (ℝ×ℝ)×Phase => Φ z.1.1 z.1.2 z.2))
    (U : Set (Phase×Phase)) (hU : MeasurableSet U)
    (hcell : ∀ p∈U,∀ s∈Ioc 0 t, let q := densePairFlow Φ s 0 p
      q.1.1∈closedBall (0:Pos) R ∧ q.1.2∈closedBall v₀ (2*ξ) ∧
        q.2.2-q.1.2∈ball (0:Pos) (4*ξ))
    (hbound : ∀ s∈Ioc 0 t,∀ z : Phase,f s z ≤ F) :
    let d := (m^4)⁻¹
    (∫⁻ p in U, ENNReal.ofReal (ξ^2) *
      (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ h in Ioc (0:ℝ) t,
        ENNReal.ofReal (denseRadial d (densePairFlow Φ s 0 p) *
          denseRadial d (densePairFlow Φ (s+h) 0 p)))
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))  ≤ 
      ENNReal.ofReal (F^2)*ENNReal.ofReal ((8*648*224)*Real.pi^2*tbW^2*R^3*t*ξ^7*Real.log m) := by
  let d := (m^4)⁻¹
  let μ := ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).restrict U
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) t)
  let X := closedBall (0:Pos) R
  let V := closedBall v₀ (2*ξ)
  let W := ball (0:Pos) (4*ξ)
  let S : Set (Phase×Phase) := {p | p.1.1∈X ∧ p.1.2∈V ∧ p.2.2-p.1.2∈W}
  let G (s h : ℝ) (p : Phase×Phase) :=
    ENNReal.ofReal (denseRadial d p*denseRadial d (densePairFlow Φ (s+h) s p))
  let Q (s h : ℝ) (p : Phase×Phase) :=
    ENNReal.ofReal (denseRadial d (densePairFlow Φ s 0 p) *
      denseRadial d (densePairFlow Φ (s+h) 0 p))
  have hPM : Measurable (fun z : (ℝ×ℝ)×(Phase×Phase) => densePairFlow Φ z.1.1 z.1.2 z.2) := by
    exact (hΦm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hΦm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hQ : Measurable (fun z : (ℝ×ℝ)×(Phase×Phase)=>Q z.1.1 z.1.2 z.2) := by
    let E := (ℝ×ℝ)×(Phase×Phase)
    have h1 : Measurable (fun z : E=>((z.1.1,(0:ℝ)),z.2)) := by fun_prop
    have h2 : Measurable (fun z : E=>((z.1.1+z.1.2,(0:ℝ)),z.2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((dense_radial_measurable d).comp (hPM.comp h1)).mul
        ((dense_radial_measurable d).comp (hPM.comp h2)))
  have hG : Measurable (fun z : (ℝ×ℝ)×(Phase×Phase)=>G z.1.1 z.1.2 z.2) := by
    let E := (ℝ×ℝ)×(Phase×Phase)
    have h3 : Measurable (fun z : E=>((z.1.1+z.1.2,z.1.1),z.2)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      (((dense_radial_measurable d).comp measurable_snd).mul
        ((dense_radial_measurable d).comp (hPM.comp h3)))
  have hS : MeasurableSet S :=
    (isClosed_closedBall.measurableSet.preimage (measurable_fst.comp measurable_fst)).inter
      ((isClosed_closedBall.measurableSet.preimage (measurable_snd.comp measurable_fst)).inter
        (isOpen_ball.measurableSet.preimage
          ((measurable_snd.comp measurable_snd).sub (measurable_snd.comp measurable_fst))))
  have hτ (s h : ℝ) (hs : s∈Ioc 0 t) (hh : h∈Ioc 0 t) :
      s∈Icc 0 τ ∧ s+h∈Icc 0 τ := by
    exact ⟨⟨hs.1.le,by linarith [hs.2]⟩,⟨by linarith [hs.1,hh.1],by linarith [hs.2,hh.2]⟩⟩
  have hstep (s h : ℝ) (hs : s∈Ioc 0 t) (hh : h∈Ioc 0 t) :
      (∫⁻ p,Q s h p ∂μ)  ≤  ENNReal.ofReal (F^2)*(∫⁻ p in S,G s h p) := by
    have hwin := hτ s h hs hh
    have he : Q s h = G s h ∘ densePairFlow Φ s 0 := by
      funext p
      simp only [Q,G,densePairFlow,Function.comp_apply]
      rw [hComp (s+h) hwin.2 s hwin.1,
          hComp (s+h) hwin.2 s hwin.1]
    rw [he]
    haveI := hSf s hs
    have hsCell : ∀ p∈U,(Φ s 0 p.1,Φ s 0 p.2)∈S := fun p hp=>hcell p hp s hs
    have hspan : Measurable (fun p : Phase×Phase=>((s,h),p)) :=
      measurable_const.prodMk measurable_id
    have hGs : Measurable (G s h) := by
      change Measurable ((fun p : (ℝ×ℝ)×(Phase×Phase)=>G p.1.1 p.1.2 p.2) ∘
        (fun p : Phase×Phase=>((s,h),p)))
      exact hG.comp hspan
    exact dense_diagonal_pair_transport_of_preserving (s:=s) (F:=F) (U:=U) (V:=S) (G:=G s h)
      hF (hPush s hwin.1) hU hS hsCell (hfm s hs)
      (fun p _=>⟨hbound s hs p.1,hbound s hs p.2⟩) hGs
  have htmeas (V : (ℝ×ℝ)×(Phase×Phase)→ℝ≥0∞) (hV : Measurable V) :
      Measurable (fun p : Phase×Phase=>∫⁻ s,∫⁻ h,V ((s,h),p) ∂ν ∂ν) := by
    have hh : Measurable (fun p : ((Phase×Phase)×ℝ)×ℝ=>V ((p.1.2,p.2),p.1.1)) := by
      exact hV.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
    have hf : Measurable (fun p : (Phase×Phase)×ℝ=>∫⁻ h,V ((p.2,h),p.1) ∂ν) :=
      hh.lintegral_prod_right'
    exact hf.lintegral_prod_right'
  -- Move the two times outside the retained initial cells and back
  -- inside the retained physical cells after the sectional comparison.
  have hbound' :
      (∫⁻ p,∫⁻ s,∫⁻ h,Q s h p ∂ν ∂ν ∂μ) ≤
        ENNReal.ofReal (F^2) * (∫⁻ p in S,∫⁻ s,∫⁻ h,G s h p ∂ν ∂ν) := by
    apply dense_ordered_pair_integral_le ν ν μ ((volume : Measure (Phase×Phase)).restrict S)
      _ _ hQ hG
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    exact hstep s h hs hh
  have hraw : ENNReal.ofReal (ξ^2)*(∫⁻ p in S,∫⁻ s,∫⁻ h,G s h p ∂ν ∂ν) ≤
      ENNReal.ofReal ((8*648*224)*Real.pi^2*tbW^2*R^3*t*ξ^7*Real.log m) := by
    rw [dense_diagonal_relative isClosed_closedBall.measurableSet
      isClosed_closedBall.measurableSet isOpen_ball.measurableSet
      (htmeas _ hG)]
    let P (y v w z : Pos) (s h : ℝ) := G s h ((y,v),(y+z,v+w))
    have hP (y v : Pos) : Measurable (fun p : (ℝ×ℝ)×(Pos×Pos) =>
        P y v p.2.1 p.2.2 p.1.1 p.1.2) := by
      have hm : Measurable (fun p : (ℝ×ℝ)×(Pos×Pos)=>
        (p.1,((y,v),(y+p.2.2,v+p.2.1)))) := by fun_prop
      change Measurable ((fun p : (ℝ×ℝ)×(Phase×Phase)=>G p.1.1 p.1.2 p.2) ∘
        (fun p : (ℝ×ℝ)×(Pos×Pos)=>(p.1,((y,v),(y+p.2.2,v+p.2.1)))))
      exact hG.comp hm
    have hlocal (y v : Pos) : (∫⁻ w in W,∫⁻ z : Pos,∫⁻ s,∫⁻ h,P y v w z s h ∂ν ∂ν) =
        ∫⁻ s,∫⁻ w,∫⁻ h,∫⁻ z : Pos,P y v w z s h ∂volume ∂ν ∂((volume : Measure Pos).restrict W) ∂ν := by
      exact dense_relative_lag_tonelli ν ν ((volume : Measure Pos).restrict W) volume _ (hP y v)
    have hh : (fun y : Pos=>∫⁻ v in V,∫⁻ w in W,∫⁻ z : Pos,∫⁻ s,∫⁻ h,
        P y v w z s h ∂ν ∂ν) =
        fun y : Pos=>∫⁻ v in V,∫⁻ s,∫⁻ w,∫⁻ h,∫⁻ z : Pos,P y v w z s h
          ∂volume ∂ν ∂((volume : Measure Pos).restrict W) ∂ν := by
      funext y
      exact lintegral_congr (hlocal y)
    rw [hh]
    have hRad : ∀ y v w z s h, P y v w z s h =
        ENNReal.ofReal (((d+‖z‖)^2 *
          (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹) := by
      intro y v w z s h
      unfold P G denseRadial densePairFlow
      simp only [show y-(y+z) = -z by abel, norm_neg, ← mul_inv]
      rw [norm_sub_rev]
    simp_rw [hRad]
    have HR := dense_diagonal_seven_power_of_convolution hp m ξ t R hm hξ hξ1 ht ht1 htτ hR v₀
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at HR
    exact HR
  change (∫⁻ p,ENNReal.ofReal (ξ^2)*(∫⁻ s,∫⁻ h,Q s h p ∂ν ∂ν) ∂μ)  ≤  _
  rw [lintegral_const_mul _ (htmeas _ hQ)]
  exact (mul_le_mul' le_rfl hbound').trans (by
    rw [← mul_assoc,mul_comm (ENNReal.ofReal (ξ^2)),mul_assoc]
    exact mul_le_mul' le_rfl hraw)

set_option maxHeartbeats 400000 in
theorem dense_diagonal_radial_frame {α T L : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hT : 0<T) (H : IsVlasovFrame α T f Φ)
    (hL : 0 ≤ L)
    (hlip : ∀ s∈profileTimeInterval T,∀ z z' : Phase,
      ‖rieszField α f s z.1-rieszField α f s z'.1‖ ≤ L*phaseDist z z')
    {m ξ t R F : ℝ} (hm : 2 ≤ m) (hξ : 0<ξ) (hξ1 : ξ ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (htτ : 2*t ≤ denseFrameHorizon T L) (hR : 0 ≤ R) (hF : 0 ≤ F) (v₀ : Pos)
    [SFinite (vlasovMeasure f 0)]
    (hSf : ∀ s∈Ioc 0 t, SFinite (vlasovMeasure f s))
    (hfm : ∀ s∈Ioc 0 t, Measurable (f s))
    (hΦm : Measurable (fun z : (ℝ×ℝ)×Phase => Φ z.1.1 z.1.2 z.2))
    (U : Set (Phase×Phase)) (hU : MeasurableSet U)
    (hcell : ∀ p∈U,∀ s∈Ioc 0 t, let q := densePairFlow Φ s 0 p
      q.1.1∈closedBall (0:Pos) R ∧ q.1.2∈closedBall v₀ (2*ξ) ∧
        q.2.2-q.1.2∈ball (0:Pos) (4*ξ))
    (hbound : ∀ s∈Ioc 0 t,∀ z : Phase,f s z ≤ F) :
    let d := (m^4)⁻¹
    (∫⁻ p in U, ENNReal.ofReal (ξ^2) *
      (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ h in Ioc (0:ℝ) t,
        ENNReal.ofReal (denseRadial d (densePairFlow Φ s 0 p) *
          denseRadial d (densePairFlow Φ (s+h) 0 p)))
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)))  ≤ 
      ENNReal.ofReal (F^2)*ENNReal.ofReal ((8*648*224)*Real.pi^2*tbW^2*R^3*t*ξ^7*Real.log m) := by
  have hτ : denseFrameHorizon T L ≤ T := min_le_left _ _
  have hWin : Icc (0:ℝ) (denseFrameHorizon T L) ⊆ profileTimeInterval T :=
    fun _ h => ⟨h.1,by linarith [h.2]⟩
  have h0 : (0:ℝ)∈profileTimeInterval T := ⟨le_rfl,by linarith⟩
  exact dense_diagonal_radial_frame_on
    (fun t ht s hs z=>H.characteristics.composition t (hWin ht) s (hWin hs) 0 h0 z)
    (fun s hs=>H.pushes_measure s (hWin hs))
    (dense_frame_two_time_convolution_uniform hT H L hL hlip)
    hm hξ hξ1 ht ht1 htτ hR hF v₀ hSf hfm hΦm U hU hcell hbound

end RieszChaos.ProofsB
