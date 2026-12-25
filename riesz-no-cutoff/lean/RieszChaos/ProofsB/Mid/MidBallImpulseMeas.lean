module

public import RieszChaos.ProofsB.Mid.MidBallImpulseL1
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Joint measurability in both physical marks, obtained by arranging
the product with the integrated time as the last coordinate from
the start (rather than a costly defeq through a swap). -/
theorem mid_ball_impulse_joint_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hframe : IsVlasovFrame α T f Φ) {s L a : ℝ} (hs : s∈Icc 0 T)
    (hL : 0≤L) (hL1 : L≤1) :
    Measurable (Function.uncurry (midBallImpulse α Φ s L a)) := by
  let Y (q : (Phase×Phase)×ℝ) := relPos Φ (s+clamp01 L q.2) s q.1.2 q.1.1
  let S : Set ((Phase×Phase)×ℝ) := {q | ‖Y q‖≤a}
  let G (q : (Phase×Phase)×ℝ) := S.indicator (fun _=>a^(-α)) q
  have hflow := continuous_flow_clamped hframe hs hL hL1
  have h1 : Continuous (fun q : (Phase×Phase)×ℝ=>Φ (s+clamp01 L q.2) s q.1.2) :=
    hflow.comp (continuous_snd.prodMk continuous_fst.snd)
  have h2 : Continuous (fun q : (Phase×Phase)×ℝ=>Φ (s+clamp01 L q.2) s q.1.1) :=
    hflow.comp (continuous_snd.prodMk continuous_fst.fst)
  have hY : Continuous Y := (continuous_fst.comp h1).sub (continuous_fst.comp h2)
  have hS : MeasurableSet S := hY.norm.measurable measurableSet_Iic
  have hG : Measurable G := measurable_const.indicator hS
  have H := (hG.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) L))).measurable
  have he : Function.uncurry (midBallImpulse α Φ s L a)=(fun q : Phase×Phase=>
      ∫ u in Ioc (0:ℝ) L,G (q,u)) := by
    funext q
    rw [Function.uncurry,midBallImpulse,intervalIntegral.integral_of_le hL]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [G,S,Y,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  rw [he]
  exact H

/-- Joint measurable actual enlarged shell sum, with no velocity cap. -/
theorem mid_enlarged_impulse_joint_measurable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hframe : IsVlasovFrame α T f Φ) {s L B c : ℝ} (hs : s∈Icc 0 T)
    (hL : 0≤L) (hL1 : L≤1) :
    Measurable (Function.uncurry (midEnlargedImpulse α Φ s L B c)) := by
  have H (j : ℕ) : Measurable (fun q : Phase×Phase=>midBallImpulse α Φ s L (2*shellA B j) q.1 q.2) :=
    mid_ball_impulse_joint_measurable hframe hs hL hL1
  change Measurable (fun q : Phase×Phase=>(4:ℝ)^α*∑ j∈Finset.range (shellJ B c),
    midBallImpulse α Φ s L (2*shellA B j) q.1 q.2)
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _=>H j))

end RieszChaos.ProofsB
