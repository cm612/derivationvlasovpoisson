module
public import ChaosF.Section5.Proofs.LightNearKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- The near impulse's absolute envelope on the nominal interval
applies to either orientation on the shortened step. -/
theorem light_near_raw_bound {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (I : Step N) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hε : 0 < E.ε N) (hpad : I.h < pad) (back : Bool) (z z' : Phase) :
    ‖lightNearRaw χ E I back z z'‖ ≤ coefNearAbs χ E N I.h (4*I.h) I.b z z' := by
  let K := radialForce χ (E.K N) I.h
  let F := fun u=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b z').1)
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hc : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hW : Icc (I.b-I.h) I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out hc hb hu
  have hC (w : Phase) : ContinuousOn (fun u=>E.φ u I.b w) (Icc (I.b-I.h) I.b) :=
    fun u hu=>(hE.flow.deriv I.b hb u (hW hu) w).continuousAt.continuousWithinAt
  have hK : Continuous K := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pointwise_core_cont hE.cut hε)
  have hF : ContinuousOn F (Icc (I.b-I.h) I.b) :=
    (show ContinuousOn (fun _ : ℝ=>charge N) (Icc (I.b-I.h) I.b) from continuousOn_const).smul
      (hK.comp_continuousOn ((hC z).fst.sub (hC z').fst))
  have hsub : Icc I.a I.b⊆Icc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine (pointwise_impulse_norm I.a I.b I.h ht.order hh ht.length back F (hF.mono hsub)).trans ?_
  rw [intervalIntegral.integral_of_le ht.order]
  have hdom : Ioc I.a I.b⊆Ioc (I.b-I.h) I.b := fun u hu=>⟨by linarith [ht.length,hu.1],hu.2⟩
  calc
    _ ≤ ∫ u in Ioc (I.b-I.h) I.b,‖F u‖ := setIntegral_mono_set (hF.norm.intervalIntegrable_of_Icc (by linarith)).1
      (ae_of_all _ fun _=>norm_nonneg _) (Filter.Eventually.of_forall hdom)
    _ = _ := by
      unfold F K coefNearAbs
      simp_rw [norm_smul,Real.norm_of_nonneg hq,integral_const_mul,←intervalIntegral.integral_of_le (by linarith : I.b-I.h ≤ I.b)]
      rw [show 4*I.h/4=I.h by ring]

/-- If both marks are slow and terminal positions are too far
apart, the near impulse vanishes on the whole step. -/
theorem light_near_raw_local {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2 ≤ N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hh1 : I.h ≤ 1) (hpad : I.h < pad) (back : Bool) (z z' : Phase)
    (hz : ‖z.2‖ ≤ logScale N^2) (hz' : ‖z'.2‖ ≤ logScale N^2)
    (hfar : 4*(1+Cf)*logScale N^2*I.h < ‖z.1-z'.1‖) :
    lightNearRaw χ E I back z z'=0 := by
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hc : I.b-I.h∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos]⟩
  have hIcc : uIcc (I.from' back) (I.to' back)=Icc I.a I.b := by cases back <;> simp [Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hzero (u : ℝ) (hu : u∈uIcc (I.from' back) (I.to' back)) :
      charge N • radialForce χ (E.K N) I.h ((E.φ u I.b z).1-(E.φ u I.b z').1)=0 := by
    rw [hIcc] at hu
    have hdist : 2*I.h < ‖(E.φ u I.b z).1-(E.φ u I.b z').1‖ := by
      by_contra! h
      exact (not_lt_of_ge (light_near_local hE hN hh hh1 hb hc z z' hz hz' u ⟨by linarith [ht.length,hu.1],hu.2⟩ h)) hfar
    have hχ0 := hχ.outer _ ((le_div_iff₀ hh).2 hdist.le)
    unfold radialForce
    simp [hχ0]
  unfold lightNearRaw impulseVec
  have he : (∫ u in I.from' back..I.to' back,charge N • radialForce χ (E.K N) I.h ((E.φ u I.b z).1-(E.φ u I.b z').1))=0 := by
    calc
      _ = ∫ _ in I.from' back..I.to' back,(0:Pos) := intervalIntegral.integral_congr hzero
      _ = _ := by simp
  have he' : (∫ u in I.from' back..I.to' back,((I.to' back-u)/I.h) • (charge N • radialForce χ (E.K N) I.h ((E.φ u I.b z).1-(E.φ u I.b z').1)))=0 := by
    calc
      _ = ∫ _ in I.from' back..I.to' back,(0:Pos) := intervalIntegral.integral_congr (fun u hu=>by rw [hzero u hu,smul_zero])
      _ = _ := by simp
  rw [he,he']; rfl

/-- Clipping and source restriction preserve locality, and
norms are controlled by the same absolute nominal near envelope. -/
theorem light_near_clipped_bound {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2 ≤ N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0 < I.h) (hε : 0 < E.ε N) (hpad : I.h < pad) (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M)
    (z z' : Phase) :
    ‖lightNearClipped χ E I back M z z'‖ ≤ 2*tStar N ∧
    ‖lightNearClipped χ E I back M z z'‖ ≤ max 1 CM*coefNearAbs χ E N I.h (4*I.h) I.b z z' := by
  have hts := (coef_large_scales N hN).1
  have hc : 0 ≤ max 1 CM := zero_le_one.trans (le_max_left _ _)
  have hclip := (light_clip_facts (2*tStar N) (by positivity)).2 (M z (lightNearRaw χ E I back z z'))
  have he := light_near_raw_bound hχ hE I ht hh hε hpad back z z'
  unfold lightNearClipped
  split
  · exact ⟨hclip.1,hclip.2.1.trans ((hM.bound _ _).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left he hc)))⟩
  · rw [norm_zero]
    exact ⟨by positivity,mul_nonneg hc ((norm_nonneg _).trans he)⟩

end ChaosF.Proofs
