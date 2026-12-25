module
public import ChaosF.Section6.Proofs.CurrentImpulseKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7

/-- Receiver paths have a uniform speed modulus on the physical
current interval whenever their launch velocity passes the fast-list
bound; discarded labels need no such bound. -/
theorem current_receiver_speed {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : L.I.h≤1) (z : Phase) (hfast : ‖z.2‖≤logScale N^2)
    (u : ℝ) (hu : u∈Icc L.I.a L.I.b) (v : ℝ) (hv : v∈Icc L.I.a L.I.b) :
    ‖currentMarkPath F L z u-currentMarkPath F L z v‖≤(1+Cf)*logScale N^2*|u-v| := by
  let I := Icc L.I.a L.I.b
  let s := L.I.a
  have ha : 0≤s := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hpad := hF.env.data.pad_pos
  have hs : s∈paddedWindow F.E.T pad := ⟨by linarith [ha],by linarith [hL.order,hb]⟩
  have hT (t : ℝ) (ht : t∈I) : t∈Icc 0 F.E.T := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hwin (t : ℝ) (ht : t∈I) : t∈paddedWindow F.E.T pad := by have H := hT t ht; exact ⟨by linarith [H.1],by linarith [H.2]⟩
  let V := fun t=>(F.E.φ t s z).2
  let X := fun t=>(F.E.φ t s z).1
  have hV (t : ℝ) (ht : t∈I) : HasDerivAt V (ChaosF.E F.E.f t (X t)) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv s hs t (hwin t ht) z)
  have hX (t : ℝ) (ht : t∈I) : HasDerivAt X (V t) t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv s hs t (hwin t ht) z)
  have hCf := hF.env.data.C_pos.le
  have hE (t : ℝ) (ht : t∈I) : ‖ChaosF.E F.E.f t (X t)‖≤Cf := by
    have H := hF.env.data.field_score_derivatives t (hwin t ht) (X t,0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at H
    linarith [norm_nonneg (score F.E.f t (X t,0))]
  have hvs : V s=z.2 := by
    unfold V
    rw [hF.env.flow.self s hs]
  have hVel (t : ℝ) (ht : t∈I) : ‖V t‖≤(1+Cf)*logScale N^2 := by
    have H := (convex_Icc L.I.a L.I.b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu=>(hV u hu).hasDerivWithinAt) hE (left_mem_Icc.mpr hL.order) ht
    change ‖V t-V s‖≤Cf*‖t-s‖ at H
    rw [hvs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
    have hlen : t-s≤1 := ((sub_le_sub_right ht.2 _).trans hL.len).trans hh
    have hL1 := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
    have hL2 : 1≤logScale N^2 := one_le_pow₀ hL1
    have hnorm := (norm_add_le (V t-z.2) z.2)
    rw [sub_add_cancel] at hnorm
    nlinarith only [hnorm,H,hfast,mul_le_mul_of_nonneg_left hlen hCf,mul_le_mul_of_nonneg_left hL2 hCf]
  have H := (convex_Icc L.I.a L.I.b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(hX t ht).hasDerivWithinAt) hVel hv hu
  change ‖X u-X v‖≤(1+Cf)*logScale N^2*‖u-v‖ at H
  rw [Real.norm_eq_abs] at H
  unfold currentMarkPath
  rw [RepulsiveChaos.tpClamp_of_mem (hT u hu),RepulsiveChaos.tpClamp_of_mem (hT v hv)]
  exact H

end ChaosF.Proofs
