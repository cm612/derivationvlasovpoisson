module
public import ChaosF.Section5.Proofs.LightPairSplit
public import ChaosF.Section5.Proofs.LightNearMeanBias

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Exterior kernel cap and the subtracted reference-field cap
make the near clipping threshold valid for every small full pair. -/
theorem light_far_pair_cap {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hpad : I.h<pad) (hε : 0<E.ε N)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (z z' : Phase) :
    ‖M z (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z z') -
      M z (lightMeanImpulse E I back z)‖≤max 1 CM*(1+2*Cf)*(charge N/I.h) := by
  let L := lightRecvMap hM z
  let K := outForce χ E.ζ (E.ε N) (4*I.h)
  let V := lightKernelImpulse K E I back z z'
  let W := lightMeanImpulse E I back z
  have hq : 0≤charge N := by unfold charge; positivity
  have hc : 0≤max 1 CM := le_max_of_le_left zero_le_one
  have hCf := hE.data.C_pos
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hqo : ((N:ℝ)-1)⁻¹≤2*charge N := by
    unfold charge
    rw [inv_eq_one_div,inv_eq_one_div,show (2:ℝ)*(1/N)=2/N by ring]
    exact (div_le_div_iff₀ (by linarith : 0<(N:ℝ)-1) (by linarith : 0<(N:ℝ))).2 (by linarith)
  have hK0 := pointwise_core_cont hE.cut hε
  have hK : Continuous K := hK0.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0)
  have hcap (x : Pos) : ‖K x‖≤1/I.h^2 := (xt_out_le hχ hE.cut hε (by positivity : 0<4*I.h) x).2.trans_eq (by ring)
  have hV : ‖V‖≤charge N/I.h :=
    (light_kernel_impulse_cap hE I ht hh hpad K hK _ (by positivity) hcap back z z').trans_eq (by field_simp [hh.ne'])
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hW : ‖W‖≤I.h*(2*Cf*charge N) := by
    apply light_impulse_bound I.a I.b I.h _ ht.order hh ht.length (by positivity) back
    intro u hu
    have huW := (ordConnected_Ioo).out ha hb hu
    have hfield : ‖ChaosF.E E.f u (E.φ u I.b z).1‖≤Cf := by
      have he := hE.data.field_score_derivatives u huW (E.φ u I.b z) 0 (by omega)
      rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at he
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0≤(N:ℝ)-1))]
    exact (mul_le_mul hqo hfield (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hi : I.h≤I.h⁻¹ := by rw [←one_div]; exact (le_div_iff₀ hh).2 (by nlinarith)
  have hW' : ‖W‖≤2*Cf*(charge N/I.h) := hW.trans
    ((mul_le_mul_of_nonneg_right hi (by positivity : 0≤2*Cf*charge N)).trans_eq (by ring))
  change ‖L V-L W‖≤_
  rw [←map_sub]
  calc
    _ ≤ max 1 CM*‖V-W‖ :=
      (hM.bound _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ ≤ max 1 CM*(‖V‖+‖W‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add hV hW') hc).trans_eq ?_
      ring

/-- The sums of the two actual raw conditional means recover the
full conditional mean after the same bounded receiving map. -/
theorem light_received_mean_split {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hpad : I.h<pad) (hε : 0<E.ε N)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (z : Phase) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    (∫ w,M z (lightNearRaw χ E I back z w) ∂μ)+
      (∫ w,M z (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z w) ∂μ)=
      M z (∫ w,lightKernelImpulse (E.K N) E I back z w ∂μ) := by
  intro μ
  let L := lightRecvMap hM z
  let U := lightNearRaw χ E I back z
  let V := lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hE.data.toRepulsive I.b hb).1
  have hi : Integrable U μ := (integrable_const (2*(N:ℝ))).mono'
    ((light_near_raw_meas hχ hE I ht hε back).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (light_near_poly_cap hχ hE hN I ht hh hh1 hpad hε back z))
  let K := outForce χ E.ζ (E.ε N) (4*I.h)
  have hK0 := pointwise_core_cont hE.cut hε
  have hK : Continuous K := hK0.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK0)
  have hcap (x : Pos) : ‖K x‖≤1/I.h^2 := (xt_out_le hχ hE.cut hε (by positivity : 0<4*I.h) x).2.trans_eq (by ring)
  have hv : Integrable V μ := light_kernel_impulse_integrable hE I ht hh hpad K hK _ (by positivity) hcap back z
  change (∫ w,L (U w) ∂μ)+(∫ w,L (V w) ∂μ)=L (∫ w,lightKernelImpulse (E.K N) E I back z w ∂μ)
  rw [L.integral_comp_comm hi,L.integral_comp_comm hv,←map_add,←integral_add hi hv]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w=>(light_full_raw_split hχ hE I ht hε back z w).symm

end ChaosF.Proofs
