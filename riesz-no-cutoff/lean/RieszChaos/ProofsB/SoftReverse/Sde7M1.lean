module

public import RieszChaos.ProofsB.SoftReverse.Sde5Mean

/-! # M1: energy of the transported velocity gradient (prefix `sde7_`)

`∫∫ ‖γ‖² dν dν ≤ C² ∫∫ ‖D₁Q‖² dμ dμ`, where `γ = beG (sde5Qs Φ s Q)` and `ν = vlasovMeasure g s`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The first marginal derivative is the derivative of the joint map composed with the first slot. -/
lemma sde7_D1_eq {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (a b : Phase) :
    sdeD1 Q a b = (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (a, b)).comp
      (ContinuousLinearMap.inl ℝ Phase Phase) := by
  have hPd : DifferentiableAt ℝ (fun q : Phase × Phase => Q q.1 q.2) (a, b) :=
    (hQ.differentiable (by norm_num)) (a, b)
  have hσ : HasFDerivAt (fun x : Phase => (x, b)) (ContinuousLinearMap.inl ℝ Phase Phase) a :=
    hasFDerivAt_prodMk_left a b
  have key : HasFDerivAt (fun x : Phase => Q x b)
      ((fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) (a, b)).comp
        (ContinuousLinearMap.inl ℝ Phase Phase)) a :=
    HasFDerivAt.comp (g := fun q : Phase × Phase => Q q.1 q.2) a hPd.hasFDerivAt hσ
  exact key.fderiv

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The norm of the first marginal derivative is jointly continuous. -/
lemma sde7_D1_norm_continuous {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Continuous (fun p : Phase × Phase => ‖sdeD1 Q p.1 p.2‖) := by
  have hc : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv (by norm_num)
  have hL : Continuous (fun D : (Phase × Phase) →L[ℝ] ℝ =>
      D.comp (ContinuousLinearMap.inl ℝ Phase Phase)) :=
    (ContinuousLinearMap.isBoundedLinearMap_comp_right
      (ContinuousLinearMap.inl ℝ Phase Phase)).continuous
  have e : (fun p : Phase × Phase => ‖sdeD1 Q p.1 p.2‖)
      = fun p => ‖(fun D : (Phase × Phase) →L[ℝ] ℝ =>
          D.comp (ContinuousLinearMap.inl ℝ Phase Phase))
            (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p)‖ := by
    funext p
    rw [sde7_D1_eq hQ]
  rw [e]
  exact (hL.comp hc).norm

/-- Pointwise bound of the transported velocity gradient by the first marginal derivative. -/
lemma sde7_gamma_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) (z w : Phase) :
    ‖beG (sde5Qs Φ s Q) z w‖ ≤ C * ‖sdeD1 Q (Φ 0 s z) (Φ 0 s w)‖ := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hq : ContDiff ℝ 1 (fun a : Phase => sde5Qs Φ s Q a w) :=
    (sde5_Qs_contDiff hD hs hQ).comp (contDiff_id.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ (fun a : Phase => sde5Qs Φ s Q a w) z :=
    hq.differentiable (by norm_num) z
  have e : fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) z
      = (fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z) :=
    ContinuousLinearMap.ext fun v => sde5_chain_first hD hs hQ w z v
  have hflow : ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ ≤ C :=
    sdk_fderiv_le_of_lip (fun y : Phase => Φ 0 s y) hC0
      (fun x y => hD.flow_lip 0 h0 s hs x y) z
  have hM : ‖fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) z‖ ≤ C * ‖sdeD1 Q (Φ 0 s z) (Φ 0 s w)‖ := by
    rw [e]
    calc ‖(fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)).comp
            (fderiv ℝ (fun y : Phase => Φ 0 s y) z)‖
        ≤ ‖fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)‖
            * ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖sdeD1 Q (Φ 0 s z) (Φ 0 s w)‖ * C :=
          mul_le_mul_of_nonneg_left hflow (norm_nonneg _)
      _ = C * ‖sdeD1 Q (Φ 0 s z) (Φ 0 s w)‖ := mul_comm _ _
  have hg := sde5_gradient_of_slice_le (sde5Qs Φ s Q) (mul_nonneg hC0 (norm_nonneg _)) w z hd hM
  exact hg

/-- M1: the energy of the transported velocity gradient is `≤ C² ‖D₁Q‖²` in the pulled-back
variables. -/
theorem sde7_M1 {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ) :
    ∫ x : Phase, ∫ y : Phase, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s)
        ∂(vlasovMeasure g s)
      ≤ C ^ 2 * ∫ z : Phase, ∫ z' : Phase, ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0)
          ∂(vlasovMeasure g 0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hprobμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hprobν : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hγm : Measurable (fun p : Phase × Phase => beG (sde5Qs Φ s Q) p.1 p.2) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hflow : Measurable (fun z : Phase => Φ s 0 z) :=
    (sdk_flow_contDiff hD hs).continuous.measurable
  have hflow0 : Measurable (fun z : Phase => Φ 0 s z) :=
    (sde5_backward_contDiff hD hs).continuous.measurable
  -- measurability of the squared norm of the gradient
  have hJ : Measurable (fun p : Phase × Phase => ‖beG (sde5Qs Φ s Q) p.1 p.2‖ ^ 2) :=
    (hγm.norm).pow_const 2
  -- pointwise bound of the squared norm (uniform in the variables)
  have hγb : ∀ x y : Phase, ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := fun x y =>
    sde5_beG_bound hD hs hQ hQd x y
  have hD1b : ∀ ζ η : Phase, ‖sdeD1 Q ζ η‖ ≤ MQ := fun ζ η =>
    sde5_slice_fst_norm Q hQ hQd η ζ
  have hD1m : Measurable (fun p : Phase × Phase => ‖sdeD1 Q p.1 p.2‖ ^ 2) :=
    ((sde7_D1_norm_continuous hQ).pow 2).measurable
  -- inner push-forward: for each x, the inner integral is over μ
  have hstep1 : ∀ x : Phase, ∫ y : Phase, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s)
      = ∫ η : Phase, ‖beG (sde5Qs Φ s Q) x (Φ s 0 η)‖ ^ 2 ∂(vlasovMeasure g 0) := by
    intro x
    refine sde5_push_integral hD hs (fun y => ‖beG (sde5Qs Φ s Q) x y‖ ^ 2) ?_
    exact (hγm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2
  -- the function H x = ∫ η ‖γ x (Φ s 0 η)‖² dμ
  have hHf : Measurable (fun p : Phase × Phase =>
      ‖beG (sde5Qs Φ s Q) p.1 (Φ s 0 p.2)‖ ^ 2) :=
    ((hγm.comp (measurable_fst.prodMk (hflow.comp measurable_snd))).norm).pow_const 2
  have hHm : Measurable (fun x : Phase => ∫ η : Phase,
      ‖beG (sde5Qs Φ s Q) x (Φ s 0 η)‖ ^ 2 ∂(vlasovMeasure g 0)) :=
    (hHf.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure g 0)).measurable
  have hstep2 : ∫ x : Phase, ∫ η : Phase, ‖beG (sde5Qs Φ s Q) x (Φ s 0 η)‖ ^ 2
      ∂(vlasovMeasure g 0) ∂(vlasovMeasure g s)
      = ∫ ζ : Phase, ∫ η : Phase, ‖beG (sde5Qs Φ s Q) (Φ s 0 ζ) (Φ s 0 η)‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) :=
    sde5_push_integral hD hs _ hHm
  -- K ζ = ∫ η ‖D₁Q ζ η‖² dμ
  have hKm : Measurable (fun ζ : Phase => ∫ η : Phase, ‖sdeD1 Q ζ η‖ ^ 2 ∂(vlasovMeasure g 0)) :=
    (hD1m.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure g 0)).measurable
  have hKint : Integrable (fun ζ : Phase => ∫ η : Phase, ‖sdeD1 Q ζ η‖ ^ 2
      ∂(vlasovMeasure g 0)) (vlasovMeasure g 0) := by
    have hint : Integrable (fun p : Phase × Phase => ‖sdeD1 Q p.1 p.2‖ ^ 2)
        ((vlasovMeasure g 0).prod (vlasovMeasure g 0)) :=
      sde5_integrable_of_bdd hD1m (M := MQ ^ 2) (fun p => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hD1b p.1 p.2) 2)
    exact hint.integral_prod_left
  -- pointwise bound of the inner integral
  have hpt : ∀ ζ : Phase, ∫ η : Phase, ‖beG (sde5Qs Φ s Q) (Φ s 0 ζ) (Φ s 0 η)‖ ^ 2
      ∂(vlasovMeasure g 0) ≤ C ^ 2 * ∫ η : Phase, ‖sdeD1 Q ζ η‖ ^ 2 ∂(vlasovMeasure g 0) := by
    intro ζ
    rw [← integral_const_mul]
    have hm1 : Measurable (fun η : Phase => ‖beG (sde5Qs Φ s Q) (Φ s 0 ζ) (Φ s 0 η)‖ ^ 2) :=
      ((hγm.comp (measurable_const.prodMk hflow)).norm).pow_const 2
    have hm2 : Measurable (fun η : Phase => C ^ 2 * ‖sdeD1 Q ζ η‖ ^ 2) :=
      (hD1m.comp (measurable_const.prodMk measurable_id)).const_mul (C ^ 2)
    refine integral_mono (sde5_integrable_of_bdd hm1 (M := (MQ * C) ^ 2) (fun η => ?_))
      (sde5_integrable_of_bdd hm2 (M := C ^ 2 * MQ ^ 2) (fun η => ?_)) (fun η => ?_)
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hγb _ _) 2
    · rw [abs_of_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD1b ζ η) 2)
        (sq_nonneg C)
    · have h1 := sde7_gamma_le hD hs hQ (Φ s 0 ζ) (Φ s 0 η)
      rw [sde5_back_forth hD hs ζ, sde5_back_forth hD hs η] at h1
      have h2 : ‖beG (sde5Qs Φ s Q) (Φ s 0 ζ) (Φ s 0 η)‖ ^ 2 ≤ (C * ‖sdeD1 Q ζ η‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      exact h2
  calc ∫ x : Phase, ∫ y : Phase, ‖beG (sde5Qs Φ s Q) x y‖ ^ 2 ∂(vlasovMeasure g s)
        ∂(vlasovMeasure g s)
      = ∫ x : Phase, (∫ η : Phase, ‖beG (sde5Qs Φ s Q) x (Φ s 0 η)‖ ^ 2
          ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g s) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep1)
    _ = ∫ ζ : Phase, ∫ η : Phase, ‖beG (sde5Qs Φ s Q) (Φ s 0 ζ) (Φ s 0 η)‖ ^ 2
          ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) := hstep2
    _ ≤ ∫ ζ : Phase, C ^ 2 * ∫ η : Phase, ‖sdeD1 Q ζ η‖ ^ 2 ∂(vlasovMeasure g 0)
          ∂(vlasovMeasure g 0) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ =>
          integral_nonneg fun η => sq_nonneg _)
          (hKint.const_mul (C ^ 2)) (Filter.Eventually.of_forall hpt)
    _ = C ^ 2 * ∫ z : Phase, ∫ z' : Phase, ‖sdeD1 Q z z'‖ ^ 2 ∂(vlasovMeasure g 0)
          ∂(vlasovMeasure g 0) := integral_const_mul _ _

end RieszChaos.ProofsB
