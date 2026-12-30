module

public import RieszChaos.ProofsB.SoftReverse.Sde5Tq
public import RieszChaos.ProofsB.E4Inc.E4IncPair

/-! # The overall mean of the physical pair kernel (prefix `sde5_`, P3 part 4)

`pairOverallMean ν_s h = -∫∫ Q W dμ dμ` for `h(x,y) = ⟪γ(x,y), L(x,y)⟫`, by the pull-back of P3
and Fubini for bounded measurable integrands. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform RieszChaos.ProofsB.E4Inc

/-- Fubini swap for bounded jointly measurable integrands on finite measures. -/
lemma sde5_swap {μ1 μ2 : Measure Phase} [IsFiniteMeasure μ1] [IsFiniteMeasure μ2]
    {F : Phase → Phase → ℝ} (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) {M : ℝ}
    (hM : ∀ x y, |F x y| ≤ M) :
    ∫ x, ∫ y, F x y ∂μ2 ∂μ1 = ∫ y, ∫ x, F x y ∂μ1 ∂μ2 := by
  refine integral_integral_swap ?_
  exact sde5_integrable_of_bdd (μ := μ1.prod μ2) hF (fun p => hM p.1 p.2)

/-- Joint measurability and boundedness of `⟪γ(x,y), L(x,y)⟫`. -/
lemma sde5_h_measurable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase =>
      ⟪beG (sde5Qs Φ s Q) p.1 p.2, regularisedForceKernel 2 χ d g s p.1 p.2⟫_ℝ) := by
  have hγ : Measurable (fun p : Phase × Phase => beG (sde5Qs Φ s Q) p.1 p.2) :=
    be_beG_measurable (sde5_Qs_contDiff hD hs hQ)
  have hL := sde5_L_measurable hD hs
  exact Measurable.inner hγ hL

/-- Uniform bound of the transported velocity gradient. -/
lemma sde5_beG_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (x y : Phase) : ‖beG (sde5Qs Φ s Q) x y‖ ≤ MQ * C := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hq : ContDiff ℝ 1 (fun a : Phase => sde5Qs Φ s Q a y) :=
    (sde5_Qs_contDiff hD hs hQ).comp (contDiff_id.prodMk contDiff_const)
  have hd : DifferentiableAt ℝ (fun a : Phase => sde5Qs Φ s Q a y) x :=
    hq.differentiable (by norm_num) x
  exact sde5_gradient_of_slice_le (sde5Qs Φ s Q) (mul_nonneg hMQ hC0) y x hd
    (sde5_Qs_slice_bound hD hs hQ hQd y x)

/-- Uniform bound of the kernel `sdyW`. -/
lemma sde5_sdyW_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) (z z' : Phase) :
    |sdyW χ d g Φ s z z'| ≤ C * (C * (1 / d ^ 2) + C) := by
  have := sde5_regLin_bound hD hs (Φ s 0 z) (Φ s 0 z')
  exact (Real.norm_eq_abs _).symm.le.trans this

/-- Joint measurability of `(y,ζ) ↦ Q(ζ, Φ_{0,s} y) W_s(ζ, Φ_{0,s} y)`. -/
lemma sde5_G_joint_measurable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase =>
      Q p.2 (Φ 0 s p.1) * sdyW χ d g Φ s p.2 (Φ 0 s p.1)) := by
  have hF : Continuous (fun z : Phase => Φ 0 s z) := (sde5_backward_contDiff hD hs).continuous
  have hF' : Continuous (fun z : Phase => Φ s 0 z) := (sdk_flow_contDiff hD hs).continuous
  have hQc : Continuous (fun p : Phase × Phase => Q p.2 (Φ 0 s p.1)) := by
    have h2 : Continuous (fun p : Phase × Phase => ((p.2, Φ 0 s p.1) : Phase × Phase)) :=
      continuous_snd.prodMk (hF.comp continuous_fst)
    exact hQ.continuous.comp h2
  have hWm : Measurable (fun p : Phase × Phase => sdyW χ d g Φ s p.2 (Φ 0 s p.1)) := by
    have h2 : Measurable (fun p : Phase × Phase => ((Φ s 0 p.2, Φ s 0 (Φ 0 s p.1)) : Phase × Phase)) :=
      (hF'.comp continuous_snd).measurable.prodMk (hF'.comp (hF.comp continuous_fst)).measurable
    have h3 := (sde5_regLin_measurable hD hs).comp h2
    exact h3
  exact hQc.measurable.mul hWm

/-- The overall mean of the physical pair kernel equals minus the `Q W` double integral. -/
theorem sde5_pairMean {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ) :
    pairOverallMean (vlasovMeasure g s)
        (fun x y : Phase => ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ)
      = -∫ z : Phase, (∫ z' : Phase, Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0))
          ∂(vlasovMeasure g 0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hprobν : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hprobμ : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (abs_nonneg _).trans (hQv 0 0)
  have hBh : ∀ x y : Phase, |⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ|
      ≤ (MQ * C) * (C * (1 / d ^ 2) + C) := fun x y =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (sde5_beG_bound hD hs hQ hQd x y) (sde5_L_bound hD hs x y)
        (norm_nonneg _) (mul_nonneg hMQ hC0))
  have hBD : ∀ z z' : Phase, |Q z z' * sdyW χ d g Φ s z z'| ≤ MQ * (C * (C * (1 / d ^ 2) + C)) :=
    fun z z' => by
      rw [abs_mul]
      exact mul_le_mul (hQv z z') (sde5_sdyW_bound hD hs z z') (abs_nonneg _) hMQ
  have hh := sde5_h_measurable hD hs hQ
  unfold pairOverallMean
  have step1 : ∫ p : Phase × Phase,
      ⟪beG (sde5Qs Φ s Q) p.1 p.2, regularisedForceKernel 2 χ d g s p.1 p.2⟫_ℝ ∂((vlasovMeasure g s).prod (vlasovMeasure g s))
      = ∫ x, ∫ y, ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ
          ∂(vlasovMeasure g s) ∂(vlasovMeasure g s) :=
    integral_prod (fun p : Phase × Phase =>
      ⟪beG (sde5Qs Φ s Q) p.1 p.2, regularisedForceKernel 2 χ d g s p.1 p.2⟫_ℝ)
      (sde5_integrable_of_bdd (μ := (vlasovMeasure g s).prod (vlasovMeasure g s)) hh
        (fun p => hBh p.1 p.2))
  rw [step1, sde5_swap (μ1 := vlasovMeasure g s) (μ2 := vlasovMeasure g s) hh hBh]
  have step2 : ∀ y : Phase, (∫ x : Phase,
      ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x y⟫_ℝ ∂(vlasovMeasure g s))
      = -∫ ζ : Phase, Q ζ (Φ 0 s y) * sdyW χ d g Φ s ζ (Φ 0 s y) ∂(vlasovMeasure g 0) :=
    fun y => sde5_pair_pull hD hs hQ hQv hQd y y
  simp only [step2]
  rw [integral_neg]
  congr 1
  have hGm : Measurable (fun y : Phase =>
      ∫ ζ : Phase, Q ζ (Φ 0 s y) * sdyW χ d g Φ s ζ (Φ 0 s y) ∂(vlasovMeasure g 0)) := by
    have hj := sde5_G_joint_measurable hD hs hQ
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure g 0)).measurable
  rw [sde5_push_integral hD hs _ hGm]
  have e : ∀ η : Phase, (∫ ζ : Phase, Q ζ (Φ 0 s (Φ s 0 η)) * sdyW χ d g Φ s ζ (Φ 0 s (Φ s 0 η))
      ∂(vlasovMeasure g 0)) = ∫ ζ : Phase, Q ζ η * sdyW χ d g Φ s ζ η ∂(vlasovMeasure g 0) :=
    fun η => by simp only [sde5_back_forth hD hs]
  simp only [e]
  have hmeasQW : Measurable (fun p : Phase × Phase => Q p.1 p.2 * sdyW χ d g Φ s p.1 p.2) := by
    have hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
    have hF' : Continuous (fun z : Phase => Φ s 0 z) := (sdk_flow_contDiff hD hs).continuous
    have h2 : Measurable (fun p : Phase × Phase => ((Φ s 0 p.1, Φ s 0 p.2) : Phase × Phase)) :=
      (hF'.comp continuous_fst).measurable.prodMk (hF'.comp continuous_snd).measurable
    have h3 := (sde5_regLin_measurable hD hs).comp h2
    exact hQc.measurable.mul h3
  exact (sde5_swap (μ1 := vlasovMeasure g 0) (μ2 := vlasovMeasure g 0) hmeasQW hBD).symm

end RieszChaos.ProofsB
