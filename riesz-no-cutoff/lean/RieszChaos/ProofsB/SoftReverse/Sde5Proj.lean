module

public import RieszChaos.ProofsB.SoftReverse.Sde5IBP
public import RieszChaos.ProofsB.SoftReverse.Sde5Bd
public import RieszChaos.ProofsB.SoftReverse.Sde5Kern

/-! # Pair projection of the velocity gradient (prefix `sde5_`, P3 part 1)

With `ν_s = vlasovMeasure g s`, `μ = vlasovMeasure g 0`, `γ = beG (sde5Qs Φ s Q)`, `L` the force
kernel and `T` the linearised kernel:
`∫ ⟪γ(x,y), L(x,w)⟫ dν_s(x) = -∫ Q(ζ,Φ_{0s}y) W_s(ζ,Φ_{0s}w) dμ(ζ)`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The slice derivative of `a ↦ sde5Qs a y` is bounded by `M_Q C`. -/
lemma sde5_Qs_slice_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (w z : Phase) : ‖fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) z‖ ≤ MQ * C := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQd (0, 0))
  have hB := sde5_backward_contDiff hD hs
  have hBd : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) z := (hB.differentiable (by norm_num)) z
  have e : fderiv ℝ (fun a : Phase => sde5Qs Φ s Q a w) z
      = (fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z) := by
    exact ContinuousLinearMap.ext fun v => sde5_chain_first hD hs hQ w z v
  have hflow : ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ ≤ C :=
    sdk_fderiv_le_of_lip (fun y : Phase => Φ 0 s y) hC0
      (fun x y => by
        have := hD.flow_lip 0 h0 s hs x y
        exact this) z
  have hslice := sde5_slice_fst_norm Q hQ hQd (Φ 0 s w) (Φ 0 s z)
  rw [e]
  calc ‖(fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z)‖
      ≤ ‖fderiv ℝ (fun a : Phase => Q a (Φ 0 s w)) (Φ 0 s z)‖
          * ‖fderiv ℝ (fun y : Phase => Φ 0 s y) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ MQ * C := mul_le_mul hslice hflow (norm_nonneg _) hMQ

/-- The gradient of the slice `v ↦ P (z.1, v) c` is bounded by a bound on the slice derivative. -/
lemma sde5_gradient_of_slice_le (P : Phase → Phase → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (c z : Phase) (hd : DifferentiableAt ℝ (fun a : Phase => P a c) z)
    (hM : ‖fderiv ℝ (fun a : Phase => P a c) z‖ ≤ M) :
    ‖gradient (fun v : Pos => P (z.1, v) c) z.2‖ ≤ M := by
  have hd' : HasFDerivAt (fun a : Phase => P a c) (fderiv ℝ (fun a : Phase => P a c) z)
      (z.1, z.2) := hd.hasFDerivAt
  have key : HasFDerivAt (fun v : Pos => P (z.1, v) c)
      ((fderiv ℝ (fun a : Phase => P a c) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    hd'.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  unfold gradient
  rw [LinearIsometryEquiv.norm_map, key.fderiv]
  calc ‖(fderiv ℝ (fun a : Phase => P a c) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (fun a : Phase => P a c) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * 1 := by
        apply mul_le_mul hM (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos) (norm_nonneg _) hM0
    _ = M := mul_one M

/-- Pair projection by integration by parts in velocity (P3, first identity). -/
theorem sde5_pair_ibp {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQv : ∀ z w : Phase, |Q z w| ≤ MQ)
    (hQd : ∀ p : Phase × Phase, ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ MQ)
    (y w : Phase) :
    ∫ x : Phase, ⟪beG (sde5Qs Φ s Q) x y, regularisedForceKernel 2 χ d g s x w⟫_ℝ
        ∂(vlasovMeasure g s)
      = -∫ x : Phase, sde5Qs Φ s Q x y * regularisedLinearisedKernel 2 χ d g s x w
        ∂(vlasovMeasure g s) := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hMQ : 0 ≤ MQ := (abs_nonneg _).trans (hQv 0 0)
  have hprob : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hCq0 : 0 ≤ MQ * C := mul_nonneg hMQ hC0
  have hq : ContDiff ℝ 1 (fun a : Phase => sde5Qs Φ s Q a y) :=
    (sde5_Qs_contDiff hD hs hQ).comp (contDiff_id.prodMk contDiff_const)
  have hqb : ∀ z : Phase, |sde5Qs Φ s Q z y| ≤ MQ * C := fun z =>
    (hQv (Φ 0 s z) (Φ 0 s y)).trans (le_mul_of_one_le_right hMQ hD.C_one)
  have hqg : ∀ z : Phase, ‖gradient (fun v : Pos => sde5Qs Φ s Q (z.1, v) y) z.2‖ ≤ MQ * C := by
    intro z
    have hd : DifferentiableAt ℝ (fun a : Phase => sde5Qs Φ s Q a y) z :=
      hq.differentiable (by norm_num) z
    exact sde5_gradient_of_slice_le (sde5Qs Φ s Q) hCq0 y z hd
      (sde5_Qs_slice_bound hD hs hQ hQd y z)
  have := hprob
  have ha : Measurable (fun x : Pos => regularisedForceKernel 2 χ d g s ((x, 0) : Phase) w) := by
    have h2 : Measurable (fun x : Pos => (((x, (0 : Pos)) : Phase), w)) := by fun_prop
    have h3 := (sde5_L_measurable hD hs).comp h2
    exact h3
  have haI : Integrable (fun z : Phase => ‖regularisedForceKernel 2 χ d g s ((z.1, 0) : Phase) w‖)
      (vlasovMeasure g s) := by
    refine Integrable.mono' (integrable_const (C * (1 / d ^ 2) + C))
      ((ha.norm.comp measurable_fst).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact sde5_L_bound hD hs ((z.1, 0) : Phase) w
  have key := sde5_be_ibp hD hs hq hqb hqg ha haI
  exact key

end RieszChaos.ProofsB
