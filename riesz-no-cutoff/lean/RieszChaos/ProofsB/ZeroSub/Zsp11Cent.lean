module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Grad
public import RieszChaos.Proofs.BeApplyCent

/-!
# zsp_11: local centring of the velocity gradient `beG`

If `∫ Q(z,u) dμ(u) = 0` for all `z`, then `∫ beG Q z0 u dμ(u) = 0` at every point `z0` where the
weight `G` is positive, using only the local bound `‖beG Q z u‖ ≤ W G(z)^(-p) a(u)`, which is
uniform on the neighbourhood `{G > G(z0)/2}` of `z0`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric

namespace RieszChaos.ProofsB

theorem zsp11_beG_cent_loc {μ : Measure RieszChaos.Phase} [IsFiniteMeasure μ]
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {G a : RieszChaos.Phase → ℝ} {W p : ℝ}
    (hp : 0 ≤ p) (hW : 0 ≤ W) (ha0 : ∀ u, 0 ≤ a u)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hcent : ∀ z, ∫ z', Q z z' ∂μ = 0)
    (hG : Continuous G) (ha : Integrable a μ)
    (hgb : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * G z ^ (-p) * a u)
    (z0 : RieszChaos.Phase) (hG0 : 0 < G z0) :
    ∫ u, RieszChaos.Proofs.beG Q z0 u ∂μ = 0 := by
  have hPd : Differentiable ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.differentiable (by norm_num)
  have hPc : Continuous (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.continuous
  have hdc : Continuous (fun p : RieszChaos.Phase × RieszChaos.Phase =>
      fderiv ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv (by norm_num)
  obtain ⟨x, v0⟩ := z0
  -- the neighbourhood where `G` stays above half its value at `z0`
  set s : Set Pos := {v | G (x, v0) / 2 < G (x, v)} with hs_def
  have hcg : Continuous (fun v : Pos => G (x, v)) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hs : s ∈ nhds v0 := by
    have h2 : G (x, v0) / 2 < G (x, v0) := by linarith
    exact (hcg.tendsto v0).eventually (lt_mem_nhds h2)
  set F' : Pos → RieszChaos.Phase → (Pos →L[ℝ] ℝ) := fun v y =>
    fderiv ℝ (fun u : Pos => Q (x, u) y) v with hF'
  have hFslice : ∀ v : Pos, ∀ y : RieszChaos.Phase,
      ‖F' v y‖ = ‖RieszChaos.Proofs.beG Q (x, v) y‖ := by
    intro v y
    show ‖fderiv ℝ (fun u : Pos => Q (x, u) y) v‖ = _
    rw [← zsp11_norm_gradient]
    rfl
  have hFc : ∀ v : Pos, Continuous (fun y : RieszChaos.Phase => F' v y) := by
    intro v
    have e : (fun y : RieszChaos.Phase => F' v y) = fun y : RieszChaos.Phase =>
        (fderiv ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) ((x, v), y)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext y
      exact RieszChaos.Proofs.be_fderiv_slice2 hPd x v y
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  -- local bound of the velocity derivative on `s`
  have hbd : ∀ u : RieszChaos.Phase, ∀ v ∈ s, ‖F' v u‖ ≤ W * (G (x, v0) / 2) ^ (-p) * a u := by
    intro u v hv
    rw [hFslice]
    have hGv : G (x, v0) / 2 ≤ G (x, v) := le_of_lt hv
    have hGvpos : 0 < G (x, v0) / 2 := by
      have h2 : 0 < G (x, v0) := hG0
      linarith
    have hpow : G (x, v) ^ (-p) ≤ (G (x, v0) / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hGvpos hGv (by linarith)
    calc ‖RieszChaos.Proofs.beG Q (x, v) u‖ ≤ W * G (x, v) ^ (-p) * a u := hgb (x, v) u
      _ ≤ W * (G (x, v0) / 2) ^ (-p) * a u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hW) (ha0 u)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun v y => Q (x, v) y) (F' := F') (x₀ := v0) (s := s) hs
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hQi (x, v0))
    (hFc v0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u v hv => hbd u v hv)
    (ha.const_mul (W * (G (x, v0) / 2) ^ (-p)))
    (Filter.Eventually.of_forall fun y v _ => by
      have h1 : DifferentiableAt ℝ (fun u : Pos => ((x, u), y)) v :=
        ((differentiableAt_const x).prodMk differentiableAt_id).prodMk (differentiableAt_const y)
      have h2 : DifferentiableAt ℝ (fun u : Pos => Q (x, u) y) v :=
        DifferentiableAt.comp (g := fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) v
          (hPd ((x, v), y)) h1
      exact h2.hasFDerivAt)
  have hfun : (fun v : Pos => ∫ y, Q (x, v) y ∂μ) = fun _ => (0 : ℝ) :=
    funext fun v => hcent (x, v)
  rw [hfun] at hder
  have hI0 : ∫ y, F' v0 y ∂μ = 0 :=
    ((hasFDerivAt_const (0 : ℝ) v0).unique hder).symm
  have hcomp := LinearIsometry.integral_comp_comm
    (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry (fun y => F' v0 y) (μ := μ)
  have hg : (fun y : RieszChaos.Phase => RieszChaos.Proofs.beG Q (x, v0) y) =
      fun y : RieszChaos.Phase => (InnerProductSpace.toDual ℝ Pos).symm (F' v0 y) := rfl
  rw [hg]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomp
  rw [hcomp, hI0, map_zero]

theorem zsp11_fderiv_cent_loc {μ : Measure RieszChaos.Phase} [IsFiniteMeasure μ]
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {G a : RieszChaos.Phase → ℝ} {W p : ℝ}
    (hp : 0 ≤ p) (hW : 0 ≤ W) (ha0 : ∀ u, 0 ≤ a u)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ)
    (hcent : ∀ z, ∫ z', Q z z' ∂μ = 0)
    (hG : Continuous G) (ha : Integrable a μ)
    (hgb : ∀ z u, ‖RieszChaos.Proofs.beG Q z u‖ ≤ W * G z ^ (-p) * a u)
    (z0 : RieszChaos.Phase) (hG0 : 0 < G z0) :
    ∫ u, fderiv ℝ (fun v' : Pos => Q (z0.1, v') u) z0.2 ∂μ = 0 := by
  have hPd : Differentiable ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.differentiable (by norm_num)
  have hPc : Continuous (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.continuous
  have hdc : Continuous (fun p : RieszChaos.Phase × RieszChaos.Phase =>
      fderiv ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv (by norm_num)
  obtain ⟨x, v0⟩ := z0
  -- the neighbourhood where `G` stays above half its value at `z0`
  set s : Set Pos := {v | G (x, v0) / 2 < G (x, v)} with hs_def
  have hcg : Continuous (fun v : Pos => G (x, v)) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have hs : s ∈ nhds v0 := by
    have h2 : G (x, v0) / 2 < G (x, v0) := by linarith
    exact (hcg.tendsto v0).eventually (lt_mem_nhds h2)
  set F' : Pos → RieszChaos.Phase → (Pos →L[ℝ] ℝ) := fun v y =>
    fderiv ℝ (fun u : Pos => Q (x, u) y) v with hF'
  have hFslice : ∀ v : Pos, ∀ y : RieszChaos.Phase,
      ‖F' v y‖ = ‖RieszChaos.Proofs.beG Q (x, v) y‖ := by
    intro v y
    show ‖fderiv ℝ (fun u : Pos => Q (x, u) y) v‖ = _
    rw [← zsp11_norm_gradient]
    rfl
  have hFc : ∀ v : Pos, Continuous (fun y : RieszChaos.Phase => F' v y) := by
    intro v
    have e : (fun y : RieszChaos.Phase => F' v y) = fun y : RieszChaos.Phase =>
        (fderiv ℝ (fun q : RieszChaos.Phase × RieszChaos.Phase => Q q.1 q.2) ((x, v), y)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext y
      exact RieszChaos.Proofs.be_fderiv_slice2 hPd x v y
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  -- local bound of the velocity derivative on `s`
  have hbd : ∀ u : RieszChaos.Phase, ∀ v ∈ s, ‖F' v u‖ ≤ W * (G (x, v0) / 2) ^ (-p) * a u := by
    intro u v hv
    rw [hFslice]
    have hGv : G (x, v0) / 2 ≤ G (x, v) := le_of_lt hv
    have hGvpos : 0 < G (x, v0) / 2 := by
      have h2 : 0 < G (x, v0) := hG0
      linarith
    have hpow : G (x, v) ^ (-p) ≤ (G (x, v0) / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hGvpos hGv (by linarith)
    calc ‖RieszChaos.Proofs.beG Q (x, v) u‖ ≤ W * G (x, v) ^ (-p) * a u := hgb (x, v) u
      _ ≤ W * (G (x, v0) / 2) ^ (-p) * a u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hW) (ha0 u)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun v y => Q (x, v) y) (F' := F') (x₀ := v0) (s := s) hs
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hQi (x, v0))
    (hFc v0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u v hv => hbd u v hv)
    (ha.const_mul (W * (G (x, v0) / 2) ^ (-p)))
    (Filter.Eventually.of_forall fun y v _ => by
      have h1 : DifferentiableAt ℝ (fun u : Pos => ((x, u), y)) v :=
        ((differentiableAt_const x).prodMk differentiableAt_id).prodMk (differentiableAt_const y)
      have h2 : DifferentiableAt ℝ (fun u : Pos => Q (x, u) y) v :=
        DifferentiableAt.comp (g := fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) v
          (hPd ((x, v), y)) h1
      exact h2.hasFDerivAt)
  have hfun : (fun v : Pos => ∫ y, Q (x, v) y ∂μ) = fun _ => (0 : ℝ) :=
    funext fun v => hcent (x, v)
  rw [hfun] at hder
  have hI0 : ∫ y, F' v0 y ∂μ = 0 :=
    ((hasFDerivAt_const (0 : ℝ) v0).unique hder).symm
  exact hI0

end RieszChaos.ProofsB
