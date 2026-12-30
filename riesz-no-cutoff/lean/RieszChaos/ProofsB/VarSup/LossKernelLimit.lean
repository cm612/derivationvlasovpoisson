module

public import RieszChaos.ProofsB.VarSup.LossLimit
public import RieszChaos.ProofsB.VarSup.LossSeparation

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Scaling the displacement by `r⁻¹` scales the force by `r ^ α`. -/
lemma varSup_loss_kernel_scaling (α : ℝ) {r : ℝ} (hr : 0 < r) (y : Pos) :
    rieszKernel α (r⁻¹ • y) = r ^ α • rieszKernel α y := by
  by_cases hy : y = 0
  · simp [hy, rieszKernel_zero]
  have hy' : r⁻¹ • y ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hy
  rw [rieszKernel_of_ne_zero α hy', rieszKernel_of_ne_zero α hy, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), Real.mul_rpow (inv_nonneg.mpr hr.le)
      (norm_nonneg _), smul_smul, smul_smul]
  congr 1
  have hfactor : r⁻¹ ^ (-(1 + α)) * r⁻¹ = r ^ α := by
    calc
      _ = r⁻¹ ^ (-(1 + α)) * r⁻¹ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r⁻¹ ^ (-α) := by rw [← Real.rpow_add (inv_pos.mpr hr)]; congr 1; ring
      _ = _ := by rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
  rw [mul_comm (r⁻¹ ^ (-(1 + α))) _, mul_assoc, hfactor, mul_comm]

/-- The scaled physical kernel tends to the singular interaction along the affine encounter. -/
theorem varSup_loss_kernel_limit {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T f Φ) {σ : ℝ} (hσ : σ ∈ Ioo 0 T)
    (x v v' e : Pos) (he : ‖e‖ = 1) (hor : ⟪e, v-v'⟫_ℝ = 0) (u : ℝ) :
    Tendsto (fun r : ℝ => r ^ α * symmetrisedKernel (linearisedKernel α f (σ+r*u))
        (Φ (σ+r*u) σ (x,v)) (Φ (σ+r*u) σ (x-r • e,v'))) (𝓝[>] 0)
      (𝓝 (⟪velocityScore f σ (x,v) - velocityScore f σ (x,v'),
        rieszKernel α (e + u • (v-v'))⟫_ℝ)) := by
  let L := 𝓝[>] (0 : ℝ)
  let t (r : ℝ) := σ + r*u
  let p (r : ℝ) := Φ (t r) σ (x,v)
  let q (r : ℝ) := Φ (t r) σ (x-r • e,v')
  let Y (r : ℝ) := position (p r) - position (q r)
  let A := e + u • (v-v')
  obtain ⟨hY, hscore⟩ := varSup_loss_limit hbase hframe hσ x v v' e u
  have hA : A ≠ 0 := by
    have h := varSup_loss_affine_norm 1 u e (v-v') zero_le_one he hor
    rw [one_smul] at h
    have hp : 0 < (1 + |u| * ‖v-v'‖) / 2 := by positivity
    exact norm_pos_iff.mp (hp.trans_le h)
  have hK : Tendsto (fun r : ℝ => rieszKernel α (r⁻¹ • Y r)) L (𝓝 (rieszKernel α A)) :=
    (contDiffAt_rieszKernel_one hα.one_lt hA).continuousAt.tendsto.comp hY
  have hsing : Tendsto (fun r => ⟪velocityScore f (t r) (p r) - velocityScore f (t r) (q r),
      rieszKernel α (r⁻¹ • Y r)⟫_ℝ) L
      (𝓝 (⟪velocityScore f σ (x,v) - velocityScore f σ (x,v'), rieszKernel α A⟫_ℝ)) :=
    hscore.inner hK
  obtain ⟨E, hE, hbE⟩ := hbase.field_boundedLipschitz.bounded
  obtain ⟨S, hS, hbS⟩ := hbase.score_boundedLipschitz.bounded
  have hr : Tendsto (fun r : ℝ => r) L (𝓝 0) := nhdsWithin_le_nhds
  have htime : Tendsto t L (𝓝 σ) := by
    simpa [t] using tendsto_const_nhds.add (hr.mul_const u)
  have htS : ∀ᶠ r in L, t r ∈ profileTimeInterval T :=
    htime (Icc_mem_nhds hσ.1 (show σ < T + 1 by linarith [hσ.2]))
  have hrpos : ∀ᶠ r in L, 0 < r := self_mem_nhdsWithin
  have hαpos : 0 < α := zero_lt_one.trans hα.one_lt
  have hpow : Tendsto (fun r : ℝ => r ^ α) L (𝓝 0) := by
    rw [← Real.zero_rpow hαpos.ne']
    exact
      (Real.continuousAt_rpow_const (0 : ℝ) α (Or.inr hαpos.le)).tendsto.comp hr
  let F (z : ℝ → Phase) (r : ℝ) :=
    ⟪velocityScore f (t r) (z r), rieszField α f (t r) (position (z r))⟫_ℝ
  have hsmall (z : ℝ → Phase) : Tendsto (fun r : ℝ => r ^ α * F z r) L (𝓝 0) := by
    have hdecay : Tendsto (fun r : ℝ => r ^ α * (S * E)) L (𝓝 0) := by
      simpa using hpow.mul_const (S * E)
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [htS, hrpos] with r hs hr0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr0.le _)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hbS _ hs _) (hbE _ hs _) (norm_nonneg _) hS)
  have H := (hsing.sub (hsmall p)).sub (hsmall q)
  rw [sub_zero, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [hrpos] with r hr0
  change ⟪velocityScore f (t r) (p r) - velocityScore f (t r) (q r),
      rieszKernel α (r⁻¹ • Y r)⟫_ℝ - r ^ α * F p r - r ^ α * F q r =
    r ^ α * symmetrisedKernel (linearisedKernel α f (t r)) (p r) (q r)
  rw [varSup_loss_kernel_scaling α hr0]
  unfold symmetrisedKernel transposedKernel linearisedKernel linearisedForceKernel F Y
  rw [← neg_sub (position (p r)) (position (q r)), rieszKernel_neg]
  simp only [real_inner_smul_right, inner_sub_left, inner_sub_right, inner_neg_right]
  ring

end RieszChaos.ProofsB
