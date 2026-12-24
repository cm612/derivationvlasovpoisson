module

public import RieszChaos.ProofsB.KernelBridge
public import RieszChaos.ProofsB.RowIntegrability
public import RieszChaos.ProofsB.RowBound
public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.Mass
public import RieszChaos.ProofsB.BackwardJointContinuity
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Joint `(t, z)` continuity of the value component of the concrete backward generator

This file proves the value-component part of the `param` requirement for the
concrete transposed pulled-back kernel generator under `PathLossProfile` and
`IsVlasovFrame 2 T f Φ`:

`m6_adjointAction_joint_continuousOn`:
for every family `u : ℝ → Phase → ℝ` that is jointly continuous on the
profile cylinder and uniformly bounded, the function

```
(p : ℝ × Phase) ↦ ∫ z', transposedKernel (pulledBackKernel 2 f Φ p.1) p.2 z' * u p.1 z' ∂(vlasovMeasure f 0)
```

is jointly continuous on `profileTimeInterval T ×ˢ Phase`.

The proof goes through the physical-variable representation
`T_t^* u_t = pConv(W_t)(position(Φ t 0 ·)) − pETerm(W_t)`,
with `W_t(y) = u_t(Φ 0 t y) • ∇_v f_t(y)`, the decay bound
`‖W_t(y)‖ ≤ C japaneseBracket y ^ (-8)`, and dominated convergence with the
translated Riesz kernel.  Only value regularity of `u` is used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Integrability of the Japanese-bracket weighted Riesz kernel -/

/-- `japaneseBracket z ^ (-8) * ‖K(position z - x)‖` is integrable on phase space. -/
lemma m6_integrable_jb_kernel_phase_shift (Cw : ℝ) (hCw : 0 ≤ Cw) (x : Pos) :
    Integrable (fun z : Phase =>
        Cw * japaneseBracket z ^ (-(8 : ℝ)) * ‖rieszKernel 2 (position z - x)‖)
      (volume : Measure Phase) := by
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  have hK : Integrable (fun u : Pos =>
      ‖rieszKernel 2 (u - x)‖ * (1 + ‖u‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    pr_kernel_weight_integrable hα x
  have hv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hprod := hK.mul_prod hv
  have hprodC := hprod.const_mul (Cw * 2 ^ 8)
  rw [Measure.volume_eq_prod Pos Pos]
  refine hprodC.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · have hjb_meas : Measurable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ))) := by
      have hc : Continuous (fun y : Phase => japaneseBracket y) := by
        unfold japaneseBracket phaseNormSq
        fun_prop
      exact hc.measurable.pow_const _
    have hK_meas : Measurable (fun y : Phase => ‖rieszKernel 2 (position y - x)‖) :=
      ((pr_rieszKernel_measurable 2).comp
        ((measurable_fst : Measurable fun y : Phase => y.1).sub_const x)).norm
    exact ((measurable_const.mul hjb_meas).mul hK_meas).aestronglyMeasurable
  · have hjb := pr_jb_pow_bound y
    have hp : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    have hp1 : 0 ≤ (1 + ‖y.1‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hp2 : 0 ≤ (1 + ‖y.2‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hKnon : 0 ≤ ‖rieszKernel 2 (position y - x)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hCw hp) hKnon)]
    have h1 : Cw * japaneseBracket y ^ (-(8 : ℝ)) *
          ‖rieszKernel 2 (position y - x)‖
        ≤ Cw * (2 ^ 8 * ((1 + ‖y.1‖) ^ (-(4 : ℝ)) *
            (1 + ‖y.2‖) ^ (-(4 : ℝ)))) *
          ‖rieszKernel 2 (position y - x)‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hjb hCw) hKnon
    refine h1.trans_eq ?_
    simp only [position]
    ring

/-- The same integrability with the shifted bracket `japaneseBracket (y + (x,0))`,
obtained by translation of phase space. -/
lemma m6_integrable_jb_kernel_phase_shift_add (Cw : ℝ) (hCw : 0 ≤ Cw) (x : Pos) :
    Integrable (fun y : Phase =>
        Cw * japaneseBracket (y + (x, (0 : Pos))) ^ (-(8 : ℝ)) *
          ‖rieszKernel 2 (position y)‖)
      (volume : Measure Phase) := by
  have h0 := m6_integrable_jb_kernel_phase_shift Cw hCw x
  have h2 := h0.comp_add_left (x, (0 : Pos))
  refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
  have hcomm : (x, (0 : Pos)) + y = y + (x, (0 : Pos)) := add_comm _ _
  have hpos : position ((x, (0 : Pos)) + y) - x = position y := by
    simp [position]
  change Cw * japaneseBracket ((x, (0 : Pos)) + y) ^ (-(8 : ℝ)) *
      ‖rieszKernel 2 (position ((x, (0 : Pos)) + y) - x)‖ =
    Cw * japaneseBracket (y + (x, (0 : Pos))) ^ (-(8 : ℝ)) *
      ‖rieszKernel 2 (position y)‖
  rw [hpos, hcomm]

/-! ## The velocity gradient `∇_v f_t` -/

/-- `m6_velGrad f t z` is the velocity gradient `∇_v f_t(z) : Pos`. -/
noncomputable def m6_velGrad (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm
    ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))

lemma m6_velGrad_inner (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    ⟪m6_velGrad f t z, w⟫_ℝ = fderiv ℝ (f t) z ((0 : Pos), w) := by
  unfold m6_velGrad
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The velocity gradient equals `f_t • ψ_t` under `PathLossProfile`. -/
lemma m6_velGrad_eq_smul_score {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    m6_velGrad f t z = f t z • velocityScore f t z := by
  apply ext_inner_right ℝ
  intro w
  rw [m6_velGrad_inner, inner_smul_left]
  simp only [conj_trivial, smul_eq_mul]
  exact (pl_score_inner h ht z w).symm

/-- Joint continuity in `(t,z)` of the velocity gradient. -/
lemma m6_velGrad_joint_continuousOn (h : PathLossProfile T f) :
    ContinuousOn (fun p : ℝ × Phase => m6_velGrad f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hto : Continuous fun L : Phase →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    fun_prop
  exact hto.comp_continuousOn (m6_slice_fderiv_joint_continuousOn h)

/-- Weight of the adjoint action at time `t`: `u_t(Φ 0 t y) • ∇_v f_t(y)`. -/
noncomputable def m6_adjointWeight (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (u : ℝ → Phase → ℝ) (t : ℝ) (y : Phase) : Pos :=
  u t (Φ 0 t y) • m6_velGrad f t y

/-! ## Decay of the velocity gradient and of the adjoint weight -/

lemma m6_velGrad_norm_le_jb {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖m6_velGrad f t y‖ ≤ C * japaneseBracket y ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := m6_iteratedFDeriv_decay h 1 (by norm_num) 9
  refine ⟨C, hC0, fun t ht y => ?_⟩
  have hd := hC t ht y
  rw [norm_iteratedFDeriv_one] at hd
  have h_inr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    simp [ContinuousLinearMap.inr, Prod.norm_def]
  have hnorm : ‖m6_velGrad f t y‖ ≤ ‖fderiv ℝ (f t) y‖ := by
    unfold m6_velGrad
    rw [LinearIsometryEquiv.norm_map]
    calc ‖(fderiv ℝ (f t) y).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ (f t) y‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (f t) y‖ * 1 :=
          mul_le_mul_of_nonneg_left h_inr (norm_nonneg _)
      _ = ‖fderiv ℝ (f t) y‖ := mul_one _
  have hjb : (1 + phaseNormSq y) ^ (-(9 : ℝ)) ≤ japaneseBracket y ^ (-(8 : ℝ)) := by
    have hsq : 1 + phaseNormSq y = japaneseBracket y ^ (2 : ℕ) := (japaneseBracket_sq y).symm
    have hpos : 0 < japaneseBracket y := japaneseBracket_pos y
    rw [hsq, ← Real.rpow_natCast (japaneseBracket y) 2,
      ← Real.rpow_mul hpos.le]
    have hexp : (2 : ℕ) * (-(9 : ℝ)) = -(18 : ℝ) := by norm_num
    rw [hexp]
    exact Real.rpow_le_rpow_of_exponent_le (RieszChaos.Proofs.pr_jb_one_le y) (by norm_num)
  calc ‖m6_velGrad f t y‖ ≤ ‖fderiv ℝ (f t) y‖ := hnorm
    _ ≤ C * (1 + phaseNormSq y) ^ (-(9 : ℝ)) := hd
    _ ≤ C * japaneseBracket y ^ (-(8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hjb hC0

/-- Decay of the adjoint weight `W_t(y) = u_t(Φ 0 t y) • ∇_v f_t(y)` for a
bounded family `u`. -/
lemma m6_adjointWeight_decay (h : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} {u : ℝ → Phase → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, |u t z| ≤ B) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖m6_adjointWeight f Φ u t y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := m6_velGrad_norm_le_jb h
  refine ⟨B * Cg, mul_nonneg hB hCg0, fun t ht y => ?_⟩
  unfold m6_adjointWeight
  rw [norm_smul]
  have hu : ‖u t (Φ 0 t y)‖ ≤ B := by
    simpa [Real.norm_eq_abs] using hub t ht (Φ 0 t y)
  calc ‖u t (Φ 0 t y)‖ * ‖m6_velGrad f t y‖
      ≤ B * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
        mul_le_mul hu (hCg t ht y) (norm_nonneg _) hB
    _ = B * Cg * japaneseBracket y ^ (-(8 : ℝ)) := by ring

/-- Joint continuity in `(t,y)` of the adjoint weight for a jointly continuous
bounded family `u`. -/
lemma m6_adjointWeight_joint_continuousOn (h : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {u : ℝ → Phase → ℝ}
    (hu : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase))) :
    ContinuousOn (fun p : ℝ × Phase => m6_adjointWeight f Φ u p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hΦcont : ContinuousOn (fun q : ℝ × Phase => Φ 0 q.1 q.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward.continuousOn
  have hcomp : ContinuousOn
      (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    continuousOn_fst.prodMk hΦcont
  have hucomp : ContinuousOn (fun p : ℝ × Phase => u p.1 (Φ 0 p.1 p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hu.comp hcomp (fun p hp => hp)
  have hg := m6_velGrad_joint_continuousOn h
  exact hucomp.smul hg

/-! ## Shift bound for the phase Japanese bracket -/

/-- If `‖x - x₀‖ ≤ 1` then the Japanese bracket at `y + (x,0)` is at least
`1/√3` times the one at `y + (x₀,0)`, hence the `-8` power increases by at
most `81`. -/
lemma m6_jb_shift_le {x₀ x : Pos} (hx : ‖x - x₀‖ ≤ 1) (y : Phase) :
    japaneseBracket (y + (x, (0 : Pos))) ^ (-(8 : ℝ)) ≤
      81 * japaneseBracket (y + (x₀, (0 : Pos))) ^ (-(8 : ℝ)) := by
  set z1 : Phase := y + (x, (0 : Pos)) with hz1
  set z0 : Phase := y + (x₀, (0 : Pos)) with hz0
  have hp1 : 0 < japaneseBracket z1 := japaneseBracket_pos z1
  have hp0 : 0 < japaneseBracket z0 := japaneseBracket_pos z0
  have hB : japaneseBracket z0 ^ (2 : ℕ) ≤ 3 * japaneseBracket z1 ^ (2 : ℕ) := by
    rw [japaneseBracket_sq z0, japaneseBracket_sq z1]
    have hpos1 : position z1 = position y + x := by
      simp [hz1, position]
    have hpos0 : position z0 = position y + x₀ := by
      simp [hz0, position]
    have hnorm : ‖position z0‖ ≤ ‖position z1‖ + 1 := by
      rw [hpos0, hpos1]
      calc ‖position y + x₀‖ = ‖(position y + x) + (x₀ - x)‖ := by
            congr 1; abel
        _ ≤ ‖position y + x‖ + ‖x₀ - x‖ := norm_add_le _ _
        _ ≤ ‖position y + x‖ + 1 := by
            gcongr; rwa [norm_sub_rev]
    have hsq : ‖position z0‖ ^ 2 ≤ 2 * ‖position z1‖ ^ 2 + 2 := by
      have hsq0 : ‖position z0‖ ^ 2 ≤ (‖position z1‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hsq1 : (‖position z1‖ + 1) ^ 2 ≤ 2 * ‖position z1‖ ^ 2 + 2 := by
        nlinarith [sq_nonneg (‖position z1‖ - 1)]
      exact hsq0.trans hsq1
    have h2 : ‖z0.2‖ ^ 2 = ‖z1.2‖ ^ 2 := by
      have : z0.2 = z1.2 := by simp [hz0, hz1]
      rw [this]
    unfold phaseNormSq
    rw [h2]
    have hA0 : ‖z0.1‖ = ‖position z0‖ := rfl
    have hA1 : ‖z1.1‖ = ‖position z1‖ := rfl
    rw [hA0, hA1]
    nlinarith [hsq, sq_nonneg ‖position z1‖, sq_nonneg ‖z1.2‖]
  have hB4 : (japaneseBracket z0 ^ (2 : ℕ)) ^ 4 ≤
      81 * (japaneseBracket z1 ^ (2 : ℕ)) ^ 4 := by
    have := pow_le_pow_left₀ (le_of_lt (pow_pos hp0 2)) hB 4
    calc (japaneseBracket z0 ^ (2 : ℕ)) ^ 4
        ≤ (3 * japaneseBracket z1 ^ (2 : ℕ)) ^ 4 := this
      _ = 81 * (japaneseBracket z1 ^ (2 : ℕ)) ^ 4 := by ring
  have hB0pos : 0 < (japaneseBracket z0 ^ (2 : ℕ)) ^ 4 :=
    pow_pos (pow_pos hp0 2) 4
  have hB1pos : 0 < (japaneseBracket z1 ^ (2 : ℕ)) ^ 4 :=
    pow_pos (pow_pos hp1 2) 4
  have hmain : (japaneseBracket z1 ^ (2 : ℕ)) ^ (-4 : ℝ) ≤
      81 * (japaneseBracket z0 ^ (2 : ℕ)) ^ (-4 : ℝ) := by
    have e1 : (japaneseBracket z1 ^ (2 : ℕ)) ^ (-4 : ℝ) =
        ((japaneseBracket z1 ^ (2 : ℕ)) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (pow_pos hp1 2).le, Real.rpow_natCast]
    have e0 : (japaneseBracket z0 ^ (2 : ℕ)) ^ (-4 : ℝ) =
        ((japaneseBracket z0 ^ (2 : ℕ)) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (pow_pos hp0 2).le, Real.rpow_natCast]
    rw [e1, e0]
    have hle : (1 : ℝ) / (japaneseBracket z1 ^ (2 : ℕ)) ^ 4 ≤
        81 / (japaneseBracket z0 ^ (2 : ℕ)) ^ 4 := by
      rw [div_le_div_iff₀ hB1pos hB0pos]
      nlinarith [hB4]
    simpa [one_div, div_eq_mul_inv] using hle
  have e1' : japaneseBracket z1 ^ (-(8 : ℝ)) =
      (japaneseBracket z1 ^ (2 : ℕ)) ^ (-4 : ℝ) := by
    rw [show (-(8 : ℝ)) = (2 : ℝ) * (-4 : ℝ) by norm_num,
      Real.rpow_mul hp1.le]
    norm_num
  have e0' : japaneseBracket z0 ^ (-(8 : ℝ)) =
      (japaneseBracket z0 ^ (2 : ℕ)) ^ (-4 : ℝ) := by
    rw [show (-(8 : ℝ)) = (2 : ℝ) * (-4 : ℝ) by norm_num,
      Real.rpow_mul hp0.le]
    norm_num
  rw [e1', e0']
  exact hmain

/-! ## Joint continuity of the Riesz convolution -/

/-- The Riesz convolution of a parameter-dependent phase weight `W t`. -/
noncomputable def m6Conv (W : ℝ → Phase → Pos) (t : ℝ) (x : Pos) : ℝ :=
  ∫ y : Phase, inner ℝ (W t y) (rieszKernel 2 (position y - x)) ∂(volume : Measure Phase)

/-- Translation of the integration variable in `m6Conv`. -/
lemma m6Conv_eq_shift (W : ℝ → Phase → Pos) (t : ℝ) (x : Pos) :
    m6Conv W t x =
      ∫ y : Phase, inner ℝ (W t (y + (x, (0 : Pos))))
        (rieszKernel 2 (position y)) ∂(volume : Measure Phase) := by
  unfold m6Conv
  let g : Phase → ℝ := fun y =>
    inner ℝ (W t (y + (x, (0 : Pos)))) (rieszKernel 2 (position y))
  have hfun : (fun y : Phase => inner ℝ (W t y) (rieszKernel 2 (position y - x)))
      = fun y : Phase => g (y - (x, (0 : Pos))) := by
    funext y
    have hpos : position (y - (x, (0 : Pos))) = position y - x := by
      simp [position]
    have hy : y - (x, (0 : Pos)) + (x, (0 : Pos)) = y := by abel
    simp [g, hpos, hy]
  rw [hfun, integral_sub_right_eq_self g (x, (0 : Pos))]

/-- Joint continuity in `(t, x)` of `m6Conv W t x` for a weight `W` that is
jointly continuous on the profile cylinder and decays as `japaneseBracket y ^ (-8)`
uniformly in `t`. -/
theorem m6Conv_joint_continuousOn {W : ℝ → Phase → Pos} {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hWcont : ContinuousOn (fun p : ℝ × Phase => W p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (hWdec : ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖W t y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ))) :
    ContinuousOn (fun p : ℝ × Pos => m6Conv W p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  let G : ℝ × Pos → Phase → ℝ := fun p y =>
    inner ℝ (W p.1 (y + (p.2, (0 : Pos)))) (rieszKernel 2 (position y))
  have hGcont : ContinuousOn (fun p : ℝ × Pos => ∫ y : Phase, G p y)
      (S ×ˢ (Set.univ : Set Pos)) := by
    intro p₀ hp₀
    refine continuousWithinAt_of_dominated (μ := (volume : Measure Phase))
      (F := G)
      (bound := fun y : Phase =>
        Cw * 81 * japaneseBracket (y + (p₀.2, (0 : Pos))) ^ (-(8 : ℝ)) *
          ‖rieszKernel 2 (position y)‖)
      (s := S ×ˢ (Set.univ : Set Pos)) (x₀ := p₀) ?_ ?_ ?_ ?_
    · -- strong measurability near `p₀`
      have hmem : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Pos)] p₀, p ∈ S ×ˢ (Set.univ : Set Pos) :=
        self_mem_nhdsWithin
      filter_upwards [hmem] with p hpS
      have hWc : Continuous fun y : Phase => W p.1 (y + (p.2, (0 : Pos))) := by
        have hmap : Continuous fun y : Phase => (p.1, y + (p.2, (0 : Pos))) := by fun_prop
        exact hWcont.comp_continuous hmap (fun y => ⟨hpS.1, Set.mem_univ _⟩)
      have hKmeas : Measurable (fun y : Phase => rieszKernel 2 (position y)) :=
        (pr_rieszKernel_measurable 2).comp (measurable_fst : Measurable fun y : Phase => y.1)
      exact (continuous_inner.measurable.comp
        (hWc.measurable.prodMk hKmeas)).aestronglyMeasurable
    · -- domination near `p₀`
      have hmem : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Pos)] p₀, p ∈ S ×ˢ (Set.univ : Set Pos) :=
        self_mem_nhdsWithin
      have hball : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Pos)] p₀,
          p.2 ∈ Metric.ball p₀.2 1 := by
        rw [eventually_nhdsWithin_iff]
        have hball' : ∀ᶠ p : ℝ × Pos in 𝓝 p₀, p.2 ∈ Metric.ball p₀.2 1 :=
          (continuous_snd.tendsto p₀).eventually (Metric.ball_mem_nhds p₀.2 zero_lt_one)
        filter_upwards [hball'] with p hp _
        exact hp
      filter_upwards [hmem, hball] with p hpS hpball
      refine Filter.Eventually.of_forall fun y => ?_
      have hpx : ‖p.2 - p₀.2‖ ≤ 1 := by
        exact le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hpball)
      have hdec := hWdec p.1 hpS.1 (y + (p.2, (0 : Pos)))
      have hshift := m6_jb_shift_le (x₀ := p₀.2) (x := p.2) hpx y
      have hK0 : 0 ≤ ‖rieszKernel 2 (position y)‖ := norm_nonneg _
      have hcoef : 0 ≤ Cw * 81 := by positivity
      calc ‖G p y‖
          = ‖inner ℝ (W p.1 (y + (p.2, (0 : Pos)))) (rieszKernel 2 (position y))‖ := rfl
        _ ≤ ‖W p.1 (y + (p.2, (0 : Pos)))‖ * ‖rieszKernel 2 (position y)‖ :=
            norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket (y + (p.2, (0 : Pos))) ^ (-(8 : ℝ))) *
              ‖rieszKernel 2 (position y)‖ :=
            mul_le_mul_of_nonneg_right hdec hK0
        _ ≤ (Cw * (81 * japaneseBracket (y + (p₀.2, (0 : Pos))) ^ (-(8 : ℝ)))) *
              ‖rieszKernel 2 (position y)‖ := by
            refine mul_le_mul_of_nonneg_right ?_ hK0
            exact mul_le_mul_of_nonneg_left hshift hCw
        _ = Cw * 81 * japaneseBracket (y + (p₀.2, (0 : Pos))) ^ (-(8 : ℝ)) *
              ‖rieszKernel 2 (position y)‖ := by ring
    · exact m6_integrable_jb_kernel_phase_shift_add (Cw * 81)
        (mul_nonneg hCw (by norm_num)) p₀.2
    · -- a.e. continuity in `(t, x)`
      refine Filter.Eventually.of_forall fun y => ?_
      have hmap : Continuous fun p : ℝ × Pos => (p.1, y + (p.2, (0 : Pos))) := by fun_prop
      have hWc : ContinuousOn (fun p : ℝ × Pos => W p.1 (y + (p.2, (0 : Pos))))
          (S ×ˢ (Set.univ : Set Pos)) :=
        hWcont.comp hmap.continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have hinner : Continuous fun w : Pos => inner ℝ w (rieszKernel 2 (position y)) := by
        rw [show (fun w : Pos => inner ℝ w (rieszKernel 2 (position y))) =
            fun w => inner ℝ (rieszKernel 2 (position y)) w from
              funext fun w => real_inner_comm _ _]
        exact (innerSL ℝ (rieszKernel 2 (position y))).continuous
      have hcomp := hinner.comp_continuousOn hWc
      exact hcomp.continuousWithinAt (x := p₀) hp₀
  refine hGcont.congr fun p hp => ?_
  exact m6Conv_eq_shift W p.1 p.2

/-! ## Spatial density regularity and decay -/

lemma m6_one_add_norm_sq_rpow_le_add (x v : Pos) :
    (1 + phaseNormSq (x, v)) ^ (-4 : ℝ) ≤
      (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
  have hpos1 : 0 < 1 + phaseNormSq (x, v) := by linarith [phaseNormSq_nonneg (x, v)]
  have ha : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hb : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hsq : (1 + phaseNormSq (x, v)) ^ 2 ≥ (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) := by
    unfold phaseNormSq
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖v‖]
  have hpay : (1 + phaseNormSq (x, v)) ^ (-4 : ℝ) =
      ((1 + phaseNormSq (x, v)) ^ 2) ^ (-2 : ℝ) := by
    rw [show (-4 : ℝ) = (2 : ℝ) * (-2 : ℝ) by norm_num, Real.rpow_mul hpos1.le,
      Real.rpow_two]
  rw [hpay]
  have hmono : ((1 + phaseNormSq (x, v)) ^ 2) ^ (-2 : ℝ) ≤
      ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos ha hb) hsq (by norm_num)
  rw [Real.mul_rpow ha.le hb.le] at hmono
  exact hmono

lemma m6_integrable_one_add_norm_sq_neg_two :
    Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
  have h : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have h4 : Integrable (fun v : Pos => 4 * (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    h.const_mul 4
  refine h4.mono' ?_ ?_
  · have hc1 : Continuous fun v : Pos => 1 + ‖v‖ ^ 2 := by fun_prop
    have hc2 : Continuous fun v : Pos => (1 + ‖v‖ ^ 2) ^ (2 : ℕ) := hc1.pow 2
    have hc : Continuous fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
      have e : (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) =
          fun v : Pos => ((1 + ‖v‖ ^ 2) ^ (2 : ℕ))⁻¹ := by
        funext v
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [e]
      exact hc2.inv₀ (fun v => pow_ne_zero 2 (by positivity))
    exact hc.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have hv : 0 < 1 + ‖v‖ := by positivity
    have hbase : (1 + ‖v‖) ^ 2 / 2 ≤ (1 + ‖v‖ ^ 2) := by
      nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
    have h1 : 0 < (1 + ‖v‖) ^ 2 / 2 := by positivity
    have hmono := Real.rpow_le_rpow_of_nonpos h1 hbase (by norm_num : (-2 : ℝ) ≤ 0)
    have e : ((1 + ‖v‖) ^ 2 / 2) ^ (-2 : ℝ) = 4 * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by positivity)]
      rw [show ((1 + ‖v‖) ^ 2) ^ (-2 : ℝ) = ((1 + ‖v‖) ^ (2 : ℕ)) ^ (-2 : ℝ) from rfl]
      rw [show ((1 + ‖v‖) ^ (2 : ℕ)) ^ (-2 : ℝ) = (1 + ‖v‖) ^ (-(4 : ℝ)) by
        rw [← Real.rpow_natCast (1 + ‖v‖) 2, ← Real.rpow_mul hv.le]
        norm_num]
      norm_num
      ring
    have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rwa [e] at hmono

lemma m6_spatialDensity_joint_continuousOn (h : PathLossProfile T f) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  obtain ⟨Cf, hCf0, hCf⟩ := m6_f_value_decay h
  have hint : Integrable (fun v : Pos => Cf * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    m6_integrable_one_add_norm_sq_neg_two.const_mul Cf
  intro p₀ hp₀
  refine continuousWithinAt_of_dominated (μ := (volume : Measure Pos))
    (F := fun p : ℝ × Pos => fun v : Pos => f p.1 (p.2, v))
    (bound := fun v : Pos => Cf * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
    (s := S ×ˢ (Set.univ : Set Pos)) (x₀ := p₀) ?_ ?_ hint ?_
  · -- measurability near p₀
    have hmem : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Pos)] p₀, p ∈ S ×ˢ (Set.univ : Set Pos) :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with p hpS
    have hc : Continuous fun v : Pos => f p.1 (p.2, v) := by
      have hmap : Continuous fun v : Pos => (p.1, (p.2, v)) := by fun_prop
      exact h.classical.contDiffOn.continuousOn.comp_continuous hmap
        (fun v => ⟨hpS.1, Set.mem_univ _⟩)
    exact hc.aestronglyMeasurable
  · -- domination near p₀
    have hmem : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Pos)] p₀, p ∈ S ×ˢ (Set.univ : Set Pos) :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with p hpS
    refine Filter.Eventually.of_forall fun v => ?_
    have hdec := hCf p.1 hpS.1 (p.2, v)
    have hle := m6_one_add_norm_sq_rpow_le_add p.2 v
    have hxle : (1 + ‖p.2‖ ^ 2) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ‖p.2‖]) (by norm_num)
    have hvpos : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    calc ‖f p.1 (p.2, v)‖ ≤ Cf * (1 + phaseNormSq (p.2, v)) ^ (-4 : ℝ) := hdec
      _ ≤ Cf * ((1 + ‖p.2‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hCf0
      _ ≤ Cf * (1 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCf0
          exact mul_le_mul_of_nonneg_right hxle hvpos
      _ = Cf * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by rw [one_mul]
  · -- a.e. continuity in `p`
    refine Filter.Eventually.of_forall fun v => ?_
    have hcont : ContinuousOn (fun p : ℝ × Pos => f p.1 (p.2, v))
        (S ×ˢ (Set.univ : Set Pos)) := by
      have hmap : Continuous fun p : ℝ × Pos => (p.1, (p.2, v)) := by fun_prop
      exact h.classical.contDiffOn.continuousOn.comp hmap.continuousOn
        (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    exact hcont.continuousWithinAt hp₀

lemma m6_spatialDensity_decay (h : PathLossProfile T f) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ Cρ * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨Cf, hCf0, hCf⟩ := m6_f_value_decay h
  set Cv : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hCvdef
  have hCv0 : 0 ≤ Cv := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨Cf * Cv, mul_nonneg hCf0 hCv0, fun t ht x => ?_⟩
  have hx0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hbound : ∀ v : Pos, ‖f t (x, v)‖ ≤
      Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    calc ‖f t (x, v)‖ ≤ Cf * (1 + phaseNormSq (x, v)) ^ (-4 : ℝ) := hCf t ht (x, v)
      _ ≤ Cf * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (m6_one_add_norm_sq_rpow_le_add x v) hCf0
      _ = Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint : Integrable (fun v : Pos =>
      Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    m6_integrable_one_add_norm_sq_neg_two.const_mul _
  have hfv : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    h.classical.spatialDensity_integrable t ht x
  have habs : spatialDensity f t x = ∫ v : Pos, f t (x, v) := rfl
  rw [habs]
  calc |∫ v : Pos, f t (x, v)|
      = ‖∫ v : Pos, f t (x, v)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ v : Pos, ‖f t (x, v)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) :=
        integral_mono hfv.norm hint hbound
    _ = Cf * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Cv := by
        rw [integral_const_mul, hCvdef]
    _ = Cf * Cv * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by ring

/-! ## Time continuity of the Riesz field and of the field term -/

lemma m6_one_add_norm_sq_neg_two_le (x : Pos) :
    (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  have hv : 0 < 1 + ‖x‖ := by positivity
  have hbase : (1 + ‖x‖) ^ 2 / 2 ≤ (1 + ‖x‖ ^ 2) := by
    nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - 1)]
  have h1 : 0 < (1 + ‖x‖) ^ 2 / 2 := by positivity
  have hmono := Real.rpow_le_rpow_of_nonpos h1 hbase (by norm_num : (-2 : ℝ) ≤ 0)
  have e : ((1 + ‖x‖) ^ 2 / 2) ^ (-2 : ℝ) = 4 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    rw [show ((1 + ‖x‖) ^ 2) ^ (-2 : ℝ) = ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-2 : ℝ) from rfl]
    rw [show ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-2 : ℝ) = (1 + ‖x‖) ^ (-(4 : ℝ)) by
      rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul hv.le]
      norm_num]
    norm_num
    ring
  rwa [e] at hmono

/-- For fixed spatial point `y`, `t ↦ rieszField 2 f t y` is continuous on the
profile interval. -/
lemma m6_rieszField_continuousInT (h : PathLossProfile T f) (y : Pos) :
    ContinuousOn (fun t : ℝ => rieszField 2 f t y) (profileTimeInterval T) := by
  obtain ⟨Cρ, hCρ0, hCρ⟩ := m6_spatialDensity_decay h
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  have hK : Integrable (fun x : Pos =>
      ‖rieszKernel 2 (x - y)‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    pr_kernel_weight_integrable hα y
  have hK' : Integrable (fun x : Pos =>
      ‖rieszKernel 2 (y - x)‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
    refine hK.congr (Filter.Eventually.of_forall fun x => ?_)
    have hneg : y - x = -(x - y) := by abel
    change ‖rieszKernel 2 (x - y)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) =
      ‖rieszKernel 2 (y - x)‖ * (1 + ‖x‖) ^ (-(4 : ℝ))
    rw [hneg, rieszKernel_neg, norm_neg]
  have hint : Integrable (fun x : Pos =>
      4 * Cρ * ‖rieszKernel 2 (y - x)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := by
    have := hK'.const_mul (4 * Cρ)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    ring
  have hρcont := m6_spatialDensity_joint_continuousOn h
  intro t₀ ht₀
  refine continuousWithinAt_of_dominated (μ := (volume : Measure Pos))
    (F := fun t : ℝ => fun x : Pos =>
      spatialDensity f t x • rieszKernel 2 (y - x))
    (bound := fun x : Pos =>
      4 * Cρ * ‖rieszKernel 2 (y - x)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))
    (s := profileTimeInterval T) (x₀ := t₀) ?_ ?_ hint ?_
  · have hmem : ∀ᶠ t in 𝓝[profileTimeInterval T] t₀, t ∈ profileTimeInterval T :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hρx : Continuous fun x : Pos => spatialDensity f t x := by
      have hmap : Continuous fun x : Pos => (t, x) := by fun_prop
      exact hρcont.comp_continuous hmap (fun x => ⟨ht, Set.mem_univ _⟩)
    have hKmeas : Measurable fun x : Pos => rieszKernel 2 (y - x) :=
      (pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_id)
    exact (hρx.measurable.smul hKmeas).aestronglyMeasurable
  · have hmem : ∀ᶠ t in 𝓝[profileTimeInterval T] t₀, t ∈ profileTimeInterval T :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    refine Filter.Eventually.of_forall fun x => ?_
    have hdec := hCρ t ht x
    have hle := m6_one_add_norm_sq_neg_two_le x
    have hK0 : 0 ≤ ‖rieszKernel 2 (y - x)‖ := norm_nonneg _
    rw [norm_smul, Real.norm_eq_abs]
    calc |spatialDensity f t x| * ‖rieszKernel 2 (y - x)‖
        ≤ (Cρ * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * ‖rieszKernel 2 (y - x)‖ :=
          mul_le_mul_of_nonneg_right hdec hK0
      _ ≤ (Cρ * (4 * (1 + ‖x‖) ^ (-(4 : ℝ)))) * ‖rieszKernel 2 (y - x)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hK0
          exact mul_le_mul_of_nonneg_left hle hCρ0
      _ = 4 * Cρ * ‖rieszKernel 2 (y - x)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
  · refine Filter.Eventually.of_forall fun x => ?_
    have hρt : ContinuousOn (fun t : ℝ => spatialDensity f t x) (profileTimeInterval T) := by
      have hmap : Continuous fun t : ℝ => (t, x) := by fun_prop
      exact hρcont.comp hmap.continuousOn (fun t ht => ⟨ht, Set.mem_univ _⟩)
    have hsmul : ContinuousOn (fun t : ℝ => spatialDensity f t x • rieszKernel 2 (y - x))
        (profileTimeInterval T) :=
      hρt.smul continuousOn_const
    exact hsmul.continuousWithinAt ht₀

/-- Time continuity of the field term `t ↦ ∫ y, ⟪W_t(y), E_t(position y)⟫ dy`. -/
theorem m6ETerm_continuousOn
    (h : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {W : ℝ → Phase → Pos} {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hWcont : ContinuousOn (fun p : ℝ × Phase => W p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (hWdec : ∀ t ∈ profileTimeInterval T, ∀ y : Phase,
      ‖W t y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ))) :
    ContinuousOn (fun t : ℝ =>
      ∫ y : Phase, inner ℝ (W t y) (rieszField 2 f t (position y))
        ∂(volume : Measure Phase)) (profileTimeInterval T) := by
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
  have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hint : Integrable (fun y : Phase =>
      Cw * CE * japaneseBracket y ^ (-(8 : ℝ))) (volume : Measure Phase) :=
    hjb.const_mul (Cw * CE)
  intro t₀ ht₀
  refine continuousWithinAt_of_dominated (μ := (volume : Measure Phase))
    (F := fun t : ℝ => fun y : Phase =>
      inner ℝ (W t y) (rieszField 2 f t (position y)))
    (bound := fun y : Phase => Cw * CE * japaneseBracket y ^ (-(8 : ℝ)))
    (s := profileTimeInterval T) (x₀ := t₀) ?_ ?_ hint ?_
  · have hmem : ∀ᶠ t in 𝓝[profileTimeInterval T] t₀, t ∈ profileTimeInterval T :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hWt : Continuous fun y : Phase => W t y := by
      have hmap : Continuous fun y : Phase => (t, y) := by fun_prop
      exact hWcont.comp_continuous hmap (fun y => ⟨ht, Set.mem_univ _⟩)
    have hEt : Continuous fun y : Phase => rieszField 2 f t (position y) :=
      pl_field_continuous h ht
    exact (continuous_inner.measurable.comp
      (hWt.measurable.prodMk hEt.measurable)).aestronglyMeasurable
  · have hmem : ∀ᶠ t in 𝓝[profileTimeInterval T] t₀, t ∈ profileTimeInterval T :=
      self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    refine Filter.Eventually.of_forall fun y => ?_
    have hW := hWdec t ht y
    have hE := hCE t ht (position y)
    have hpos : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
      Real.rpow_nonneg (japaneseBracket_pos y).le _
    calc ‖inner ℝ (W t y) (rieszField 2 f t (position y))‖
        ≤ ‖W t y‖ * ‖rieszField 2 f t (position y)‖ := norm_inner_le_norm _ _
      _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) * CE :=
          mul_le_mul hW hE (norm_nonneg _) (mul_nonneg hCw hpos)
      _ = Cw * CE * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  · refine Filter.Eventually.of_forall fun y => ?_
    have hWt : ContinuousOn (fun t : ℝ => W t y) (profileTimeInterval T) := by
      have hmap : Continuous fun t : ℝ => (t, y) := by fun_prop
      exact hWcont.comp hmap.continuousOn (fun t ht => ⟨ht, Set.mem_univ _⟩)
    have hEt : ContinuousOn (fun t : ℝ => rieszField 2 f t (position y))
        (profileTimeInterval T) :=
      m6_rieszField_continuousInT h (position y)
    have hinner : ContinuousOn (fun t : ℝ =>
        inner ℝ (W t y) (rieszField 2 f t (position y))) (profileTimeInterval T) :=
      continuous_inner.comp_continuousOn (hWt.prodMk hEt)
    exact hinner.continuousWithinAt ht₀/-! ## Change-of-variables identity and the value component of `param` -/

/-- Physical-variable representation of the transposed pulled-back kernel
action: it is the Riesz convolution of the adjoint weight minus the field
term. -/
theorem m6_adjointAction_eq_conv_sub
    (h : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {u : Phase → ℝ} {B : ℝ} (hB : 0 ≤ B) (hub : ∀ y : Phase, |u y| ≤ B)
    (hu_meas : Measurable u) (z : Phase) :
    (∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * u z'
        ∂(vlasovMeasure f 0))
      = m6Conv (fun (_ : ℝ) y => u (Φ 0 t y) • m6_velGrad f t y) t
          (position (Φ t 0 z))
        - ∫ y : Phase, inner ℝ (u (Φ 0 t y) • m6_velGrad f t y)
            (rieszField 2 f t (position y)) ∂(volume : Measure Phase) := by
  have hch := integral_transposedKernel_pulledBack_eq hframe ht z u
  rw [hch, pl_vlasov_integral h ht]
  have hpoint : ∀ y : Phase,
      f t y • (linearisedKernel 2 f t y (Φ t 0 z) * u (Φ 0 t y))
        = inner ℝ (u (Φ 0 t y) • m6_velGrad f t y)
            (rieszKernel 2 (position y - position (Φ t 0 z)) -
              rieszField 2 f t (position y)) := by
    intro y
    unfold linearisedKernel linearisedForceKernel
    rw [m6_velGrad_eq_smul_score h ht y]
    simp only [real_inner_smul_left, inner_sub_right, smul_eq_mul]
    ring
  have hEqInt : (∫ y : Phase,
        f t y • (linearisedKernel 2 f t y (Φ t 0 z) * u (Φ 0 t y)))
      = ∫ y : Phase, inner ℝ (u (Φ 0 t y) • m6_velGrad f t y)
            (rieszKernel 2 (position y - position (Φ t 0 z)) -
              rieszField 2 f t (position y)) :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  rw [hEqInt]
  obtain ⟨Cg, hCg0, hCg⟩ := m6_velGrad_norm_le_jb h
  set W : Phase → Pos := fun y => u (Φ 0 t y) • m6_velGrad f t y with hWdef
  set Cw : ℝ := B * Cg with hCwdef
  have hCw0 : 0 ≤ Cw := mul_nonneg hB hCg0
  have hWdec : ∀ y : Phase, ‖W y‖ ≤ Cw * japaneseBracket y ^ (-(8 : ℝ)) := by
    intro y
    rw [norm_smul]
    have hu : ‖u (Φ 0 t y)‖ ≤ B := by simpa [Real.norm_eq_abs] using hub (Φ 0 t y)
    calc ‖u (Φ 0 t y)‖ * ‖m6_velGrad f t y‖
        ≤ B * (Cg * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul hu (hCg t ht y) (norm_nonneg _) hB
      _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) := by rw [hCwdef]; ring
  have hWmeas : Measurable W := by
    have hΦmeas : Measurable fun y : Phase => Φ 0 t y := by
      have hmap : Continuous fun y : Phase => (t, y) := by fun_prop
      have hc : Continuous fun y : Phase => Φ 0 t y :=
        hframe.characteristics.contDiffOn_backward.continuousOn.comp_continuous hmap
          (fun y => ⟨ht, Set.mem_univ _⟩)
      exact hc.measurable
    have huΦ : Measurable fun y : Phase => u (Φ 0 t y) := hu_meas.comp hΦmeas
    have hvel : Measurable fun y : Phase => m6_velGrad f t y := by
      have hfd : Continuous fun y : Phase => fderiv ℝ (f t) y :=
        (h.contDiff_two t ht).continuous_fderiv (by norm_num)
      have hto : Continuous fun L : Phase →L[ℝ] ℝ =>
          (InnerProductSpace.toDual ℝ Pos).symm (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
        fun_prop
      exact (hto.comp hfd).measurable
    exact huΦ.smul hvel
  have hKmeas : Measurable fun y : Phase =>
      rieszKernel 2 (position y - position (Φ t 0 z)) :=
    (pr_rieszKernel_measurable 2).comp
      ((measurable_fst : Measurable fun y : Phase => y.1).sub_const _)
  have hintK : Integrable (fun y : Phase => inner ℝ (W y)
      (rieszKernel 2 (position y - position (Φ t 0 z)))) (volume : Measure Phase) := by
    have hbound := m6_integrable_jb_kernel_phase_shift Cw hCw0
      (position (Φ t 0 z))
    refine hbound.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (continuous_inner.measurable.comp (hWmeas.prodMk hKmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszKernel 2 (position y - position (Φ t 0 z)))‖
          ≤ ‖W y‖ * ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ :=
            norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) *
              ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ :=
            mul_le_mul_of_nonneg_right (hWdec y) (norm_nonneg _)
        _ = Cw * japaneseBracket y ^ (-(8 : ℝ)) *
              ‖rieszKernel 2 (position y - position (Φ t 0 z))‖ := by ring
  have hintE : Integrable (fun y : Phase =>
      inner ℝ (W y) (rieszField 2 f t (position y))) (volume : Measure Phase) := by
    obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
    have hjb : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
        (volume : Measure Phase) := pr_jb_rpow_integrable (r := 8) (by norm_num)
    have hint := hjb.const_mul (Cw * CE)
    refine hint.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · have hEmeas : Measurable fun y : Phase => rieszField 2 f t (position y) :=
        (pl_field_continuous h ht).measurable
      exact (continuous_inner.measurable.comp (hWmeas.prodMk hEmeas)).aestronglyMeasurable
    · calc ‖inner ℝ (W y) (rieszField 2 f t (position y))‖
          ≤ ‖W y‖ * ‖rieszField 2 f t (position y)‖ := norm_inner_le_norm _ _
        _ ≤ (Cw * japaneseBracket y ^ (-(8 : ℝ))) * CE :=
            mul_le_mul (hWdec y) (hCE t ht (position y)) (norm_nonneg _)
              (mul_nonneg hCw0 (Real.rpow_nonneg (japaneseBracket_pos y).le _))
        _ = Cw * CE * japaneseBracket y ^ (-(8 : ℝ)) := by ring
  have hsplit : (∫ y : Phase, inner ℝ (W y)
      (rieszKernel 2 (position y - position (Φ t 0 z)) -
        rieszField 2 f t (position y)))
      = (∫ y : Phase, inner ℝ (W y)
          (rieszKernel 2 (position y - position (Φ t 0 z))))
        - ∫ y : Phase, inner ℝ (W y) (rieszField 2 f t (position y)) := by
    rw [← integral_sub hintK hintE]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => inner_sub_right _ _ _)
  rw [hsplit]
  rfl

theorem m6_adjointAction_joint_continuousOn
    (h : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    {u : ℝ → Phase → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu_cont : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)))
    (hu_bd : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, |u t z| ≤ B) :
    ContinuousOn (fun p : ℝ × Phase =>
      ∫ z', transposedKernel (pulledBackKernel 2 f Φ p.1) p.2 z' * u p.1 z'
        ∂(vlasovMeasure f 0))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  obtain ⟨Cw, hCw0, hWdec⟩ := m6_adjointWeight_decay (f := f) h (Φ := Φ) hB hu_bd
  have hWcont : ContinuousOn (fun p : ℝ × Phase => m6_adjointWeight f Φ u p.1 p.2)
      (S ×ˢ (Set.univ : Set Phase)) :=
    m6_adjointWeight_joint_continuousOn h hframe hu_cont
  have hconv : ContinuousOn (fun p : ℝ × Pos =>
      m6Conv (m6_adjointWeight f Φ u) p.1 p.2) (S ×ˢ (Set.univ : Set Pos)) :=
    m6Conv_joint_continuousOn (T := T) hCw0 hWcont hWdec
  have hE : ContinuousOn (fun t : ℝ =>
      ∫ y : Phase, inner ℝ (m6_adjointWeight f Φ u t y)
        (rieszField 2 f t (position y)) ∂(volume : Measure Phase)) S :=
    m6ETerm_continuousOn h hframe hCw0 hWcont hWdec
  have hxcont : ContinuousOn (fun p : ℝ × Phase =>
      (p.1, position (Φ p.1 0 p.2))) (S ×ˢ (Set.univ : Set Phase)) := by
    refine continuousOn_fst.prodMk ?_
    have hΦcont := hframe.characteristics.contDiffOn.continuousOn
    exact (continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn
      (hΦcont.comp (continuousOn_fst.prodMk continuousOn_snd) (fun p hp => hp))
  have hconvcomp : ContinuousOn (fun p : ℝ × Phase =>
      m6Conv (m6_adjointWeight f Φ u) p.1 (position (Φ p.1 0 p.2)))
      (S ×ˢ (Set.univ : Set Phase)) := by
    let g : ℝ × Pos → ℝ := fun q => m6Conv (m6_adjointWeight f Φ u) q.1 q.2
    have hg : ContinuousOn g (S ×ˢ (Set.univ : Set Pos)) := hconv
    have hx' : ContinuousOn (fun p : ℝ × Phase => (p.1, position (Φ p.1 0 p.2)))
        (S ×ˢ (Set.univ : Set Phase)) := hxcont
    have := hg.comp hx' (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    simpa [g, Function.comp_def] using this
  have hEcomp : ContinuousOn (fun p : ℝ × Phase =>
      ∫ y : Phase, inner ℝ (m6_adjointWeight f Φ u p.1 y)
        (rieszField 2 f p.1 (position y)) ∂(volume : Measure Phase))
      (S ×ˢ (Set.univ : Set Phase)) := by
    let g : ℝ → ℝ := fun t =>
      ∫ y : Phase, inner ℝ (m6_adjointWeight f Φ u t y)
        (rieszField 2 f t (position y)) ∂(volume : Measure Phase)
    have hg : ContinuousOn g S := hE
    have hfst : ContinuousOn (fun p : ℝ × Phase => p.1)
        (S ×ˢ (Set.univ : Set Phase)) := continuous_fst.continuousOn
    have := hg.comp hfst (fun p hp => hp.1)
    simpa [g, Function.comp_def] using this
  refine (hconvcomp.sub hEcomp).congr fun p hp => ?_
  have humeas : Measurable (u p.1) := by
    have hmap : Continuous fun y : Phase => (p.1, y) := by fun_prop
    have hc : Continuous (fun y : Phase => u p.1 y) :=
      hu_cont.comp_continuous hmap (fun y => ⟨hp.1, Set.mem_univ _⟩)
    exact hc.measurable
  have hkey := m6_adjointAction_eq_conv_sub (f := f) (T := T) h hframe hp.1
    (u := u p.1) hB (hu_bd p.1 hp.1) humeas p.2
  -- the two sides agree definitionally after unfolding `m6_adjointWeight`
  exact hkey

end RieszChaos.ProofsB
