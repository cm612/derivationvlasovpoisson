module

public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.ProofsB.BackwardFlowBounds
public import RieszChaos.ProofsB.KernelBridge
public import RieszChaos.ProofsB.RowIntegrability
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The velocity-density `H_{t,g}` for the backward generator

After the change of variables to physical Vlasov coordinates and the score
identity `f_t ψ_t = ∇_v f_t`, the `z`-dependence of the transposed
pulled-back kernel action is a Riesz convolution of the vector-valued
density
`H_{t,g}(x) = ∫_v g(Φ_{0,t}(x,v)) • (f_t ψ_t)(x,v) dv`.
This file proves regularity, decay, integrability and the derivative bound
of `H_{t,g}` from `PathLossProfile` and the flow derivative bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-! ## The velocity gradient `∇_v f_t` -/

/-- `bp_Vf f t z` is the velocity gradient of `f t` at `z`, as an element of
`Pos`: `⟪bp_Vf f t z, w⟫ = ∂_v f_t(z)[w]`. -/
def bp_Vf (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm
    ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))

lemma bp_Vf_inner (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    ⟪bp_Vf f t z, w⟫_ℝ = fderiv ℝ (f t) z ((0 : Pos), w) := by
  unfold bp_Vf
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- `f_t • ψ_t = bp_Vf f t` under `PathLossProfile`. -/
lemma bp_velDensity_eq {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f t z • velocityScore f t z = bp_Vf f t z := by
  rw [pl_velocityScore_formula h ht z]
  unfold bp_Vf
  rw [smul_smul]
  have hne : f t z ≠ 0 := (h.positive t ht z).ne'
  rw [mul_inv_cancel₀ hne, one_smul]

lemma bp_norm_bp_Vf_le (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    ‖bp_Vf f t z‖ ≤ ‖fderiv ℝ (f t) z‖ := by
  refine (InnerProductSpace.toDual ℝ Pos).symm.norm_map _ ▸ ?_
  -- norm of the composite is at most the norm of `fderiv`
  have h1 : ‖(fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
      ‖fderiv ℝ (f t) z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
    ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  calc ‖(fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (f t) z‖ * 1 := by
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖fderiv ℝ (f t) z‖ := mul_one _

/-- The linear map `L ↦ (toDual ℝ Pos).symm (L.comp inr)` has operator norm
at most `1`. -/
lemma bp_norm_toDual_comp_inr_le (L : Phase →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ Pos).symm
        (L.comp (ContinuousLinearMap.inr ℝ Pos Pos))‖ ≤ ‖L‖ := by
  rw [(InnerProductSpace.toDual ℝ Pos).symm.norm_map]
  calc ‖L.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
        ‖L‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖ * 1 :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos) (norm_nonneg _)
    _ = ‖L‖ := mul_one _

/-- The continuous linear map `L ↦ (toDual ℝ Pos).symm (L.comp inr)`. -/
def bp_toDualCompInrCLM : (Phase →L[ℝ] ℝ) →L[ℝ] Pos :=
  LinearMap.mkContinuous
    { toFun := fun L => (InnerProductSpace.toDual ℝ Pos).symm
        (L.comp (ContinuousLinearMap.inr ℝ Pos Pos))
      map_add' := by
        intro L₁ L₂
        rw [ContinuousLinearMap.add_comp]
        exact map_add _ _ _
      map_smul' := by
        intro c L
        rw [ContinuousLinearMap.smul_comp]
        exact map_smul _ _ _ }
    1 (fun L => by simpa using bp_norm_toDual_comp_inr_le L)

lemma bp_toDualCompInrCLM_apply (L : Phase →L[ℝ] ℝ) :
    bp_toDualCompInrCLM L = (InnerProductSpace.toDual ℝ Pos).symm
        (L.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := rfl

lemma bp_norm_bp_toDualCompInrCLM_le : ‖bp_toDualCompInrCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
  rw [one_mul]
  exact bp_norm_toDual_comp_inr_le L

/-- `z ↦ bp_Vf f t z` is `C¹` when `f t` is `C²`. -/
lemma bp_Vf_contDiff {f : ℝ → Phase → ℝ} {t : ℝ} (h2 : ContDiff ℝ 2 (f t)) :
    ContDiff ℝ 1 (bp_Vf f t) := by
  have hfd : ContDiff ℝ 1 (fun z : Phase => fderiv ℝ (f t) z) :=
    h2.fderiv_right (by norm_num)
  have hlin : ContDiff ℝ 1 (fun L : Phase →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ Pos).symm
        (L.comp (ContinuousLinearMap.inr ℝ Pos Pos))) :=
    bp_toDualCompInrCLM.contDiff
  exact hlin.comp hfd

/-- The derivative of `bp_Vf f t` in the phase variable, and its norm bound
by the second iterated derivative of `f t`. -/
lemma bp_Vf_fderiv_norm_le {f : ℝ → Phase → ℝ} {t : ℝ} (h2 : ContDiff ℝ 2 (f t))
    (z : Phase) :
    ‖fderiv ℝ (bp_Vf f t) z‖ ≤ ‖iteratedFDeriv ℝ 2 (f t) z‖ := by
  -- write bp_Vf as a composition and use the chain rule
  let T : (Phase →L[ℝ] ℝ) →L[ℝ] Pos := bp_toDualCompInrCLM
  have hTnorm : ‖T‖ ≤ 1 := bp_norm_bp_toDualCompInrCLM_le
  have hcomp : bp_Vf f t = T ∘ (fun z : Phase => fderiv ℝ (f t) z) := by
    funext z
    rfl
  have hfd_diff : DifferentiableAt ℝ (fun z : Phase => fderiv ℝ (f t) z) z :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  have hTdiff : HasFDerivAt T T (fderiv ℝ (f t) z) := T.hasFDerivAt
  have hchain : HasFDerivAt (bp_Vf f t)
      (T.comp (fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z)) z := by
    rw [hcomp]
    exact hTdiff.comp z hfd_diff.hasFDerivAt
  rw [hchain.fderiv]
  calc ‖T.comp (fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z)‖
      ≤ ‖T‖ * ‖fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z‖ :=
        mul_le_mul_of_nonneg_right hTnorm
          (norm_nonneg (fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z))
    _ = ‖fderiv ℝ (fun z : Phase => fderiv ℝ (f t) z) z‖ := one_mul _
    _ = ‖iteratedFDeriv ℝ 1 (fun z : Phase => fderiv ℝ (f t) z) z‖ :=
        (norm_iteratedFDeriv_one _).symm
    _ = ‖iteratedFDeriv ℝ 2 (f t) z‖ := by
        have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f t) (x := z) (n := 1)
        simpa using this

/-! ## Decay bounds from `rapid_decay_two` -/

lemma bp_decay_fderiv_24 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(24 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 1 (by norm_num) 25
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  rw [show (-(24 : ℝ)) = -((24 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 24,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 24)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 24 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 25 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

lemma bp_decay_iteratedFDeriv_24 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C * japaneseBracket z ^ (-(24 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 2 (by norm_num) 25
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  have hD : 0 ≤ ‖iteratedFDeriv ℝ 2 (f t) z‖ := norm_nonneg _
  rw [show (-(24 : ℝ)) = -((24 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 24,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 24)]
  have hmono : ‖iteratedFDeriv ℝ 2 (f t) z‖ * japaneseBracket z ^ 24 ≤
      ‖iteratedFDeriv ℝ 2 (f t) z‖ * japaneseBracket z ^ 25 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Phase bracket decay with exponent `-12` dominates velocity bracket decay
with exponent `-6`. -/
lemma bp_jb_neg24_le_velocity (x v : Pos) :
    japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) ≤
      (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
  have hsq : japaneseBracket ((x, v) : Phase) ^ (2 : ℕ) = 1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [japaneseBracket_sq]
    simp [phaseNormSq]
    ring
  have hpos : 0 < japaneseBracket ((x, v) : Phase) := japaneseBracket_pos _
  have hb : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hle : 1 + ‖v‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
    have : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    linarith
  have hDpos : 0 < 1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 := by positivity
  have hstep : japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) =
      (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by
    rw [show (-(24 : ℝ)) = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hDpos.le, Real.rpow_natCast]
    congr 1
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, hsq]
  rw [hstep]
  calc (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (-12 : ℝ)
      ≤ (1 + ‖v‖ ^ 2) ^ (-12 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hb hle (by norm_num)
    _ ≤ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖v‖]) (by norm_num)

/-! ## The velocity density `H_{t,g}` -/

/-- `H_{t,g}(x) = ∫_v g(Φ_{0,t}(x,v)) • ∇_v f_t(x,v) dv`. -/
def bp_Hv (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (g : Phase → ℝ)
    (x : Pos) : Pos :=
  ∫ v : Pos, g (Φ 0 t (x, v)) • bp_Vf f t (x, v) ∂(volume : Measure Pos)

/-- Derivative candidate in `x` of `bp_Hv f Φ t g`. -/
def bp_HvD (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (g : Phase → ℝ)
    (x v : Pos) : Pos →L[ℝ] Pos :=
  ((fderiv ℝ g (Φ 0 t (x, v))).comp
      ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))
  + g (Φ 0 t (x, v)) •
      ((fderiv ℝ (bp_Vf f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))

lemma bp_norm_HvD_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A MΦ C1 C2 : ℝ}
    (hMΦ : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ)
    (hC1 : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)))
    (hC2 : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)))
    (hgval : ∀ z : Phase, |g z| ≤ A) (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A)
    (x v : Pos) :
    ‖bp_HvD f Φ t g x v‖ ≤ (A * (MΦ * C1) + A * C2) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  -- nonnegativity of the constants
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hMΦ0 : 0 ≤ MΦ := by
    have h := hMΦ 0
    have := norm_nonneg (fderiv ℝ (fun w : Phase => Φ 0 t w) 0)
    linarith
  have hC10 : 0 ≤ C1 := by
    have h := hC1 0
    have hpos : 0 < japaneseBracket (0 : Phase) ^ (-(24 : ℝ)) :=
      Real.rpow_pos_of_pos (japaneseBracket_pos _) _
    have := norm_nonneg (fderiv ℝ (f t) 0)
    by_contra hneg
    push Not at hneg
    nlinarith
  have hC20 : 0 ≤ C2 := by
    have h := hC2 0
    have hpos : 0 < japaneseBracket (0 : Phase) ^ (-(24 : ℝ)) :=
      Real.rpow_pos_of_pos (japaneseBracket_pos _) _
    have := norm_nonneg (iteratedFDeriv ℝ 2 (f t) 0)
    by_contra hneg
    push Not at hneg
    nlinarith
  have hjb : japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) ≤ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
    bp_jb_neg24_le_velocity x v
  have hvel0 : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hVf : ‖bp_Vf f t (x, v)‖ ≤ C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
    refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1 (x, v)).trans ?_)
    exact mul_le_mul_of_nonneg_left hjb hC10
  have hDVf : ‖fderiv ℝ (bp_Vf f t) (x, v)‖ ≤ C2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
    refine (bp_Vf_fderiv_norm_le h2 (x, v)).trans ((hC2 (x, v)).trans ?_)
    exact mul_le_mul_of_nonneg_left hjb hC20
  have hterm1 : ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
      ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖
      ≤ (A * MΦ) * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
    have hc : ‖(fderiv ℝ g (Φ 0 t (x, v))).comp
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤ A * MΦ := by
      have h1 : ‖(fderiv ℝ g (Φ 0 t (x, v))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤
          ‖fderiv ℝ g (Φ 0 t (x, v))‖ *
            ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
              (ContinuousLinearMap.inl ℝ Pos Pos)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h2' : ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ MΦ := by
        calc ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
              (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
              ‖fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)‖ *
                ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ MΦ * 1 :=
              mul_le_mul (hMΦ (x, v)) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
                (norm_nonneg _) hMΦ0
          _ = MΦ := mul_one _
      calc ‖(fderiv ℝ g (Φ 0 t (x, v))).comp _‖
          ≤ ‖fderiv ℝ g (Φ 0 t (x, v))‖ * _ := h1
        _ ≤ A * MΦ :=
            mul_le_mul (hgd _) h2' (norm_nonneg _) hA0
    calc ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖
        = ‖(fderiv ℝ g (Φ 0 t (x, v))).comp
            ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
              (ContinuousLinearMap.inl ℝ Pos Pos))‖ * ‖bp_Vf f t (x, v)‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ (A * MΦ) * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) :=
          mul_le_mul hc hVf (norm_nonneg _) (mul_nonneg hA0 hMΦ0)
  have hterm2 : ‖g (Φ 0 t (x, v)) •
      ((fderiv ℝ (bp_Vf f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))‖
      ≤ A * (C2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcomp : ‖(fderiv ℝ (bp_Vf f t) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ C2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
      calc ‖(fderiv ℝ (bp_Vf f t) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
            ‖fderiv ℝ (bp_Vf f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (bp_Vf f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (bp_Vf f t) (x, v)‖ := mul_one _
        _ ≤ C2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := hDVf
    exact mul_le_mul (hgval _) hcomp (norm_nonneg _) hA0
  calc ‖bp_HvD f Φ t g x v‖
      ≤ ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖ +
        ‖g (Φ 0 t (x, v)) •
          ((fderiv ℝ (bp_Vf f t) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))‖ := norm_add_le _ _
    _ ≤ (A * MΦ) * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) +
          A * (C2 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := add_le_add hterm1 hterm2
    _ = (A * (MΦ * C1) + A * C2) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by ring

/-- Phase bracket decay with exponent `-12` factors into position and
velocity brackets. -/
lemma bp_jb_neg24_le_prod (x v : Pos) :
    japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) ≤
      (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
  have hsq : japaneseBracket ((x, v) : Phase) ^ (2 : ℕ) = 1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [japaneseBracket_sq]
    simp [phaseNormSq]
    ring
  have hpos : 0 < japaneseBracket ((x, v) : Phase) := japaneseBracket_pos _
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hv : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hDpos : 0 < 1 + ‖x‖ ^ 2 + ‖v‖ ^ 2 := by positivity
  have hstep : japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) =
      (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by
    rw [show (-(24 : ℝ)) = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hDpos.le, Real.rpow_natCast]
    congr 1
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, hsq]
  rw [hstep]
  have hprod : (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) ≤ (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ ^ 2), sq_nonneg (‖v‖ ^ 2),
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖v‖), sq_nonneg (‖x‖ ^ 2 - ‖v‖ ^ 2)]
  have hposp : 0 < (1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2) := mul_pos hx hv
  have h1 : ((1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (2 : ℕ)) ^ (-6 : ℝ) ≤
      ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ (-6 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hposp hprod (by norm_num)
  have hL : ((1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (2 : ℕ)) ^ (-6 : ℝ) =
      (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) ^ (-12 : ℝ) := by
    rw [← Real.rpow_natCast (1 + ‖x‖ ^ 2 + ‖v‖ ^ 2) 2,
      ← Real.rpow_mul hDpos.le]
    norm_num
  have hR : ((1 + ‖x‖ ^ 2) * (1 + ‖v‖ ^ 2)) ^ (-6 : ℝ) =
      (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
    Real.mul_rpow hx.le hv.le
  rw [← hL, ← hR]
  exact h1

/-- Joint continuity of the derivative candidate `bp_HvD`. -/
lemma bp_continuous_HvD {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} (hg0 : ContDiff ℝ 1 g) :
    Continuous fun p : Pos × Pos => bp_HvD f Φ t g p.1 p.2 := by
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hΦcd : ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := bp_flow_back_contDiff hframe ht
  have hVfcd : ContDiff ℝ 1 (bp_Vf f t) := bp_Vf_contDiff h2
  have hγ : Continuous fun p : Pos × Pos => Φ 0 t (p.1, p.2) :=
    hΦcd.continuous.comp (continuous_fst.prodMk continuous_snd)
  have hDg : Continuous fun p : Pos × Pos => fderiv ℝ g (Φ 0 t (p.1, p.2)) :=
    (hg0.continuous_fderiv (by simp)).comp hγ
  have hDΦ : Continuous fun p : Pos × Pos =>
      fderiv ℝ (fun w : Phase => Φ 0 t w) (p.1, p.2) :=
    (hΦcd.continuous_fderiv (by simp)).comp (continuous_fst.prodMk continuous_snd)
  have hVfc : Continuous fun p : Pos × Pos => bp_Vf f t (p.1, p.2) :=
    hVfcd.continuous.comp (continuous_fst.prodMk continuous_snd)
  have hDVf : Continuous fun p : Pos × Pos =>
      fderiv ℝ (bp_Vf f t) (p.1, p.2) :=
    (hVfcd.continuous_fderiv (by simp)).comp (continuous_fst.prodMk continuous_snd)
  have hsmR : Continuous fun p : StrongDual ℝ Pos × Pos => p.1.smulRight p.2 :=
    (StrongDual.smulRightL ℝ Pos Pos).continuous₂
  have hterm1 : Continuous fun p : Pos × Pos =>
      ((fderiv ℝ g (Φ 0 t (p.1, p.2))).comp
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (p.1, p.2)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (p.1, p.2)) := by
    have hcomp : Continuous fun p : Pos × Pos =>
        (fderiv ℝ g (Φ 0 t (p.1, p.2))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (p.1, p.2)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)) :=
      hDg.clm_comp (hDΦ.clm_comp continuous_const)
    exact hsmR.comp (hcomp.prodMk hVfc)
  have hterm2 : Continuous fun p : Pos × Pos =>
      g (Φ 0 t (p.1, p.2)) •
        ((fderiv ℝ (bp_Vf f t) (p.1, p.2)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)) :=
    (hg0.continuous.comp hγ).smul (hDVf.clm_comp continuous_const)
  exact hterm1.add hterm2

lemma bp_continuous_HvD_right {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} (hg0 : ContDiff ℝ 1 g) (x : Pos) :
    Continuous fun v : Pos => bp_HvD f Φ t g x v := by
  have hEq : ((fun p : Pos × Pos => bp_HvD f Φ t g p.1 p.2) ∘
      (fun v : Pos => (x, v))) = fun v : Pos => bp_HvD f Φ t g x v := rfl
  rw [← hEq]
  exact (bp_continuous_HvD hbase hframe ht hg0).comp
    (continuous_const.prodMk continuous_id)

lemma bp_continuous_HvD_left {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} (hg0 : ContDiff ℝ 1 g) (v : Pos) :
    Continuous fun x : Pos => bp_HvD f Φ t g x v := by
  have hEq : ((fun p : Pos × Pos => bp_HvD f Φ t g p.1 p.2) ∘
      (fun x : Pos => (x, v))) = fun x : Pos => bp_HvD f Φ t g x v := rfl
  rw [← hEq]
  exact (bp_continuous_HvD hbase hframe ht hg0).comp
    (continuous_id.prodMk continuous_const)

/-- `bp_Hv` is differentiable in `x` with the expected derivative. -/
theorem bp_Hv_hasFDerivAt {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) (x : Pos) :
    HasFDerivAt (bp_Hv f Φ t g)
      (∫ v : Pos, bp_HvD f Φ t g x v ∂(volume : Measure Pos)) x := by
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bp_flow_back_fderiv_bound hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  obtain ⟨C2, hC20, hC2⟩ := bp_decay_iteratedFDeriv_24 hbase
  have hMΦt : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ :=
    fun z => hMΦ t ht z
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have hC2t : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC2 t ht z
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hΦcd : ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := bp_flow_back_contDiff hframe ht
  have hVfcd : ContDiff ℝ 1 (bp_Vf f t) := bp_Vf_contDiff h2
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  let bound : Pos → ℝ := fun v => (A * ((MΦ + 1) * C1 + C2)) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)).const_mul _
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable
      (fun v : Pos => g (Φ 0 t (x', v)) • bp_Vf f t (x', v)) (volume : Measure Pos) := by
    refine Filter.Eventually.of_forall fun x' => ?_
    have hc1 : Continuous (fun v : Pos => g (Φ 0 t (x', v))) :=
      hg0.continuous.comp (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun v : Pos => bp_Vf f t (x', v)) :=
      hVfcd.continuous.comp (continuous_const.prodMk continuous_id)
    exact (hc1.smul hc2).aestronglyMeasurable
  have hF_int : Integrable (fun v : Pos => g (Φ 0 t (x, v)) • bp_Vf f t (x, v))
      (volume : Measure Pos) := by
    have hc1 : Continuous (fun v : Pos => g (Φ 0 t (x, v))) :=
      hg0.continuous.comp (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun v : Pos => bp_Vf f t (x, v)) :=
      hVfcd.continuous.comp (continuous_const.prodMk continuous_id)
    have hmeas : AEStronglyMeasurable
        (fun v : Pos => g (Φ 0 t (x, v)) • bp_Vf f t (x, v)) (volume : Measure Pos) :=
      (hc1.smul hc2).aestronglyMeasurable
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
    have hjb : japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) ≤
        (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := bp_jb_neg24_le_velocity x v
    have hVf : ‖bp_Vf f t (x, v)‖ ≤ C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
      refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1t (x, v)).trans ?_)
      exact mul_le_mul_of_nonneg_left hjb hC10
    have hgabs : ‖g (Φ 0 t (x, v))‖ ≤ A := by
      simpa [Real.norm_eq_abs] using hgval (Φ 0 t (x, v))
    have h1 : ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖ ≤
        A * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
      rw [norm_smul]
      exact mul_le_mul hgabs hVf (norm_nonneg _) hA0
    calc ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖
        ≤ A * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := h1
      _ ≤ (A * ((MΦ + 1) * C1 + C2)) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by
          have hcoef : A * C1 ≤ A * ((MΦ + 1) * C1 + C2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [hMΦ0, hC10, hC20]) hA0
          calc A * (C1 * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))
              = (A * C1) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := by ring
            _ ≤ (A * ((MΦ + 1) * C1 + C2)) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
                mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
      _ = bound v := rfl
  have hF'_meas : AEStronglyMeasurable (fun v : Pos => bp_HvD f Φ t g x v)
      (volume : Measure Pos) :=
    (bp_continuous_HvD_right hbase hframe ht hg0 x).aestronglyMeasurable
  have h_bound : ∀ᵐ v ∂(volume : Measure Pos), ∀ x' ∈ (univ : Set Pos),
      ‖bp_HvD f Φ t g x' v‖ ≤ bound v := by
    refine Filter.Eventually.of_forall fun v x' _ => ?_
    have hle := bp_norm_HvD_le hbase hframe ht hMΦt hC1t hC2t hgval hgd x' v
    refine hle.trans ?_
    have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
      have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
  have h_diff : ∀ᵐ v ∂(volume : Measure Pos), ∀ x' ∈ (univ : Set Pos),
      HasFDerivAt (fun x'' : Pos => g (Φ 0 t (x'', v)) • bp_Vf f t (x'', v))
        (bp_HvD f Φ t g x' v) x' := by
    refine Filter.Eventually.of_forall fun v x' _ => ?_
    have hγ : HasFDerivAt (fun x'' : Pos => Φ 0 t (x'', v))
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x', v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)) x' := by
      have h0 : HasFDerivAt (fun x'' : Pos => (x'', v))
          (ContinuousLinearMap.inl ℝ Pos Pos) x' := hasFDerivAt_prodMk_left x' v
      have h1 : HasFDerivAt (fun w : Phase => Φ 0 t w)
          (fderiv ℝ (fun w : Phase => Φ 0 t w) (x', v)) (x', v) :=
        ((hΦcd.differentiable one_ne_zero) (x', v)).hasFDerivAt
      exact h1.comp x' h0
    have hc : HasFDerivAt (fun x'' : Pos => g (Φ 0 t (x'', v)))
        ((fderiv ℝ g (Φ 0 t (x', v))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x', v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))) x' :=
      ((hg0.differentiable one_ne_zero) (Φ 0 t (x', v))).hasFDerivAt.comp x' hγ
    have hvf : HasFDerivAt (fun x'' : Pos => bp_Vf f t (x'', v))
        ((fderiv ℝ (bp_Vf f t) (x', v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)) x' := by
      have h0 : HasFDerivAt (fun x'' : Pos => (x'', v))
          (ContinuousLinearMap.inl ℝ Pos Pos) x' := hasFDerivAt_prodMk_left x' v
      exact ((hVfcd.differentiable one_ne_zero) (x', v)).hasFDerivAt.comp x' h0
    have hsm := hc.smul hvf
    have hfun : ((fun x'' : Pos => g (Φ 0 t (x'', v))) •
        fun x'' : Pos => bp_Vf f t (x'', v)) =
        fun x'' : Pos => g (Φ 0 t (x'', v)) • bp_Vf f t (x'', v) := by
      funext w; rfl
    have hder : g (Φ 0 t (x', v)) • ((fderiv ℝ (bp_Vf f t) (x', v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)) +
        ((fderiv ℝ g (Φ 0 t (x', v))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x', v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x', v)) =
        bp_HvD f Φ t g x' v := by
      simp only [bp_HvD]
      rw [add_comm]
    rw [hfun, hder] at hsm
    exact hsm
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
    (F := fun (x' : Pos) (v : Pos) => g (Φ 0 t (x', v)) • bp_Vf f t (x', v))
    (F' := fun (x' : Pos) (v : Pos) => bp_HvD f Φ t g x' v)
    (bound := bound) (s := (univ : Set Pos)) (x₀ := x)
    Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hfun : bp_Hv f Φ t g =
      fun x' : Pos => ∫ v : Pos, g (Φ 0 t (x', v)) • bp_Vf f t (x', v) := rfl
  rw [hfun]
  exact hmain

/-- The velocity density `bp_Hv` is `C¹` in `x`. -/
theorem bp_Hv_contDiff {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ContDiff ℝ 1 (bp_Hv f Φ t g) := by
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bp_flow_back_fderiv_bound hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  obtain ⟨C2, hC20, hC2⟩ := bp_decay_iteratedFDeriv_24 hbase
  have hMΦt : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ :=
    fun z => hMΦ t ht z
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have hC2t : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC2 t ht z
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  let bound : Pos → ℝ := fun v => (A * ((MΦ + 1) * C1 + C2)) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)).const_mul _
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (bp_Hv_hasFDerivAt hbase hframe ht hg0 hgval hgd x).differentiableAt, ?_⟩
  have hfeq : fderiv ℝ (bp_Hv f Φ t g) =
      fun x : Pos => ∫ v : Pos, bp_HvD f Φ t g x v ∂(volume : Measure Pos) := by
    funext x
    exact (bp_Hv_hasFDerivAt hbase hframe ht hg0 hgval hgd x).fderiv
  rw [hfeq]
  refine continuous_of_dominated (μ := (volume : Measure Pos)) (bound := bound) ?_ ?_ hbound_int ?_
  · intro x
    exact (bp_continuous_HvD_right hbase hframe ht hg0 x).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun v => ?_
    have hle := bp_norm_HvD_le hbase hframe ht hMΦt hC1t hC2t hgval hgd x v
    refine hle.trans ?_
    have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
      have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
  · refine Filter.Eventually.of_forall fun v => ?_
    exact bp_continuous_HvD_left hbase hframe ht hg0 v

/-- Uniform derivative bound for the velocity density `bp_Hv`. -/
theorem bp_Hv_fderiv_norm_le_uniform {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      ∀ x : Pos, ‖fderiv ℝ (bp_Hv f Φ t g) x‖ ≤ C * A := by
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bp_flow_back_fderiv_bound hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  obtain ⟨C2, hC20, hC2⟩ := bp_decay_iteratedFDeriv_24 hbase
  have hKvel0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨((MΦ + 1) * C1 + C2) * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)),
    mul_nonneg (by positivity) hKvel0, ?_⟩
  intro t ht g A hg0 hgval hgd x
  have hMΦt : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ :=
    fun z => hMΦ t ht z
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have hC2t : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC2 t ht z
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  let Kvel : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)
  have hder := bp_Hv_hasFDerivAt hbase hframe ht hg0 hgval hgd x
  rw [hder.fderiv]
  have hint : Integrable (fun v : Pos => bp_HvD f Φ t g x v) (volume : Measure Pos) := by
    refine ((integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)).const_mul
      (A * ((MΦ + 1) * C1 + C2))).mono'
      (bp_continuous_HvD_right hbase hframe ht hg0 x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hle := bp_norm_HvD_le hbase hframe ht hMΦt hC1t hC2t hgval hgd x v
    refine hle.trans ?_
    have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
      have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
      nlinarith
    exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
  calc ‖∫ v : Pos, bp_HvD f Φ t g x v ∂(volume : Measure Pos)‖
      ≤ ∫ v : Pos, ‖bp_HvD f Φ t g x v‖ ∂(volume : Measure Pos) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, (A * ((MΦ + 1) * C1 + C2)) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)
          ∂(volume : Measure Pos) := by
        refine integral_mono hint.norm
          ((integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)).const_mul _) ?_
        intro v
        have hle := bp_norm_HvD_le hbase hframe ht hMΦt hC1t hC2t hgval hgd x v
        refine hle.trans ?_
        have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
          have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) _)
    _ = ((MΦ + 1) * C1 + C2) * Kvel * A := by
        rw [integral_const_mul]
        simp only [Kvel]
        ring

theorem bp_Hv_fderiv_norm_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, ‖fderiv ℝ (bp_Hv f Φ t g) x‖ ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := bp_Hv_fderiv_norm_le_uniform hbase hframe
  exact ⟨C, hC0, hC t ht g A hg0 hgval hgd⟩

/-- Uniform value bound and integrability of the velocity density `bp_Hv`. -/
theorem bp_Hv_integrable_and_norm_le_uniform {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      Integrable (bp_Hv f Φ t g) (volume : Measure Pos) ∧
      (∀ x : Pos, ‖bp_Hv f Φ t g x‖ ≤ C * A) ∧
      (∫ x : Pos, ‖bp_Hv f Φ t g x‖ ∂(volume : Measure Pos) ≤ C * A) := by
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  have hintK : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hIntx : Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hKvel0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hKx0 : 0 ≤ ∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos) :=
    integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
  refine ⟨(C1 * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos))) *
      (1 + (∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos))),
    mul_nonneg (mul_nonneg hC10 hKvel0) (by positivity), ?_⟩
  intro t ht g A hg0 hgval hgd
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hΦcd : ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := bp_flow_back_contDiff hframe ht
  have hVfcd : ContDiff ℝ 1 (bp_Vf f t) := bp_Vf_contDiff h2
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  let Kvel : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)
  let Kx : ℝ := ∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)
  have hKvel0' : 0 ≤ Kvel := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hcont : Continuous (bp_Hv f Φ t g) :=
    (bp_Hv_contDiff hbase hframe ht hg0 hgval hgd).continuous
  have hnorm : ∀ x : Pos, ‖bp_Hv f Φ t g x‖ ≤
      (C1 * Kvel) * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
    intro x
    have hc1 : Continuous (fun v : Pos => g (Φ 0 t (x, v))) :=
      hg0.continuous.comp (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))
    have hc2 : Continuous (fun v : Pos => bp_Vf f t (x, v)) :=
      hVfcd.continuous.comp (continuous_const.prodMk continuous_id)
    have hint_prod : Integrable (fun v : Pos =>
        A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))))
        (volume : Measure Pos) :=
      ((hintK.const_mul ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ))).const_mul C1).const_mul A
    have hle : ∀ v : Pos, ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖ ≤
        A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) := by
      intro v
      rw [norm_smul]
      have hgabs : ‖g (Φ 0 t (x, v))‖ ≤ A := by
        simpa [Real.norm_eq_abs] using hgval (Φ 0 t (x, v))
      have hVf : ‖bp_Vf f t (x, v)‖ ≤
          C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
        refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1t (x, v)).trans ?_)
        exact mul_le_mul_of_nonneg_left (bp_jb_neg24_le_prod x v) hC10
      exact mul_le_mul hgabs hVf (norm_nonneg _) hA0
    have hmaj : ‖bp_Hv f Φ t g x‖ ≤
        ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
          (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := by
      calc ‖bp_Hv f Φ t g x‖
          = ‖∫ v : Pos, g (Φ 0 t (x, v)) • bp_Vf f t (x, v)
              ∂(volume : Measure Pos)‖ := rfl
        _ ≤ ∫ v : Pos, ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖
              ∂(volume : Measure Pos) := norm_integral_le_integral_norm _
        _ ≤ ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
              (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := by
            have hint_norm : Integrable (fun v : Pos =>
                ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖) (volume : Measure Pos) :=
              hint_prod.mono' (hc1.smul hc2).norm.aestronglyMeasurable
                (Filter.Eventually.of_forall fun v => by
                  simpa [Real.norm_eq_abs] using hle v)
            exact integral_mono hint_norm
              ((hintK.const_mul ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ))).const_mul C1 |>.const_mul A) hle
    calc ‖bp_Hv f Φ t g x‖
        ≤ ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
            (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := hmaj
      _ = (C1 * Kvel) * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
          simp only [Kvel]
          rw [show (fun v : Pos => A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
              (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)))) =
            fun v : Pos => (A * C1 * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) *
              (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) from by
            funext v; ring]
          rw [integral_const_mul]
          ring
  have hint_H : Integrable (bp_Hv f Φ t g) (volume : Measure Pos) := by
    refine (hIntx.const_mul ((C1 * Kvel) * A)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hnorm x
  have hL1 : ∫ x : Pos, ‖bp_Hv f Φ t g x‖ ∂(volume : Measure Pos) ≤
      (C1 * Kvel) * A * Kx := by
    calc ∫ x : Pos, ‖bp_Hv f Φ t g x‖ ∂(volume : Measure Pos)
        ≤ ∫ x : Pos, (C1 * Kvel) * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)
            ∂(volume : Measure Pos) :=
          integral_mono hint_H.norm (hIntx.const_mul _) hnorm
      _ = (C1 * Kvel) * A * Kx := by
          rw [integral_const_mul]
  refine ⟨hint_H, fun x => ?_, ?_⟩
  · calc ‖bp_Hv f Φ t g x‖
        ≤ (C1 * Kvel) * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := hnorm x
      _ ≤ (C1 * Kvel) * A := by
          have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
          have hle1 : (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
          have h0 : 0 ≤ (C1 * Kvel) * A := mul_nonneg (mul_nonneg hC10 hKvel0') hA0
          nlinarith
      _ ≤ (C1 * Kvel) * (1 + Kx) * A := by
          have h1 : (1 : ℝ) ≤ 1 + Kx := by linarith
          calc (C1 * Kvel) * A = (C1 * Kvel) * A * 1 := (mul_one _).symm
            _ ≤ (C1 * Kvel) * A * (1 + Kx) := by
                exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hC10 hKvel0') hA0)
            _ = (C1 * Kvel) * (1 + Kx) * A := by ring
  · calc ∫ x : Pos, ‖bp_Hv f Φ t g x‖ ∂(volume : Measure Pos)
        ≤ (C1 * Kvel) * A * Kx := hL1
      _ ≤ (C1 * Kvel) * (1 + Kx) * A := by
          have hKxle : Kx ≤ 1 + Kx := by linarith
          have h1' := mul_le_mul_of_nonneg_left hKxle
            (mul_nonneg (mul_nonneg hC10 hKvel0') hA0)
          calc (C1 * Kvel) * A * Kx ≤ (C1 * Kvel) * A * (1 + Kx) := h1'
            _ = (C1 * Kvel) * (1 + Kx) * A := by ring

theorem bp_Hv_integrable_and_norm_le {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A : ℝ}
    (hg0 : ContDiff ℝ 1 g) (hgval : ∀ z : Phase, |g z| ≤ A)
    (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ Integrable (bp_Hv f Φ t g) (volume : Measure Pos) ∧
      (∀ x : Pos, ‖bp_Hv f Φ t g x‖ ≤ C * A) ∧
      (∫ x : Pos, ‖bp_Hv f Φ t g x‖ ∂(volume : Measure Pos) ≤ C * A) := by
  obtain ⟨C, hC0, hC⟩ := bp_Hv_integrable_and_norm_le_uniform hbase hframe
  exact ⟨C, hC0, hC t ht g A hg0 hgval hgd⟩

/-- Stronger product-decay version of `bp_norm_HvD_le`: the derivative
candidate retains the position decay `(1+‖x‖²)^{-6}`. -/
lemma bp_norm_HvD_le_prod {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {g : Phase → ℝ} {A MΦ C1 C2 : ℝ}
    (hMΦ : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ)
    (hC1 : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)))
    (hC2 : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)))
    (hgval : ∀ z : Phase, |g z| ≤ A) (hgd : ∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A)
    (x v : Pos) :
    ‖bp_HvD f Φ t g x v‖ ≤
      (A * (MΦ * C1) + A * C2) *
        ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hMΦ0 : 0 ≤ MΦ := by
    have h := hMΦ 0
    have := norm_nonneg (fderiv ℝ (fun w : Phase => Φ 0 t w) 0)
    linarith
  have hC10 : 0 ≤ C1 := by
    have h := hC1 0
    have hpos : 0 < japaneseBracket (0 : Phase) ^ (-(24 : ℝ)) :=
      Real.rpow_pos_of_pos (japaneseBracket_pos _) _
    have := norm_nonneg (fderiv ℝ (f t) 0)
    by_contra hneg
    push Not at hneg
    nlinarith
  have hC20 : 0 ≤ C2 := by
    have h := hC2 0
    have hpos : 0 < japaneseBracket (0 : Phase) ^ (-(24 : ℝ)) :=
      Real.rpow_pos_of_pos (japaneseBracket_pos _) _
    have := norm_nonneg (iteratedFDeriv ℝ 2 (f t) 0)
    by_contra hneg
    push Not at hneg
    nlinarith
  have hjb : japaneseBracket ((x, v) : Phase) ^ (-(24 : ℝ)) ≤
      (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) :=
    bp_jb_neg24_le_prod x v
  have hqx0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hqv0 : 0 ≤ (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hVf : ‖bp_Vf f t (x, v)‖ ≤
      C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
    refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1 (x, v)).trans ?_)
    exact mul_le_mul_of_nonneg_left hjb hC10
  have hDVf : ‖fderiv ℝ (bp_Vf f t) (x, v)‖ ≤
      C2 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
    refine (bp_Vf_fderiv_norm_le h2 (x, v)).trans ((hC2 (x, v)).trans ?_)
    exact mul_le_mul_of_nonneg_left hjb hC20
  let Q : ℝ := (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)
  have hQ0 : 0 ≤ Q := mul_nonneg hqx0 hqv0
  have hc_bound : ‖(fderiv ℝ g (Φ 0 t (x, v))).comp
      ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤ A * MΦ := by
    have h1 : ‖(fderiv ℝ g (Φ 0 t (x, v))).comp
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤
        ‖fderiv ℝ g (Φ 0 t (x, v))‖ *
          ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h2' : ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ MΦ := by
      calc ‖(fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
            ‖fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)‖ *
              ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ MΦ * 1 :=
            mul_le_mul (hMΦ (x, v)) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _) hMΦ0
        _ = MΦ := mul_one _
    calc ‖(fderiv ℝ g (Φ 0 t (x, v))).comp _‖
        ≤ ‖fderiv ℝ g (Φ 0 t (x, v))‖ * _ := h1
      _ ≤ A * MΦ := mul_le_mul (hgd _) h2' (norm_nonneg _) hA0
  have hterm1 : ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
      ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖
      ≤ (A * MΦ) * (C1 * Q) := by
    calc ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
        ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖
        = ‖(fderiv ℝ g (Φ 0 t (x, v))).comp _‖ * ‖bp_Vf f t (x, v)‖ :=
          ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ (A * MΦ) * (C1 * Q) :=
          mul_le_mul hc_bound hVf (norm_nonneg _) (mul_nonneg hA0 hMΦ0)
  have hterm2 : ‖g (Φ 0 t (x, v)) •
      ((fderiv ℝ (bp_Vf f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))‖
      ≤ A * (C2 * Q) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hcomp : ‖(fderiv ℝ (bp_Vf f t) (x, v)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ C2 * Q := by
      calc ‖(fderiv ℝ (bp_Vf f t) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
            ‖fderiv ℝ (bp_Vf f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (bp_Vf f t) (x, v)‖ * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
              (norm_nonneg _)
        _ = ‖fderiv ℝ (bp_Vf f t) (x, v)‖ := mul_one _
        _ ≤ C2 * Q := hDVf
    exact mul_le_mul (hgval _) hcomp (norm_nonneg _) hA0
  calc ‖bp_HvD f Φ t g x v‖
      ≤ ‖((fderiv ℝ g (Φ 0 t (x, v))).comp
          ((fderiv ℝ (fun w : Phase => Φ 0 t w) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))).smulRight (bp_Vf f t (x, v))‖ +
        ‖g (Φ 0 t (x, v)) •
          ((fderiv ℝ (bp_Vf f t) (x, v)).comp
            (ContinuousLinearMap.inl ℝ Pos Pos))‖ := norm_add_le _ _
    _ ≤ (A * MΦ) * (C1 * Q) + A * (C2 * Q) := add_le_add hterm1 hterm2
    _ = (A * (MΦ * C1) + A * C2) * Q := by ring

/-- Uniform weighted value bound for the velocity density `bp_Hv`. -/
theorem bp_Hv_weighted_bound_uniform {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      ∀ x : Pos, ‖bp_Hv f Φ t g x‖ ≤ C * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  have hintK : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hintK0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨C1 * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)),
    mul_nonneg hC10 hintK0, ?_⟩
  intro t ht g A hg0 hgval hgd x
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have h2 : ContDiff ℝ 2 (f t) := hbase.contDiff_two t ht
  have hΦcd : ContDiff ℝ 1 (fun w : Phase => Φ 0 t w) := bp_flow_back_contDiff hframe ht
  have hVfcd : ContDiff ℝ 1 (bp_Vf f t) := bp_Vf_contDiff h2
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hc1 : Continuous (fun v : Pos => g (Φ 0 t (x, v))) :=
    hg0.continuous.comp (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))
  have hc2 : Continuous (fun v : Pos => bp_Vf f t (x, v)) :=
    hVfcd.continuous.comp (continuous_const.prodMk continuous_id)
  have hqx0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hint_prod : Integrable (fun v : Pos =>
      A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))))
      (volume : Measure Pos) :=
    ((hintK.const_mul ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ))).const_mul C1).const_mul A
  have hle : ∀ v : Pos, ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖ ≤
      A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) := by
    intro v
    rw [norm_smul]
    have hgabs : ‖g (Φ 0 t (x, v))‖ ≤ A := by
      simpa [Real.norm_eq_abs] using hgval (Φ 0 t (x, v))
    have hVf : ‖bp_Vf f t (x, v)‖ ≤
        C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := by
      refine (bp_norm_bp_Vf_le f t (x, v)).trans ((hC1t (x, v)).trans ?_)
      exact mul_le_mul_of_nonneg_left (bp_jb_neg24_le_prod x v) hC10
    exact mul_le_mul hgabs hVf (norm_nonneg _) hA0
  have hmaj : ‖bp_Hv f Φ t g x‖ ≤
      ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
        (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := by
    calc ‖bp_Hv f Φ t g x‖
        = ‖∫ v : Pos, g (Φ 0 t (x, v)) • bp_Vf f t (x, v)
            ∂(volume : Measure Pos)‖ := rfl
      _ ≤ ∫ v : Pos, ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖
            ∂(volume : Measure Pos) := norm_integral_le_integral_norm _
      _ ≤ ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
            (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := by
          have hint_norm : Integrable (fun v : Pos =>
              ‖g (Φ 0 t (x, v)) • bp_Vf f t (x, v)‖) (volume : Measure Pos) :=
            hint_prod.mono' (hc1.smul hc2).norm.aestronglyMeasurable
              (Filter.Eventually.of_forall fun v => by
                simpa [Real.norm_eq_abs] using hle v)
          exact integral_mono hint_norm hint_prod hle
  calc ‖bp_Hv f Φ t g x‖
      ≤ ∫ v : Pos, A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
          (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) ∂(volume : Measure Pos) := hmaj
    _ = (C1 * (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos))) *
          A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
        rw [show (fun v : Pos => A * (C1 * ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) *
            (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)))) =
          fun v : Pos => (A * C1 * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) *
            (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) from by
          funext v; ring]
        rw [integral_const_mul]
        ring

/-- Uniform weighted derivative bound for the velocity density `bp_Hv`. -/
theorem bp_Hv_fderiv_weighted_bound_uniform {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ (g : Phase → ℝ) (A : ℝ),
      ContDiff ℝ 1 g → (∀ z : Phase, |g z| ≤ A) → (∀ z : Phase, ‖fderiv ℝ g z‖ ≤ A) →
      ∀ x : Pos, ‖fderiv ℝ (bp_Hv f Φ t g) x‖ ≤ C * A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
  obtain ⟨MΦ, hMΦ0, hMΦ⟩ := bp_flow_back_fderiv_bound hbase hframe
  obtain ⟨C1, hC10, hC1⟩ := bp_decay_fderiv_24 hbase
  obtain ⟨C2, hC20, hC2⟩ := bp_decay_iteratedFDeriv_24 hbase
  have hintK : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 6) (by norm_num)
  have hintK0 : 0 ≤ ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos) :=
    integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨((MΦ + 1) * C1 + C2) *
      (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)),
    mul_nonneg (by positivity) hintK0, ?_⟩
  intro t ht g A hg0 hgval hgd x
  have hMΦt : ∀ z : Phase, ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ MΦ :=
    fun z => hMΦ t ht z
  have hC1t : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC1 t ht z
  have hC2t : ∀ z : Phase, ‖iteratedFDeriv ℝ 2 (f t) z‖ ≤ C2 * japaneseBracket z ^ (-(24 : ℝ)) :=
    fun z => hC2 t ht z
  have hA0 : 0 ≤ A := by
    have h := hgval 0
    have := abs_nonneg (g 0)
    linarith
  have hder := bp_Hv_hasFDerivAt hbase hframe ht hg0 hgval hgd x
  rw [hder.fderiv]
  have hqx0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hint : Integrable (fun v : Pos => bp_HvD f Φ t g x v) (volume : Measure Pos) := by
    refine ((hintK.const_mul ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ))).const_mul
      (A * ((MΦ + 1) * C1 + C2))).mono'
      (bp_continuous_HvD_right hbase hframe ht hg0 x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hle := bp_norm_HvD_le_prod hbase hframe ht hMΦt hC1t hC2t hgval hgd x v
    refine hle.trans ?_
    have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
      have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
      nlinarith
    calc (A * (MΦ * C1) + A * C2) *
          ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))
        ≤ (A * ((MΦ + 1) * C1 + C2)) *
            ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef
            (mul_nonneg hqx0 (Real.rpow_nonneg (by positivity) _))
      _ = A * ((MΦ + 1) * C1 + C2) *
            ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := rfl
  calc ‖∫ v : Pos, bp_HvD f Φ t g x v ∂(volume : Measure Pos)‖
      ≤ ∫ v : Pos, ‖bp_HvD f Φ t g x v‖ ∂(volume : Measure Pos) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v : Pos, (A * ((MΦ + 1) * C1 + C2)) *
          ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))
          ∂(volume : Measure Pos) := by
        refine integral_mono hint.norm
          (((hintK.const_mul ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ))).const_mul
            (A * ((MΦ + 1) * C1 + C2)))) ?_
        intro v
        have hle := bp_norm_HvD_le_prod hbase hframe ht hMΦt hC1t hC2t hgval hgd x v
        refine hle.trans ?_
        have hcoef : A * (MΦ * C1) + A * C2 ≤ A * ((MΦ + 1) * C1 + C2) := by
          have : (0 : ℝ) ≤ A * C1 := mul_nonneg hA0 hC10
          nlinarith
        calc (A * (MΦ * C1) + A * C2) *
              ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))
            ≤ (A * ((MΦ + 1) * C1 + C2)) *
                ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef
                (mul_nonneg hqx0 (Real.rpow_nonneg (by positivity) _))
          _ = A * ((MΦ + 1) * C1 + C2) *
                ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ)) := rfl
    _ = ((MΦ + 1) * C1 + C2) *
          (∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) ∂(volume : Measure Pos)) *
          A * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ) := by
        rw [show (fun v : Pos => A * ((MΦ + 1) * C1 + C2) *
              ((1 + ‖x‖ ^ 2) ^ (-6 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-6 : ℝ))) =
            fun v : Pos => (A * ((MΦ + 1) * C1 + C2) * (1 + ‖x‖ ^ 2) ^ (-6 : ℝ)) *
              (1 + ‖v‖ ^ 2) ^ (-6 : ℝ) from by
          funext v; ring]
        rw [integral_const_mul]
        ring

end

end RieszChaos.ProofsB
