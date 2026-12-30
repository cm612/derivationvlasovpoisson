module

public import RieszChaos.Proofs.TbVel
public import RieszChaos.Setting.ProfileDefs

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- At any time in the profile, there are arbitrarily separated velocities at a common
position with a strictly positive transverse component of the score difference. -/
theorem varSup_loss_velocities {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 T) (M : ℝ) :
    ∃ (x₀ v v' e : Pos) (κ : ℝ), 0 < κ ∧ ‖e‖ = 1 ∧ ⟪e, v - v'⟫_ℝ = 0 ∧
      M < ‖v - v'‖ ∧ κ ≤ ⟪velocityScore f σ (x₀, v) - velocityScore f σ (x₀, v'), e⟫_ℝ := by
  by_contra hcon
  have htime : σ ∈ profileTimeInterval T := ⟨hσ.1, by linarith [hσ.2]⟩
  let P : Pos → Pos := fun v => velocityScore f σ (0, v)
  obtain ⟨C, _, hbound⟩ := h.score_boundedLipschitz.bounded
  have hperp : ∀ v v' e : Pos, M + 1 ≤ ‖v - v'‖ → ‖e‖ = 1 → ⟪v - v', e⟫_ℝ = 0 →
      ⟪P v - P v', e⟫_ℝ = 0 := by
    intro v v' e hM he hor
    have hsep : M < ‖v - v'‖ := (lt_add_of_pos_right M zero_lt_one).trans_le hM
    have hnonpos : ∀ u : Pos, ‖u‖ = 1 → ⟪u, v - v'⟫_ℝ = 0 → ⟪P v - P v', u⟫_ℝ ≤ 0 := by
      intro u hu huperp
      by_contra! hpos
      exact hcon ⟨0, v, v', u, _, hpos, hu, huperp, hsep, le_rfl⟩
    have hor' : ⟪e, v - v'⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hneg := hnonpos (-e) (by simpa) (by simp [hor'])
    rw [inner_neg_right] at hneg
    exact le_antisymm (hnonpos e he hor') (neg_nonpos.mp hneg)
  have hconstant (v : Pos) : P v = P 0 :=
    tb_equal_of_perp (fun w => hbound σ htime (0, w)) hperp v 0
  let g : Pos → ℝ := fun v => Real.log (f σ (0, v))
  let L : Pos →L[ℝ] ℝ := InnerProductSpace.toDual ℝ Pos (P 0)
  have hg (v : Pos) : HasFDerivAt g L v := by
    have hd : DifferentiableAt ℝ g v := h.differentiableAt_log_velocity htime (0, v)
    have hgrad : gradient g v = P 0 := by
      rw [← hconstant v]
      exact (velocityScore_of_pos f σ (0, v) (h.positive σ htime (0, v))).symm
    have hfd : fderiv ℝ g v = L := by
      unfold gradient at hgrad
      change fderiv ℝ g v = InnerProductSpace.toDual ℝ Pos (P 0)
      rw [← hgrad, LinearIsometryEquiv.apply_symm_apply]
    rw [← hfd]
    exact hd.hasFDerivAt
  have hd (v : Pos) : HasFDerivAt (fun u : Pos => g u - L u) (0 : Pos →L[ℝ] ℝ) v := by
    have hsub : HasFDerivAt (fun u : Pos => g u - L u) (L - L) v :=
      (hg v).sub L.hasFDerivAt
    rwa [sub_self] at hsub
  have hlogline (v : Pos) : g v - L v = g 0 := by
    simpa only [map_zero, sub_zero] using
      is_const_of_fderiv_eq_zero (fun u => (hd u).differentiableAt)
        (fun u => (hd u).fderiv) v 0
  obtain ⟨w, hw, horth⟩ := tb_perp_exists (P 0)
  obtain ⟨D, hD, hdecay⟩ := h.schwartz.bound 0 1
  have hpos : 0 < f σ (0, 0) := h.positive σ htime (0, 0)
  let R := D / f σ (0, 0) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (div_nonneg hD hpos.le) zero_lt_one
  let v : Pos := R • w
  have hv : ‖v‖ = R := by
    change ‖R • w‖ = R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hw, mul_one]
  have hLv : L v = 0 := by
    change ⟪P 0, R • w⟫_ℝ = 0
    rw [real_inner_smul_right, real_inner_comm w (P 0), horth, mul_zero]
  have hg' := hlogline v
  rw [hLv, sub_zero] at hg'
  have heq : f σ (0, v) = f σ (0, 0) := by
    have he := congrArg Real.exp hg'
    change Real.exp (Real.log (f σ (0, v))) = Real.exp (Real.log (f σ (0, 0))) at he
    rwa [Real.exp_log (h.positive σ htime (0, v)), Real.exp_log hpos] at he
  have hbracket : R ≤ japaneseBracket (0, v) := by
    calc
      R = Real.sqrt (‖v‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg v), hv]
      _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = japaneseBracket (0, v) := by simp [japaneseBracket, phaseNormSq]
  have hweighted := hdecay σ htime (0, v)
  rw [pow_one, norm_iteratedFDeriv_zero, Real.norm_of_nonneg (h.positive σ htime (0, v)).le,
    heq] at hweighted
  have hRle : R * f σ (0, 0) ≤ D :=
    (mul_le_mul_of_nonneg_right hbracket hpos.le).trans hweighted
  rw [show R * f σ (0, 0) = D + f σ (0, 0) by
    change (D / f σ (0, 0) + 1) * f σ (0, 0) = D + f σ (0, 0)
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]] at hRle
  linarith

end RieszChaos.ProofsB
