module

public import RieszChaos.ProofsB.Cut.DiscardSliceCentring

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- At low sampling densities this is the part of the score set aside
before forming the independent-shell primitive. -/
noncomputable def cut_outer_tail_score (c : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :=
  (c/(f t z + c)) • velocityScore f t z

noncomputable def cut_outer_log (c : ℝ) (p : Phase → ℝ) (z : Phase) :=
  c * Real.log (1 + p z / c)

theorem cut_outer_log_size {c : ℝ} (hc : 0 < c) {p : Phase → ℝ}
    {z : Phase} (hp : 0 ≤ p z) : ‖cut_outer_log c p z‖ ≤ ‖p z‖ := by
  have hd := div_nonneg hp hc.le
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + p z / c by positivity)
  unfold cut_outer_log
  rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.log_nonneg (by linarith))),
    Real.norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (show Real.log (1 + p z / c) ≤ p z / c by linarith) hc.le).trans_eq
    (mul_div_cancel₀ (p z) hc.ne')

theorem cut_outer_log_derivative {c : ℝ} (hc : 0 < c) {p : Phase → ℝ}
    {z : Phase} (hp : 0 < p z) (hd : DifferentiableAt ℝ p z) :
    HasFDerivAt (cut_outer_log c p) ((c/(p z+c)) • fderiv ℝ p z) z := by
  have hu : HasFDerivAt (fun w => 1 + p w / c) (c⁻¹ • fderiv ℝ p z) z := by
    rw [show (fun w => 1 + p w / c) = (fun _ => (1:ℝ)) + c⁻¹ • p by
      funext w; simp [div_eq_mul_inv,mul_comm]]
    simpa only [zero_add] using (hasFDerivAt_const (1:ℝ) z).add (hd.hasFDerivAt.const_smul c⁻¹)
  have hl := (hu.log (show (1 + p z / c) ≠ 0 by positivity)).const_smul c
  convert hl using 1
  · rfl
  rw [smul_smul,smul_smul]
  congr 1
  field_simp
  <;> ring
  <;> ring

theorem cut_outer_log_C2 {c : ℝ} (hc : 0 < c) {p : Phase → ℝ}
    (hp : ∀ z, 0 < p z) (hcd : ContDiff ℝ 2 p) : ContDiff ℝ 2 (cut_outer_log c p) := by
  exact contDiff_const.mul ((contDiff_const.add (hcd.div_const c)).log
    (fun z => by have := hp z; change 1 + p z / c ≠ 0; positivity))

theorem cut_outer_log_grad {c : ℝ} (hc : 0 < c) {p : Phase → ℝ}
    {z : Phase} (hp : 0 < p z) (hd : DifferentiableAt ℝ p z) :
    ‖fderiv ℝ (cut_outer_log c p) z‖ ≤ ‖fderiv ℝ p z‖ := by
  rw [(cut_outer_log_derivative hc hp hd).fderiv,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr (by linarith))

theorem cut_outer_tail_score_inner {c : ℝ} (hc : 0 < c)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hp : ∀ z, 0 < f s z) (hcd : ContDiff ℝ 2 (f s))
    (z : Phase) (w : Pos) :
    f s z * ⟪cut_outer_tail_score c f s z,w⟫_ℝ =
      fderiv ℝ (cut_outer_log c (f s)) z (0,w) := by
  rw [cut_outer_tail_score,real_inner_smul_left,
    (cut_outer_log_derivative hc (hp z) (hcd.differentiable (by simp) z)).fderiv]
  change _ = c/(f s z+c) * fderiv ℝ (f s) z (0,w)
  rw [← cut_score_inner_of_slice hcd hp]
  ring

end RieszChaos.ProofsB
