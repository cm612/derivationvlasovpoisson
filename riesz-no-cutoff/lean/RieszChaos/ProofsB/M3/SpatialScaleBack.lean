module

public import RieszChaos.ProofsB.M3.MarkVelocity
public import RieszChaos.ProofsB.M3.SpatialScaleMap
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

namespace RieszChaos.ProofsB

private theorem mthree_spatial_partial_jets {q : Phase → ℝ} (hq : ContDiff ℝ 3 q) (x v : Pos) :
    let p w := fderiv ℝ (fun a : Pos => q (a, w)) x
    ‖p v‖ ≤ ‖iteratedFDeriv ℝ 1 q (x, v)‖ ∧
    ‖fderiv ℝ p v‖ ≤ ‖iteratedFDeriv ℝ 2 q (x, v)‖ := by
  let S := LinearIsometryEquiv.prodComm ℝ Pos Pos
  let Q := q ∘ S
  let p w := fderiv ℝ (fun a : Pos => q (a,w)) x
  have hQ : ContDiff ℝ 3 Q := hq.comp S.toContinuousLinearEquiv.contDiff
  obtain ⟨_, hbound⟩ := mthree_marked_velocity_jets hQ true x
  have h₀ := hbound 0 (by decide) v
  have h₁ := hbound 1 (by decide) v
  change ‖iteratedFDeriv ℝ 0 p v‖ ≤ ‖iteratedFDeriv ℝ 1 (q ∘ S) (v,x)‖ at h₀
  change ‖iteratedFDeriv ℝ 1 p v‖ ≤ ‖iteratedFDeriv ℝ 2 (q ∘ S) (v,x)‖ at h₁
  rw [norm_iteratedFDeriv_zero, S.norm_iteratedFDeriv_comp_right] at h₀
  rw [norm_iteratedFDeriv_one, S.norm_iteratedFDeriv_comp_right] at h₁
  exact ⟨h₀, h₁⟩

/-- Recover one physical position derivative from the spatially scaled jets. -/
theorem mthree_spatial_scale_back {F : Phase → ℝ} (hF : ContDiff ℝ 3 F)
    (z : Phase) {l : ℝ} (hl : 0 < l) :
    let G : Phase → ℝ := fun q => F (z + (l • q.1, q.2))
    let g (w : Pos) := fderiv ℝ (fun a : Pos => F (a,w)) z.1
    ‖g z.2‖ ≤ ‖iteratedFDeriv ℝ 1 G 0‖ / l ∧
    ‖fderiv ℝ g z.2‖ ≤ ‖iteratedFDeriv ℝ 2 G 0‖ / l := by
  let G : Phase → ℝ := fun q => F (z + mthree_spatial_scale_map l q)
  let g (w : Pos) := fderiv ℝ (fun a : Pos => F (a,w)) z.1
  let p (w : Pos) := fderiv ℝ (fun a : Pos => G (a,w)) 0
  let S : Pos →L[ℝ] Pos := l • ContinuousLinearMap.id ℝ Pos
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add (mthree_spatial_scale_map l).contDiff)
  have hp : p = fun w => l • g (z.2 + w) := by
    funext w
    have ha : HasFDerivAt (fun a : Pos => z.1 + l • a) S 0 := by
      simpa [S, add_comm] using (S.hasFDerivAt (x := 0)).add_const z.1
    have hd : Differentiable ℝ (fun a : Pos => F (a, z.2 + w)) :=
      (hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
    have hf := ((hd (z.1 + l • (0 : Pos))).hasFDerivAt.comp (0 : Pos) ha).fderiv
    change fderiv ℝ ((fun a : Pos => F (a, z.2 + w)) ∘ (fun a => z.1 + l • a)) 0 = _
    rw [hf]
    simp only [smul_zero, add_zero, S, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, g]
  have hg₀ : p 0 = l • g z.2 := by simp only [hp, add_zero]
  have hg₁ : fderiv ℝ p 0 = l • fderiv ℝ g z.2 := by
    rw [hp, show (fun w : Pos => l • g (z.2 + w)) = l • (fun w : Pos => g (z.2 + w)) from rfl,
      fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_add_left, add_zero]
  obtain ⟨hb₀, hb₁⟩ := mthree_spatial_partial_jets hG 0 0
  change ‖p 0‖ ≤ ‖iteratedFDeriv ℝ 1 G 0‖ at hb₀
  change ‖fderiv ℝ p 0‖ ≤ ‖iteratedFDeriv ℝ 2 G 0‖ at hb₁
  rw [hg₀, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_comm] at hb₀
  change ‖g z.2‖ ≤ ‖iteratedFDeriv ℝ 1 G 0‖ / l ∧
    ‖fderiv ℝ g z.2‖ ≤ ‖iteratedFDeriv ℝ 2 G 0‖ / l
  refine ⟨(le_div_iff₀ hl).2 hb₀, ?_⟩
  have hg₁' : fderiv ℝ g z.2 = l⁻¹ • fderiv ℝ p 0 := by
    rw [hg₁, inv_smul_smul₀ hl.ne']
  calc
    _ = ‖l⁻¹ • fderiv ℝ p 0‖ := by rw [hg₁']
    _ ≤ ‖l⁻¹‖ * ‖fderiv ℝ p 0‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖l⁻¹‖ * ‖iteratedFDeriv ℝ 2 G 0‖ := mul_le_mul_of_nonneg_left hb₁ (norm_nonneg _)
    _ = _ := by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), div_eq_mul_inv, mul_comm]

end RieszChaos.ProofsB
