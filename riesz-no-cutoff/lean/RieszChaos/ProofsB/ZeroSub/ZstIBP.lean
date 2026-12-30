module

public import RieszChaos.ProofsB.ZeroSub.ZstConvDensity
public import RieszChaos.ProofsB.FlatGenAct

@[expose] public section

open Filter MeasureTheory RieszChaos.Proofs RieszChaos.I1 RieszChaos.FlatM4
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- Velocity integration by parts uses the density derivative directly and
therefore applies where the density vanishes. -/
theorem zst_flat_ibp {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {q : Phase → ℝ} (hq : ContDiff ℝ 1 q)
    {a : Pos → Pos}
    (h₁ : Integrable (fun w : Phase => f s w * fderiv ℝ q w (0, a w.1)))
    (h₂ : Integrable (fun w : Phase => q w * fderiv ℝ (f s) w (0, a w.1)))
    (h₃ : Integrable (fun w : Phase => f s w * q w)) :
    ∫ w, fderiv ℝ q w (0, a w.1) ∂vlasovMeasure f s =
      -(∫ w, q w * ⟪velocityScore f s w, a w.1⟫_ℝ ∂vlasovMeasure f s) := by
  rw [flat_vlasov_integral hf hs, flat_vlasov_integral hf hs]
  simp only [smul_eq_mul]
  have hψ (w : Phase) :
      f s w * (q w * ⟪velocityScore f s w, a w.1⟫_ℝ) =
        q w * fderiv ℝ (f s) w (0, a w.1) := by
    rw [← flat_score_inner hf hs]
    ring
  simp_rw [hψ]
  rw [Measure.volume_eq_prod] at h₁ h₂ h₃ ⊢
  rw [integral_prod _ h₁, integral_prod _ h₂, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae, h₃.prod_right_ae] with x h₁x h₂x h₃x
  have hf' := (hf.schwartz.contDiff s hs).differentiable (by simp)
  have hq' := hq.differentiable (by simp)
  have hfd (v : Pos) : DifferentiableAt ℝ (fun u : Pos => f s (x, u)) v :=
    (hf' (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)
  have hqd (v : Pos) : DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
    (hq' (x, v)).comp v ((differentiableAt_const x).prodMk differentiableAt_id)
  have hF (v : Pos) := be_fderiv_slice hf' x v (a x)
  have hQ (v : Pos) := be_fderiv_slice hq' x v (a x)
  simp_rw [← hF] at h₂x ⊢
  simp_rw [← hQ] at h₁x ⊢
  simpa only [mul_comm] using be_slice_ibp (a x) hfd hqd
    (h₂x.congr (ae_of_all _ fun _ => mul_comm _ _)) h₁x h₃x

#print axioms zst_flat_ibp

end RieszChaos.ProofsB
