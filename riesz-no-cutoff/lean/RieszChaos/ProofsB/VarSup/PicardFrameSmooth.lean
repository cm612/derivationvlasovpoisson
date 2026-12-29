module

public import RieszChaos.ProofsB.VarSup.PicardFrame
public import RieszChaos.ProofsB.IndependentFlowSupport

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

set_option maxHeartbeats 100000 in
/-- Joint continuity of the field and its spatial derivative supplies the
joint `C¹` flow regularity needed by the Vlasov frame. -/
theorem varSup_picard_frame_smooth {α κ : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {K : NNReal} (hκ : 0 < κ + 1)
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ)
    (hm : ∀ s t, MeasurePreserving (φ s t) volume volume)
    (hc : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2))
    (htr : ∀ t ∈ profileTimeInterval κ, ∀ z, f t z = f 0 (φ 0 t z))
    (hf : ∀ t ∈ profileTimeInterval κ, Measurable (f t))
    (hh : ∀ t, LipschitzWith K (rieszField α f t))
    (he : Continuous (fun p : ℝ × Pos => rieszField α f p.1 p.2))
    (hed : ∀ t, Differentiable ℝ (rieszField α f t))
    (hec : Continuous (fun p : ℝ × Pos => fderiv ℝ (rieszField α f p.1) p.2)) :
    IsVlasovFrame α κ f φ := by
  let F := CoulombCutoff.vlasovField (rieszField α f)
  have hFc : Continuous (Function.uncurry F) := continuous_uncurry_vlasovField he
  have hFd (t : ℝ) : Differentiable ℝ (F t) := fun z =>
    (CoulombCutoff.hasFDerivAt_vlasovField ((hed t) z.1).hasFDerivAt).differentiableAt
  have hDF : Continuous (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) :=
    continuous_fderiv_vlasovField hed hec
  have hKb (t : ℝ) (z : Phase) : ‖fderiv ℝ (F t) z‖ ≤ ((max 1 K : NNReal) : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ (CoulombCutoff.lipschitzWith_vlasovField hh t)
  have hforward := contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0
  have hbackward := (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1
  exact varSup_picard_frame hκ hφ hm hc htr hf hh hforward.contDiffOn hbackward.contDiffOn

end RieszChaos.ProofsB
