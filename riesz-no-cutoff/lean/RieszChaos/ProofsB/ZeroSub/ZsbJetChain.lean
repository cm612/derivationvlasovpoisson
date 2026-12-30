module

public import RieszChaos.Proofs.RegKernelPhys

/-! # Chain rule given the derivative of the regularised field -/
@[expose] public section
open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsb_rk_rkG_hasFDerivAt {α : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (hfield : ∀ x : Pos, HasFDerivAt (fun y : Pos => regularisedRieszField α χ R f t y)
      (rkFieldDeriv α χ R f t x) x) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => rkG α χ R f t q) (rkDG α χ R f t p) p := by
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hKd : HasFDerivAt (regularisedKernel α χ R)
      (fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1)) (p.1.1 - p.2.1) :=
    ((hK.differentiable (by norm_num)) _).hasFDerivAt
  have hsub : HasFDerivAt (fun q : Phase × Phase => q.1.1 - q.2.1) (rkL1 - rkL2) p :=
    (hasFDerivAt_fst.fst).sub (hasFDerivAt_snd.fst)
  have hKc := hKd.comp p hsub
  have hEd : HasFDerivAt (fun y : Pos => regularisedRieszField α χ R f t y)
      (rkFieldDeriv α χ R f t p.1.1) p.1.1 :=
    hfield p.1.1
  have hEc := hEd.comp p (hasFDerivAt_fst.fst)
  exact hKc.sub hEc

theorem zsb_rk_rkPhys_hasFDerivAt {α : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (hfield : ∀ x : Pos, HasFDerivAt (fun y : Pos => regularisedRieszField α χ R f t y)
      (rkFieldDeriv α χ R f t x) x) (hC2 : ContDiff ℝ 2 (f t))
    (hpos : ∀ w, 0 < f t w) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t q) (rkDg α χ R f t p) p := by
  have hψ : HasFDerivAt (fun q : Phase × Phase => velocityScore f t q.1)
      ((rkScoreDeriv f t p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
    (rk_velocityScore_hasFDerivAt hC2 hpos p.1).comp p hasFDerivAt_fst
  have hi := HasFDerivAt.inner ℝ hψ (zsb_rk_rkG_hasFDerivAt hα hχ hR hfield p)
  unfold rkPhys rkDg
  exact hi

#print axioms zsb_rk_rkG_hasFDerivAt
#print axioms zsb_rk_rkPhys_hasFDerivAt

end RieszChaos.ProofsB
