module

public import RieszChaos.Proofs.RegKernelVelocity
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Proofs.RegKernel1
public import RieszChaos.Proofs.RegKernel2
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.RegKernelCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The physical regularised kernel and its phase derivative (JOB 3, part 1)

For `t` in the time interval, `a b : Phase`, the physical kernel is
`g_t(a,b) = ⟪ψ_t(a), K^R(a_x - b_x) - E^R_t(a_x)⟫`. Its derivative on `Phase × Phase` is
`rkDg`, given by the product rule `HasFDerivAt.inner`, and it is jointly continuous in
`(t, a, b)` on each evaluation vector.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- The pair term `G^R_t(a,b) = K^R(a_x - b_x) - E^R_t(a_x)` of the regularised force kernel. -/
noncomputable def rkG (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : Pos :=
  regularisedKernel α χ R (p.1.1 - p.2.1) - regularisedRieszField α χ R f t p.1.1

/-- The physical kernel `g_t(a,b) = ⟪ψ_t(a), G^R_t(a,b)⟫`. -/
noncomputable def rkPhys (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : ℝ :=
  ⟪velocityScore f t p.1, rkG α χ R f t p⟫_ℝ

/-- The pulled-back regularised kernel is the physical kernel along the frame. -/
theorem rkPhys_pullback (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) :
    rkPhys α χ R f t (Φ t 0 z, Φ t 0 z') = regularisedPulledBackKernel α χ R f Φ t z z' := rfl

/-- Linear part `(a,b) ↦ a_x` of the first position difference. -/
noncomputable def rkL1 : (Phase × Phase) →L[ℝ] Pos :=
  (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase)

/-- Linear part `(a,b) ↦ b_x` of the second position. -/
noncomputable def rkL2 : (Phase × Phase) →L[ℝ] Pos :=
  (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)

/-- Phase derivative of `G^R_t` at `p`. -/
noncomputable def rkDG (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : (Phase × Phase) →L[ℝ] Pos :=
  (fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1)).comp (rkL1 - rkL2) -
    (rkFieldDeriv α χ R f t p.1.1).comp rkL1

/-- Phase derivative of the physical kernel `g_t` at `p`, by the product rule. -/
noncomputable def rkDg (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p : Phase × Phase) : (Phase × Phase) →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (velocityScore f t p.1, rkG α χ R f t p)).comp
    (((rkScoreDeriv f t p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
      (rkDG α χ R f t p))

theorem rk_rkDG_apply (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p e : Phase × Phase) :
    rkDG α χ R f t p e = fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1) (e.1.1 - e.2.1) -
      rkFieldDeriv α χ R f t p.1.1 e.1.1 := by
  simp [rkDG, rkL1, rkL2]

theorem rk_rkDg_apply (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (p e : Phase × Phase) :
    rkDg α χ R f t p e = ⟪rkScoreDeriv f t p.1 e.1, rkG α χ R f t p⟫_ℝ +
      ⟪velocityScore f t p.1, rkDG α χ R f t p e⟫_ℝ := by
  simp [rkDg, fderivInnerCLM_apply, add_comm]

/-- Differentiability of `G^R_t` with derivative `rkDG`. -/
theorem rk_rkG_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (p : Phase × Phase) :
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
    rk_field_hasFDerivAt hα hbase hχ hR ht p.1.1
  have hEc := hEd.comp p (hasFDerivAt_fst.fst)
  exact hKc.sub hEc

/-- Differentiability of the physical kernel `g_t` with derivative `rkDg`. -/
theorem rk_rkPhys_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hC2 : ContDiff ℝ 2 (f t))
    (hpos : ∀ w, 0 < f t w) (p : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => rkPhys α χ R f t q) (rkDg α χ R f t p) p := by
  have hψ : HasFDerivAt (fun q : Phase × Phase => velocityScore f t q.1)
      ((rkScoreDeriv f t p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
    (rk_velocityScore_hasFDerivAt hC2 hpos p.1).comp p hasFDerivAt_fst
  have hi := HasFDerivAt.inner ℝ hψ (rk_rkG_hasFDerivAt hα hbase hχ hR ht p)
  unfold rkPhys rkDg
  exact hi

/-- Joint continuity, on each evaluation vector, of the phase derivative of the physical kernel. -/
theorem rk_rkDg_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)))
    (v : Phase × Phase) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDg α χ R f P.1 P.2 v)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hpos : ∀ p : ℝ × Phase, p ∈ profileTimeInterval T ×ˢ (univ : Set Phase) → 0 < f p.1 p.2 :=
    fun p hp => hbase.positive p.1 hp.1 p.2
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  -- the map `P ↦ (P.1, P.2.1)` into the time-phase domain
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hbase.classical.contDiffOn.continuousOn
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore f P.1 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (pr_score_continuousOn hbase.toC2).comp hcont1 hmap1
  have hDψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkScoreDeriv f P.1 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h : ContinuousOn (fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      rk_scoreDeriv_continuousOn hpos hfc hD hD2
    have hc := ContinuousOn.comp (g := fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2)
      (f := fun P : ℝ × (Phase × Phase) => (P.1, P.2.1)) h hcont1 hmap1
    exact hc
  have hfd : Continuous (fderiv ℝ (regularisedKernel α χ R)) := hK.continuous_fderiv (by norm_num)
  have hdiff1 : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1 - P.2.2.1) := by fun_prop
  have hdiff1' : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1) := by fun_prop
  have hG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkG α χ R f P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedKernel α χ R
        (P.2.1.1 - P.2.2.1)) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (hK.continuous.comp hdiff1).continuousOn
    have h2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedRieszField α χ R f P.1
        P.2.1.1) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (rb_regField_continuousOn hα hbase hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2
    exact h1.sub h2
  have hDG : ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDG α χ R f P.1 P.2 v)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
    have h3 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        fderiv ℝ (regularisedKernel α χ R) (P.2.1.1 - P.2.2.1) (v.1.1 - v.2.1))
        (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      (hfd.comp hdiff1).continuousOn.clm_apply continuousOn_const
    have h4 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
        rkFieldDeriv α χ R f P.1 P.2.1.1 v.1.1) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
      ((rk_field_fderiv_continuousOn hα hbase hχ hR).comp
        (continuous_fst.prodMk hdiff1').continuousOn hmap2).clm_apply continuousOn_const
    exact (h3.sub h4).congr (fun P _ => rk_rkDG_apply α χ R f P.1 P.2 v)
  have hA : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪rkScoreDeriv f P.1 P.2.1 v.1, rkG α χ R f P.1 P.2⟫_ℝ)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (hDψ.clm_apply continuousOn_const).inner hG
  have hB : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      ⟪velocityScore f P.1 P.2.1, rkDG α χ R f P.1 P.2 v⟫_ℝ)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    hψ.inner hDG
  exact (hA.add hB).congr (fun P _ => rk_rkDg_apply α χ R f P.1 P.2 v)

end RieszChaos.Proofs

end
