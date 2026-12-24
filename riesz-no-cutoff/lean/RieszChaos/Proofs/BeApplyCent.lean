module

public import RieszChaos.Proofs.BeApplyIBP
public import RieszChaos.Proofs.BeApplyKer

/-!
# Centring and pairing identities for the static error (static error, steps C2–C4)

For a `C¹` symmetric centred `Q` on phase space, with `∇_vQ(z,z') = beG Q z z'` the velocity
gradient in the first point, this file records: continuity of `beG`; the centring
`∫ ∇_vQ(z,z') dμ(z') = 0` (differentiation under the integral); and the pairing identity
`∫ ⟪∇_vQ(w,c), K(x_w - x_d) - E(x_w)⟫ dμ(w) = -∫ Q(w,c) T(w,d) dμ(w)` obtained from `be_ibp`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace RieszChaos.Proofs

/-- The velocity gradient of `Q` in its first point: `∇_vQ(z,z') = ∇_v[Q(·,z')](z)`. -/
noncomputable def beG (Q : Phase → Phase → ℝ) (z z' : Phase) : Pos :=
  gradient (fun v : Pos => Q (z.1, v) z') z.2

/-- Derivative of the velocity slice `v ↦ P((x, v), y)` of a differentiable `P` on phase pairs. -/
theorem be_fderiv_slice2 {P : Phase × Phase → ℝ} (hP : Differentiable ℝ P) (x v : Pos)
    (y : Phase) :
    fderiv ℝ (fun u : Pos => P ((x, u), y)) v
      = (fderiv ℝ P ((x, v), y)).comp ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
  have h1 : HasFDerivAt (fun u : Pos => ((x, u), y))
      ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) v :=
    (hasFDerivAt_prodMk_right x v).prodMk (hasFDerivAt_const y v)
  exact ((hP ((x, v), y)).hasFDerivAt.comp v h1).fderiv

/-- The gradient kernel `(z, z') ↦ ∇_vQ(z,z')` is continuous when `Q` is `C¹`. -/
theorem be_beG_continuous {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Continuous (fun p : Phase × Phase => beG Q p.1 p.2) := by
  have hPd : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable (by simp)
  have hc : Continuous (fun p : Phase × Phase => fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQ.continuous_fderiv (by simp)
  have h2 : Continuous (fun p : Phase × Phase =>
      (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p).comp
        ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0)) :=
    hc.clm_comp continuous_const
  have e : (fun p : Phase × Phase => beG Q p.1 p.2) = fun p : Phase × Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0)) := by
    funext p
    unfold beG gradient
    rw [← be_fderiv_slice2 (P := fun q : Phase × Phase => Q q.1 q.2) hPd p.1.1 p.1.2 p.2]
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp h2

/-- The gradient kernel is measurable on `Phase × Phase`. -/
theorem be_beG_measurable {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) :
    Measurable (fun p : Phase × Phase => beG Q p.1 p.2) :=
  (be_beG_continuous hQ).measurable

/-- **C3, centring of the velocity gradient.** If `∫ Q(z,z') dμ(z') = 0` for every `z`, then
`∫ ∇_vQ(x,y) dμ(y) = 0` for every `x`. -/
theorem be_beG_cent {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C)
    (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0) (x : Phase) :
    ∫ y, beG Q x y ∂(vlasovMeasure f s) = 0 := by
  haveI := be_prob_vlasov h hs
  have hPd : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable (by simp)
  have hPc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hdc : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) := hQ.continuous_fderiv (by simp)
  -- the velocity-derivative kernel of the slice `v ↦ Q((x.1, v), y)`
  set F' : Pos → Phase → (Pos →L[ℝ] ℝ) := fun v y => fderiv ℝ (fun u : Pos => Q (x.1, u) y) v
    with hF'
  have hFb : ∀ v : Pos, ∀ y : Phase, ‖F' v y‖ ≤ C := by
    intro v y
    have hn : ‖fderiv ℝ (fun u : Pos => Q (x.1, u) y) v‖
        = ‖gradient (fun u : Pos => Q (x.1, u) y) v‖ := by
      unfold gradient
      exact ((InnerProductSpace.toDual ℝ Pos).symm.norm_map _).symm
    have := hQg (x.1, v) y
    simp only [beG] at this
    exact hn.trans_le this
  have hFc : ∀ v : Pos, Continuous (fun y : Phase => F' v y) := by
    intro v
    have e : (fun y : Phase => F' v y) = fun y : Phase =>
        (fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) ((x.1, v), y)).comp
          ((ContinuousLinearMap.inr ℝ Pos Pos).prod 0) := by
      funext y
      exact be_fderiv_slice2 hPd x.1 v y
    rw [e]
    exact (hdc.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hFm : AEStronglyMeasurable (F' x.2) (vlasovMeasure f s) :=
    (hFc x.2).aestronglyMeasurable
  have hFi : Integrable (F' x.2) (vlasovMeasure f s) :=
    Integrable.mono' (integrable_const C) hFm (Filter.Eventually.of_forall fun y => hFb x.2 y)
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := vlasovMeasure f s)
    (F := fun v y => Q (x.1, v) y) (F' := F') (x₀ := x.2) (s := Set.univ) (bound := fun _ => C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by
      refine Integrable.mono' (integrable_const C)
        (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      exact hQb _ _)
    hFm
    (Filter.Eventually.of_forall fun y v _ => hFb v y)
    (integrable_const C)
    (Filter.Eventually.of_forall fun y v _ => by
      have h1 : DifferentiableAt ℝ (fun u : Pos => ((x.1, u), y)) v :=
        ((differentiableAt_const x.1).prodMk differentiableAt_id).prodMk (differentiableAt_const y)
      have h2 : DifferentiableAt ℝ (fun u : Pos => Q (x.1, u) y) v :=
        DifferentiableAt.comp (g := fun p : Phase × Phase => Q p.1 p.2) v
          (hPd ((x.1, v), y)) h1
      exact h2.hasFDerivAt)
  have hfun : (fun v : Pos => ∫ y, Q (x.1, v) y ∂(vlasovMeasure f s)) = fun _ => (0 : ℝ) :=
    funext fun v => hcent (x.1, v)
  rw [hfun] at hder
  have hI0 : ∫ y, F' x.2 y ∂(vlasovMeasure f s) = 0 :=
    ((hasFDerivAt_const (0 : ℝ) x.2).unique hder).symm
  have hcomp := LinearIsometry.integral_comp_comm (InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry
    (fun y => F' x.2 y) (μ := vlasovMeasure f s)
  have hg : (fun y : Phase => beG Q x y) = fun y : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm (F' x.2 y) := rfl
  rw [hg]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hcomp
  rw [hcomp, hI0, map_zero]

/-- Symmetry of the norm of the Riesz kernel. -/
theorem be_K_norm_comm (α : ℝ) (x y : Pos) :
    ‖rieszKernel α (x - y)‖ = ‖rieszKernel α (y - x)‖ := by
  rw [← pr_norm_riesz_neg α (x - y), neg_sub]

section Pairs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform bound of the `L¹` norm of the Riesz kernel against `f_s dz`. -/
theorem be_K_norm_bound (h : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ Kr := by
  obtain ⟨CK, hCK, hrow⟩ := be_full_row h hα
  refine ⟨CK.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs x
  have hm : AEStronglyMeasurable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖)
      (vlasovMeasure f s) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm.aestronglyMeasurable
  have hw := hrow s hs x
  have e : ∀ w : Phase, ‖rieszKernel α (w.1 - x)‖ = ‖rieszKernel α (x - w.1)‖ :=
    fun w => be_K_norm_comm α w.1 x
  have hw' : ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ CK := by
    simpa only [e] using hw
  exact be_integral_le_of_lintegral (fun w => norm_nonneg _) hm hCK hw'

/-- The Riesz kernel is integrable in the second variable against `f_s dz`. -/
theorem be_K_row_int (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Phase => rieszKernel α (x - y.1)) (vlasovMeasure f s) := by
  obtain ⟨CK, hCK, hrow⟩ := be_full_row h hα
  have hm : Measurable (fun y : Phase => rieszKernel α (x - y.1)) :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  exact be_integrable_of_norm hm.aestronglyMeasurable
    (be_integral_le_of_lintegral (fun y => norm_nonneg _) hm.norm.aestronglyMeasurable hCK
      (hrow s hs x)).1

/-- The mean of the Riesz kernel against `f_s dz` is the Riesz field. -/
theorem be_E_eq (h : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    ∫ y : Phase, rieszKernel α (x - y.1) ∂(vlasovMeasure f s) = rieszField α f s x :=
  (pr_vlasov_integral h.toC2 hs (fun y : Phase => rieszKernel α (x - y.1))).trans
    (pr_riesz_fubini h hs x)

/-- Pointwise bound of the linearised kernel by the Riesz kernel and the field. -/
theorem be_T_bound (h : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {B Ce : ℝ} (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B) (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce)
    (w d : Phase) :
    ‖linearisedKernel α f s w d‖ ≤ B * (‖rieszKernel α (w.1 - d.1)‖ + Ce) :=
  pr_linK_norm_le hB hCe w d

/-- Pairing identity: `∫ ⟪∇_vQ(w,c), K(w - d) - E(w)⟫ dμ(w) = -∫ Q(w,c) T(w,d) dμ(w)`. -/
theorem be_pair_ibp (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (c d : Phase) :
    ∫ w, inner ℝ (beG Q w c) (rieszKernel α (w.1 - d.1) - rieszField α f s w.1)
        ∂(vlasovMeasure f s)
      = -∫ w, Q w c * linearisedKernel α f s w d ∂(vlasovMeasure f s) := by
  haveI := be_prob_vlasov h hs
  obtain ⟨Ce, hCe0, hCe⟩ := pr_field_bounded h.toC2
  obtain ⟨B, hB0, hB⟩ := pr_score_bound h.toC2
  have hq : ContDiff ℝ 1 (fun w : Phase => Q w c) :=
    hQ.comp (contDiff_id.prodMk contDiff_const)
  have ha : Measurable (fun x : Pos => rieszKernel α (x - d.1) - rieszField α f s x) :=
    ((pr_rieszKernel_measurable α).comp (measurable_id.sub measurable_const)).sub
      (pr_field_measurable h hs)
  obtain ⟨Kr, -, hKr⟩ := be_K_norm_bound h hα
  have hKi : Integrable (fun w : Phase => ‖rieszKernel α (w.1 - d.1)‖) (vlasovMeasure f s) :=
    (hKr s hs d.1).1
  have haI : Integrable (fun w : Phase => ‖rieszKernel α (w.1 - d.1) - rieszField α f s w.1‖)
      (vlasovMeasure f s) := by
    refine (hKi.add (integrable_const Ce)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).sub
        ((pr_field_measurable h hs).comp measurable_fst)).norm).aestronglyMeasurable
    · rw [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hCe s hs w.1))
  have key := be_ibp h hs hq (C := C) (fun z => hQb z c) (fun z => hQg z c) ha haI
  exact key

end Pairs

end RieszChaos.Proofs
