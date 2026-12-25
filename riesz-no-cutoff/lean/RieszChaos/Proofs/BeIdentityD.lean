module

public import RieszChaos.Proofs.BeIdentityB
public import RieszChaos.Proofs.BeIdentityC

/-!
# Step D (part 1): the pointwise pair decomposition

For a pair of phase points, the initial-time derivative term of `bi_pair_sum_deriv`, transported to
the physical frame, splits into the pair kernel `-b_s^R`, the quadratic kernel of `backwardError`,
the linearised compositions `∫ L P` and `∫ P L`, and the velocity-gradient terms.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.Proofs

open RieszChaos

section Pair

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}

/-- Integrability of the regularised kernel times the physical kernel, in the first slot. -/
theorem bi_RP_integrable (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (c c' : Phase) :
    Integrable (fun u : Phase => regularisedLinearisedKernel α χ R f s u c *
      backwardPhysicalKernel D s t u c') (vlasovMeasure f s) := by
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hbase) hs
  obtain ⟨C, hC0, hC⟩ := D.bounded
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  have hmB : Measurable (D.base.Φ 0 s) := (D.base.frame.pushes_measure_backward s hs).measurable
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hPu : Measurable (fun u : Phase => backwardPhysicalKernel D s t u c') := by
    have hm : Measurable (fun u : Phase => (D.base.Φ 0 s u, D.base.Φ 0 s c')) :=
      hmB.prodMk measurable_const
    exact Measurable.comp (g := fun p : Phase × Phase => D.Pkernel s t p.1 p.2)
      (f := fun u : Phase => (D.base.Φ 0 s u, D.base.Φ 0 s c')) hPm hm
  have hRu : Measurable (fun u : Phase => regularisedLinearisedKernel α χ R f s u c) :=
    bp_regLin_slice_measurable hbase hχ hR hs c
  have hbd : ∀ u : Phase, ‖regularisedLinearisedKernel α χ R f s u c *
      backwardPhysicalKernel D s t u c'‖ ≤ B * (R ^ (-α) + R ^ (-α)) * C := by
    intro u
    rw [norm_mul]
    refine mul_le_mul (pr_reg_linearised_bound hbase hα hχ hR hs hB0 (hB s hs) u c)
      ?_ (norm_nonneg _) (by positivity)
    unfold backwardPhysicalKernel
    rw [Real.norm_eq_abs]
    exact hC s hs t ht _ _
  exact (integrable_const (B * (R ^ (-α) + R ^ (-α)) * C)).mono'
    (hRu.mul hPu).aestronglyMeasurable (Filter.Eventually.of_forall hbd)

/-- The initial-frame kernel `Φ_{0,s}` is `C¹` in the phase variable. -/
theorem bi_Phi_contDiff (hbase : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun y : Phase => D.base.Φ 0 s y) := by
  have hcd : ContDiffOn ℝ 1 (fun y : Phase => D.base.Φ 0 s y) Set.univ := by
    have h := D.base.frame.characteristics.contDiffOn_backward
    have hm : MapsTo (fun y : Phase => ((s, y) : ℝ × Phase)) Set.univ
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      fun y _ => ⟨hs, Set.mem_univ y⟩
    exact h.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  exact contDiffOn_univ.mp hcd

/-- The physical kernel is `C¹` on phase pairs and symmetric. -/
theorem bi_P_contDiff (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hΦc : ContDiff ℝ 1 (fun y : Phase => D.base.Φ 0 s y)) :
    ContDiff ℝ 1 (fun p : Phase × Phase => backwardPhysicalKernel D s t p.1 p.2) := by
  have hf : ContDiff ℝ 1 (fun p : Phase × Phase => (D.base.Φ 0 s p.1, D.base.Φ 0 s p.2)) :=
    (hΦc.comp contDiff_fst).prodMk (hΦc.comp contDiff_snd)
  exact (D.phase_contDiff s hs t ht).comp hf

/-- The two integrability pieces of the quadratic kernel. -/
theorem bi_quad_parts (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (z z' : Phase) :
    Integrable (fun w : Phase => backwardPhysicalKernel D s t z w *
        (regularisedLinearisedKernel α χ R f s w z' - linearisedKernel α f s w z'))
      (vlasovMeasure f s) ∧
    Integrable (fun w : Phase => (regularisedLinearisedKernel α χ R f s w z -
        linearisedKernel α f s w z) * backwardPhysicalKernel D s t w z')
      (vlasovMeasure f s) := by
  have h := bp_quad hα hbase hχ hR D hs ht
  unfold BackwardQuadraticIntegrable at h
  exact ⟨h.1 z z', h.2 z z'⟩

/-- Integrability of the linearised kernel times the physical kernel. -/
theorem bi_LP_integrable (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (c c' : Phase) :
    Integrable (fun u : Phase => linearisedKernel α f s u c * backwardPhysicalKernel D s t u c')
      (vlasovMeasure f s) := by
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hbase) hs
  have h := (bi_RP_integrable hbase hα hχ hR D hs ht c c').sub
    (bi_quad_parts hα hbase hχ hR D hs ht c c').2
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Integrability of the physical kernel times the linearised kernel. -/
theorem bi_PL_integrable (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (c c' : Phase) :
    Integrable (fun u : Phase => backwardPhysicalKernel D s t c u * linearisedKernel α f s u c')
      (vlasovMeasure f s) := by
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hbase) hs
  -- `P(c,u) R(u,c') = P(u,c) R(u,c')` by symmetry of the physical kernel, integrable as `RP(c', c)`
  have hR' := bi_RP_integrable hbase hα hχ hR D hs ht c' c
  have hsym : ∀ u : Phase, backwardPhysicalKernel D s t c u = backwardPhysicalKernel D s t u c :=
    fun u => D.symmetric s hs t ht _ _
  have hPR : Integrable (fun u : Phase => backwardPhysicalKernel D s t c u *
      regularisedLinearisedKernel α χ R f s u c') (vlasovMeasure f s) :=
    hR'.congr (Filter.Eventually.of_forall fun u => by
      dsimp only
      rw [hsym u]; ring)
  have h := hPR.sub (bi_quad_parts hα hbase hχ hR D hs ht c c').1
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Splitting of an integral of a pointwise sum. -/
theorem bi_integral_split {μ : Measure Phase} {F G H : Phase → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) (h : ∀ u, H u = F u + G u) :
    ∫ u, H u ∂μ = ∫ u, F u ∂μ + ∫ u, G u ∂μ := by
  calc ∫ u, H u ∂μ = ∫ u, (F u + G u) ∂μ := integral_congr_ae (Filter.Eventually.of_forall h)
    _ = ∫ u, F u ∂μ + ∫ u, G u ∂μ := integral_add hF hG

/-- **Pointwise pair decomposition (step B/D).** The transported initial-time term of a pair
equals the static pair kernel, the quadratic kernel, the two linearised compositions and the
velocity-gradient terms. -/
theorem bi_pair_term (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (z z' : Phase)
    (a b : Pos) :
    bi_G D s t (D.base.Φ 0 s z) (D.base.Φ 0 s z') +
      fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) (D.base.Φ 0 s z, D.base.Φ 0 s z')
        (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z (0, a),
          fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z' (0, b))
    = -(regularisedLinearisedKernel α χ R f s z z' + regularisedLinearisedKernel α χ R f s z' z)
      + backwardQuadraticKernel D s t z z'
      + ((∫ u, linearisedKernel α f s u z * backwardPhysicalKernel D s t u z' ∂(vlasovMeasure f s))
        + ∫ u, backwardPhysicalKernel D s t z u * linearisedKernel α f s u z' ∂(vlasovMeasure f s))
      + (inner ℝ (beG (backwardPhysicalKernel D s t) z z') a +
          inner ℝ (beG (backwardPhysicalKernel D s t) z' z) b) := by
  have hΦc := bi_Phi_contDiff hbase D hs
  have hQ := bi_P_contDiff D hs ht hΦc
  have hsym : ∀ x y : Phase, backwardPhysicalKernel D s t x y = backwardPhysicalKernel D s t y x :=
    fun x y => D.symmetric s hs t ht _ _
  rw [bi_G_phys hbase hχ hR D hs ht z z', ← bi_fderiv_phys hbase D hs ht z z' (0, a) (0, b),
    bi_grad_phys hQ hsym z z' a b]
  have hs1 : ∫ u, regularisedLinearisedKernel α χ R f s u z * backwardPhysicalKernel D s t u z'
      ∂(vlasovMeasure f s) =
      ∫ u, (regularisedLinearisedKernel α χ R f s u z - linearisedKernel α f s u z) *
          backwardPhysicalKernel D s t u z' ∂(vlasovMeasure f s) +
      ∫ u, linearisedKernel α f s u z * backwardPhysicalKernel D s t u z' ∂(vlasovMeasure f s) :=
    bi_integral_split (bi_quad_parts hα hbase hχ hR D hs ht z z').2
      (bi_LP_integrable hα hbase hχ hR D hs ht z z') (fun u => by ring)
  have hs2 : ∫ u, backwardPhysicalKernel D s t z u * regularisedLinearisedKernel α χ R f s u z'
      ∂(vlasovMeasure f s) =
      ∫ u, backwardPhysicalKernel D s t z u *
          (regularisedLinearisedKernel α χ R f s u z' - linearisedKernel α f s u z')
          ∂(vlasovMeasure f s) +
      ∫ u, backwardPhysicalKernel D s t z u * linearisedKernel α f s u z' ∂(vlasovMeasure f s) :=
    bi_integral_split (bi_quad_parts hα hbase hχ hR D hs ht z z').1
      (bi_PL_integrable hα hbase hχ hR D hs ht z z') (fun u => by ring)
  rw [hs1, hs2]
  simp only [backwardQuadraticKernel, kernelComposition, transposedKernel]
  ring

end Pair

end RieszChaos.Proofs
