module

public import RieszChaos.ProofsB.IndFTail2
public import RieszChaos.ProofsB.ShlPointB

@[expose] public section

/-!
# IndF tail, part 3: centring identity and the `μ⊗μ` bound of the tail kernel

With `Ψ_s(x) = ∫ H_R(x - pos z) dμ(z)` (so `E^R = E + Ψ`), the tail kernel
`Q_R = bKernel(linearised) - bKernel(regularised)` satisfies
`|Q_R(z,z')| ≤ 2B (a_R(x-x') + c_R)`, `c_R = (M ∫a_R).toReal`, and
`∫∫ ofReal |Q_R| dμ dμ ≤ 2 ofReal(2B) (M ∫ a_R)`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The centring defect `Ψ_s(x) = ∫ H_R(x - pos z) dμ(z)`. -/
noncomputable def indfPsi (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : Pos :=
  ∫ z : Phase, indfH α χ R (x - position z) ∂(vlasovMeasure f s)

/-- The velocity score is continuous (Lipschitz in the phase distance). -/
theorem indf_score_cont {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : Continuous (velocityScore f s) := by
  obtain ⟨B, _, Ls, hLs0, _, hLs⟩ := shl_score_facts hbase
  have hlip : ∀ z z' : Phase, dist (velocityScore f s z) (velocityScore f s z') ≤
      (2 * Ls) * dist z z' := by
    intro z z'
    rw [dist_eq_norm]
    have h1 := hLs s hs z z'
    have h2 := shl_phaseDist_le z z'
    have h4 : ‖z.1 - z'.1‖ ≤ dist z z' := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have h5 : ‖z.2 - z'.2‖ ≤ dist z z' := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
    have h7 : phaseDist z z' ≤ 2 * dist z z' := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hLs0
    linarith
  exact (LipschitzWith.of_dist_le' hlip).continuous

/-- The centring identity: `E^R(x) = E(x) + Ψ(x)`. -/
theorem indf_centre_eq {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    regularisedRieszField α χ R f s x = rieszField α f s x + indfPsi α χ R f s x := by
  have hK := indd_kernel_integrable hα hbase hframe hs x
  have hKm : Measurable (fun u : Pos => rieszKernel α u) := indd_kernel_meas α
  have hHm : Measurable (indfH α χ R) := (indf_reg_kernel_meas hχ hR).sub hKm
  have hAfin : ∫⁻ u : Pos, indfA α R u ≠ ⊤ := by
    obtain ⟨C, _, hC⟩ := indf_ball_bound (α := α) hα.lt_three
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top) (le_trans (hC R hR) le_rfl)
  obtain ⟨M, hM, hMb⟩ := inddb_spatial_unif hbase
  have hinner := indf_inner_bound hbase hframe hs M hM (hMb s hs) R x
  have hAint : Integrable (fun z : Phase => (indfA α R (x - position z)).toReal)
      (vlasovMeasure f s) := by
    haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
      hbase.isProbabilityMeasure_vlasovMeasure hframe hs
    refine integrable_toReal_of_lintegral_ne_top ?_ ?_
    · exact ((indf_a_measurable α R).comp (measurable_const.sub measurable_fst)).aemeasurable
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hM hAfin) (le_trans hinner le_rfl)
  have hHint : Integrable (fun z : Phase => indfH α χ R (x - position z)) (vlasovMeasure f s) := by
    refine Integrable.mono' hAint ?_ (Eventually.of_forall fun z => indf_H_bound (by linarith [hα.one_lt]) hχ hR _)
    exact (hHm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  have hdens := (indf_marg hbase hs x (indfH α χ R) hHm hHint)
  have hdens' := (indf_marg hbase hs x (rieszKernel α) hKm hK)
  have hsplit : (fun y : Pos => spatialDensity f s y • regularisedKernel α χ R (x - y)) =
      fun y : Pos => spatialDensity f s y • rieszKernel α (x - y) +
        spatialDensity f s y • indfH α χ R (x - y) := by
    funext y
    rw [← smul_add]
    congr 1
    unfold indfH
    abel
  unfold regularisedRieszField
  rw [hsplit, integral_add hdens'.1 hdens.1, hdens.2]
  unfold rieszField indfPsi
  rfl

/-- The centring defect is bounded by `c_R = (M ∫a_R).toReal`. -/
theorem indf_psi_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (M : ENNReal) (hM : M ≠ ⊤) (hMb : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M)
    (hAfin : ∫⁻ u : Pos, indfA α R u ≠ ⊤) (x : Pos) :
    ‖indfPsi α χ R f s x‖ ≤ (M * ∫⁻ u : Pos, indfA α R u).toReal := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hinner := indf_inner_bound hbase hframe hs M hM hMb R x
  have hfin : M * ∫⁻ u : Pos, indfA α R u ≠ ⊤ := ENNReal.mul_ne_top hM hAfin
  have hAint : Integrable (fun z : Phase => (indfA α R (x - position z)).toReal)
      (vlasovMeasure f s) := by
    refine integrable_toReal_of_lintegral_ne_top ?_ ?_
    · exact ((indf_a_measurable α R).comp (measurable_const.sub measurable_fst)).aemeasurable
    · exact ne_top_of_le_ne_top hfin (le_trans hinner le_rfl)
  have hHm : Measurable (indfH α χ R) := (indf_reg_kernel_meas hχ hR).sub
    (indd_kernel_meas α)
  have hHint : Integrable (fun z : Phase => indfH α χ R (x - position z)) (vlasovMeasure f s) := by
    refine Integrable.mono' hAint ?_ (Eventually.of_forall fun z => indf_H_bound (by linarith [hα.one_lt]) hχ hR _)
    exact (hHm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
  unfold indfPsi
  refine (norm_integral_le_of_norm_le hAint (Eventually.of_forall fun z =>
    indf_H_bound (by linarith [hα.one_lt]) hχ hR _)).trans ?_
  have hmeasF : Measurable (fun z : Phase => indfA α R (x - position z)) :=
    (indf_a_measurable α R).comp (measurable_const.sub measurable_fst)
  have hfinF : ∀ᵐ z ∂(vlasovMeasure f s), indfA α R (x - position z) < ⊤ :=
    Eventually.of_forall fun z => by unfold indfA; exact ENNReal.ofReal_lt_top
  rw [integral_toReal hmeasF.aemeasurable hfinF]
  exact ENNReal.toReal_mono hfin hinner

end RieszChaos.ProofsB
