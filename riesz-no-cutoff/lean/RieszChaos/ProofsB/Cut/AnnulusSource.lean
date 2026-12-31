module

public import RieszChaos.ProofsB.Cut.AnnulusJets
public import RieszChaos.ProofsB.Cut.OuterStep

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

noncomputable def cut_annulus_field (α : ℝ) (χ : ℝ → ℝ) (a b : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) :=
  ∫ y : Pos, spatialDensity f s y • cut_annulus α χ a b (x-y)

noncomputable def cut_annulus_pair (α : ℝ) (χ : ℝ → ℝ) (a b : ℝ)
    (f : ℝ → Phase → ℝ) (s : ℝ) (z w : Phase) :=
  ⟪velocityScore f s z, cut_annulus α χ a b (position z-position w) -
    cut_annulus_field α χ a b f s (position z)⟫_ℝ

/-- The endpoint subtraction is valid for any sampling density with an
integrable spatial marginal. No characteristic assumption enters the identity. -/
theorem cut_annulus_field_eq {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : IsRieszExponent α)
    {f : ℝ → Phase → ℝ} {s : ℝ} (hi : Integrable (spatialDensity f s)) (x : Pos) :
    cut_annulus_field α χ a b f s x =
      regularisedRieszField α χ a f s x - regularisedRieszField α χ b f s x := by
  have hI (r : ℝ) (hr : 0 < r) :
      Integrable (fun y : Pos => spatialDensity f s y • regularisedKernel α χ r (x-y)) := by
    have hm := (cut_annulus_regular_smooth (α := α) hχ hr).continuous.comp
      (show Continuous (fun y : Pos => x-y) by fun_prop)
    refine (hi.norm.mul_const (r^(-α))).mono'
      (hi.aestronglyMeasurable.smul hm.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (pr_regKernel_bound hα hχ hr _) (norm_nonneg _)
  unfold cut_annulus_field regularisedRieszField
  rw [← integral_sub (hI a ha) (hI b (ha.trans_le hab))]
  simp only [cut_annulus,Pi.sub_apply,smul_sub]

theorem cut_annulus_source (D : CutTrial) (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℝ} (hi : Integrable (spatialDensity (D.F N) s)) :
    bKernel (cut_annulus_pair D.α D.χ a b (D.F N)) s = cut_outer_kernel D N a b s := by
  funext z w
  unfold cut_outer_kernel cut_sub_regular_kernel bKernel symmetrisedKernel transposedKernel
    cut_annulus_pair regularisedLinearisedKernel regularisedForceKernel
  simp only [cut_annulus_field_eq D.hχ ha hab D.hα hi,cut_annulus,Pi.sub_apply,inner_sub_right]
  ring

end RieszChaos.ProofsB
