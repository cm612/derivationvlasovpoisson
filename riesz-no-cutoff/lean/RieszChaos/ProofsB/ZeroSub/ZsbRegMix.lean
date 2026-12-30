module

public import RieszChaos.ProofsB.ZeroSub.ZsbCentre
public import RieszChaos.ProofsB.ZeroSub.ZsbTransport

/-! # Fixed-radius force defect uniformly over the reference frame -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

variable {α T R t : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}

theorem zsb_reg_linear (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hR : 0 < R)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g) (N : ℕ)
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    regularisedRieszField α χ R (zsbF hα hf g N) t x =
      (1 - zovEta N) • regularisedRieszField α χ R f t x +
      zovEta N • regularisedRieszField α χ R (zlgG hα hf g) t x := by
  have H := zsb_family hα hf hg
  have pf : ZerProbDens (f t) :=
    ⟨hf.nonnegative t ht, hf.classical.integrable t ht, zsb_f_mass hα hf ht⟩
  have pg : ZerProbDens (zlgG hα hf g t) :=
    ⟨fun z => (zlgG_pos hα hf hg t z).le, zlgG_integral hα hf hg ht⟩
  have mf := (hf.schwartz.contDiff t ht).continuous.measurable
  have mg := (zlgG_contDiff hα hf hg ht).continuous.measurable
  have hi := zsb_reg_integrable hα hχ hR pf mf x
  have hj := zsb_reg_integrable hα hχ hR pg mg x
  unfold zsbF
  rw [zsb_reg_integral hα hχ hR (H.prob N t ht) (H.meas N t ht),
    zsb_reg_integral hα hχ hR pf mf, zsb_reg_integral hα hχ hR pg mg]
  erw [← integral_smul, ← integral_smul,
    ← integral_add (hi.smul (1-zovEta N)) (hj.smul (zovEta N))]
  congr 1
  funext z
  unfold zlgF
  rw [add_smul, mul_smul, mul_smul]
  rfl

theorem zsb_reg_force_diff (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hR : 0 < R)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g) (N : ℕ)
    (ht : t ∈ profileTimeInterval T) (z w : Phase) :
    ‖regularisedForceKernel α χ R (zsbF hα hf g N) t z w -
      regularisedForceKernel α χ R f t z w‖ ≤ zovEta N * (2 * R^(-α)) := by
  have pf : ZerProbDens (f t) :=
    ⟨hf.nonnegative t ht, hf.classical.integrable t ht, zsb_f_mass hα hf ht⟩
  have pg : ZerProbDens (zlgG hα hf g t) :=
    ⟨fun z => (zlgG_pos hα hf hg t z).le, zlgG_integral hα hf hg ht⟩
  have mf := (hf.schwartz.contDiff t ht).continuous.measurable
  have mg := (zlgG_contDiff hα hf hg ht).continuous.measurable
  unfold regularisedForceKernel
  rw [sub_sub_sub_cancel_left, zsb_reg_linear hα hχ hR hf hg N ht,
    sub_smul, one_smul, ← sub_sub, sub_sub_cancel, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (zovEta_nonneg N), two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (zsb_reg_bound hα hχ hR pf mf _) (zsb_reg_bound hα hχ hR pg mg _))) (zovEta_nonneg N)

#print axioms zsb_reg_linear
#print axioms zsb_reg_force_diff

end RieszChaos.ProofsB
