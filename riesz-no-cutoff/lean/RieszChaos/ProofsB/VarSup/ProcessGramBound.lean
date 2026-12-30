module

public import RieszChaos.ProofsB.SchattenDuhamel
public import RieszChaos.Estimates.BackwardDefs

/-! # Comparing two terminal times in the backward operator (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProduct

theorem varSup_gram_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U V : E →L[ℝ] E} {M B : ℝ} (hM : 0 ≤ M)
    (hu : ‖U‖ ≤ M) (hv : ‖V‖ ≤ M)
    (hd : ∃ h : IsHilbertSchmidt (V - U), hsNorm _ h ≤ B) :
    ∃ h : IsHilbertSchmidt ((1 - U† ∘L U) - (1 - V† ∘L V)), hsNorm _ h ≤ 2 * M * B := by
  obtain ⟨h,hb⟩ := hd
  have he : (1 - U† ∘L U) - (1 - V† ∘L V) =
      V† ∘L (V-U) + (V-U)† ∘L U := by
    rw [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  rw [he]
  have hx := ps_isHilbertSchmidt_comp_left (V†) _ h
  have ha := ps_isHilbertSchmidt_adjoint _ h
  have hy := ps_isHilbertSchmidt_comp_right _ U ha
  have hxy := ps_isHilbertSchmidt_add _ _ hx hy
  refine ⟨hxy,(sd_hsNorm_add_le hx hy hxy).trans ?_⟩
  have h1 := sd_hsNorm_comp_left_le h hx
  have h2 := sd_hsNorm_comp_right_le ha hy
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  rw [sd_hsNorm_adjoint_eq h] at h2
  have hn := hsNorm_nonneg _ h
  exact (add_le_add (h1.trans (mul_le_mul hv hb hn hM))
    (h2.trans (mul_le_mul hu hb hn hM))).trans_eq (by ring)

end RieszChaos.ProofsB
