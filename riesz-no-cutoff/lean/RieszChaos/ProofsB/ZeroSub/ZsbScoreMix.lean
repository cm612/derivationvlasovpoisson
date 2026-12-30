module

public import RieszChaos.ProofsB.ZeroSub.ZsbTransport
public import RieszChaos.ProofsB.FlatBasic

/-! # Comparison of scores on the positive support of the original profile -/
@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace RieszChaos.ProofsB

variable {α T t : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

theorem zsb_score_mix (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) {N : ℕ} (hN : 1 ≤ N)
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    zsbF hα hf g N t z • (velocityScore (zsbF hα hf g N) t z - velocityScore f t z) =
      (zovEta N * zlgG hα hf g t z) •
        (velocityScore (zlgG hα hf g) t z - velocityScore f t z) := by
  have H := zsb_family hα hf hg
  have hp : 0 < zsbF hα hf g N t z := (H.trans N hN).positive t ht z
  have df := ((hf.schwartz.contDiff t ht).differentiable (by simp) z).hasFDerivAt
  have dg := (zlgG_contDiff hα hf hg ht).differentiable (by simp) z
  have hD : HasFDerivAt (zsbF hα hf g N t)
      ((1 - zovEta N) • fderiv ℝ (f t) z +
        zovEta N • fderiv ℝ (zlgG hα hf g t) z) z :=
    (df.const_smul (1 - zovEta N)).add (dg.hasFDerivAt.const_smul (zovEta N))
  apply ext_inner_right ℝ
  intro w
  rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    mul_sub, zpl_slice_score hp.ne' hD.differentiableAt, hD.fderiv]
  change ((1 - zovEta N) * fderiv ℝ (f t) z (0,w) +
    zovEta N * fderiv ℝ (zlgG hα hf g t) z (0,w)) - _ = _
  rw [← FlatM4.flat_score_inner hf ht, ← zpl_slice_score (zlgG_pos hα hf hg t z).ne' dg]
  unfold zsbF zlgF
  ring

theorem zsb_g_score (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hg : ZlgEnvelope f g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z,
      ‖velocityScore (zlgG hα hf g) t z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := zlgG_iter hα hf hg 1
  refine ⟨C,hC,fun t ht z => ?_⟩
  have hc : ContDiff ℝ 2 (zlgG hα hf g t) := (zlgG_contDiff hα hf hg ht).of_le (by norm_num)
  have hp := zlgG_pos hα hf hg t
  rw [zlg_vs_eq _ _ hc hp]
  refine (zlg_vs_norm _).trans ?_
  rw [zlg_abs_logD hc hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le),
    inv_mul_le_iff₀ (hp z), mul_comm, ← norm_iteratedFDeriv_one]
  exact h t ht z

#print axioms zsb_score_mix
#print axioms zsb_g_score

end RieszChaos.ProofsB
