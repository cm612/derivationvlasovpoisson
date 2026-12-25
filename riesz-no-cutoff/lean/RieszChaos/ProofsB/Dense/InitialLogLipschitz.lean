module

public import RieszChaos.ProofsB.Dense.InitialLogModulus
public import RieszChaos.ProofsB.InfoData.PerturbLog

/-! # The normalized smooth profiles have uniformly Lipschitz logarithms -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem dense_initial_log_lipschitz {A : ℝ} {u : CbSmoothProfile}
    (hu : u∈profileOA A) (z w : Phase) :
    |Real.log (normalizedExpDensity u z)-Real.log (normalizedExpDensity u w)|  ≤ 
      (2+A)*‖z-w‖ := by
  have hsemi : cbSmoothSeminorm 1 u  ≤  A :=
    (Finset.single_le_sum (fun n _=>cbSmoothSeminorm_nonneg n u)
      (show 1 ∈ Finset.range (16+1) by decide)).trans (show cbNorm16 u<A from hu).le
  have hbd : BddAbove (range fun x : Phase => ‖iteratedFDeriv ℝ 1 (u:Phase→ℝ) x‖) := by
    obtain ⟨B,_,hB⟩ := u.2.2 1
    exact ⟨B,by rintro _ ⟨q,rfl⟩; exact hB q⟩
  have hdu (q : Phase) : ‖fderiv ℝ (u:Phase→ℝ) q‖  ≤  A := by
    rw [← norm_iteratedFDeriv_one]
    exact (le_csSup hbd ⟨q,rfl⟩).trans hsemi
  have hu' : |(u:Phase→ℝ) z-(u:Phase→ℝ) w|  ≤  A*‖z-w‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun q=>fderiv ℝ (u:Phase→ℝ) q)
      (fun q _=>(u.2.1.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
      (fun q _=>hdu q) (mem_univ _) (mem_univ _)
  have hjb : |japaneseBracket z-japaneseBracket w|  ≤  2*‖z-w‖ := by
    rw [← Real.norm_eq_abs]
    exact (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun q=>fderiv ℝ japaneseBracket q)
      (fun q _=>(w1_jb_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
      (fun q _=>w1_jb_fderiv_bound q) (mem_univ _) (mem_univ _)
  have he (q : Phase) : Real.log (normalizedExpDensity u q) =
      -(Real.log (expPartition u))-japaneseBracket q+(u:Phase→ℝ) q := by
    rw [normalizedExpDensity_apply,Real.log_mul (inv_ne_zero (expPartition_pos u).ne')
      (Real.exp_pos _).ne',Real.log_inv,Real.log_exp]
    ring
  rw [he,he]
  rw [show -(Real.log (expPartition u))-japaneseBracket z+(u:Phase→ℝ) z -
      (-(Real.log (expPartition u))-japaneseBracket w+(u:Phase→ℝ) w) =
        ((u:Phase→ℝ) z-(u:Phase→ℝ) w)+ -(japaneseBracket z-japaneseBracket w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [hu',hjb]

end RieszChaos.ProofsB
