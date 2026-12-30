module

public import RieszChaos.ProofsB.Mid.MidKernelDifference

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- Uniform scalar Lipschitz estimate for the actual smooth cutoff on
nonnegative arguments, hence the exact ν⁻¹ velocity loss. -/
theorem mid_velocity_cutoff_difference {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ M : ℝ,0≤M ∧ ∀ ν : ℝ,0<ν→∀ w w' : Pos,
      |χ (‖w'‖/ν)-χ (‖w‖/ν)|≤M/ν*‖w'-w‖ := by
  have hdiff (a : ℝ) (ha : 0<a) : ContDiffAt ℝ (⊤ : ℕ∞) χ a :=
    hχ.contDiffOn.contDiffAt (Ici_mem_nhds ha)
  have hcont : ContinuousOn (deriv χ) (Icc 1 2) := by
    have H : ContDiffOn ℝ (⊤ : ℕ∞) χ (Ioi 0) := hχ.contDiffOn.mono (fun _ h=>h.le)
    exact (H.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).mono (fun a ha=>show 0<a from by linarith [ha.1])
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C := max M 0
  have hC : 0≤C := le_max_right _ _
  let clip (a : ℝ) := max 1 (min 2 a)
  have hclip (a : ℝ) : clip a∈Icc (1:ℝ) 2 := ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hχclip (a : ℝ) (ha : 0≤a) : χ (clip a)=χ a := by
    by_cases h1 : a≤1
    · have he : clip a=1 := by unfold clip; rw [min_eq_right (by linarith),max_eq_left h1]
      rw [he,hχ.eq_one _ ha h1,hχ.eq_one _ (by norm_num) (by norm_num)]
    · by_cases h2 : 2≤a
      · have he : clip a=2 := by unfold clip; rw [min_eq_left h2,max_eq_right (by norm_num)]
        rw [he,hχ.eq_zero _ h2,hχ.eq_zero _ (by norm_num)]
      · have he : clip a=a := by unfold clip; rw [min_eq_right (le_of_not_ge h2),max_eq_right (le_of_not_ge h1)]
        rw [he]
  have hclipLip (a b : ℝ) : |clip a-clip b|≤|a-b| := by
    unfold clip
    calc
      _ ≤ max |(1:ℝ)-1| |min 2 a-min 2 b| := abs_max_sub_max_le_max _ _ _ _
      _ = |min 2 a-min 2 b| := by simp
      _ ≤ max |(2:ℝ)-2| |a-b| := abs_min_sub_min_le_max _ _ _ _
      _ = _ := by simp
  refine ⟨C,hC,?_⟩
  intro ν hν w w'
  let a := ‖w'‖/ν
  let b := ‖w‖/ν
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (C:=C)
    (fun x hx=>(hdiff x (by linarith [hx.1])).differentiableAt (by simp))
    (fun x hx=>(hM x hx).trans (show M≤C from le_max_left _ _)) (convex_Icc (1:ℝ) 2) (hclip b) (hclip a)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,hχclip a ha,hχclip b hb] at h
  refine h.trans ?_
  have hgap : |a-b|≤‖w'-w‖/ν := by
    unfold a b
    rw [←sub_div,abs_div,abs_of_pos hν]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hν.le
  exact (mul_le_mul_of_nonneg_left ((hclipLip a b).trans hgap) hC).trans_eq (by ring)

end RieszChaos.ProofsB
