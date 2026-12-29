module

public import RieszChaos.ProofsB.IndDT01
public import RieszChaos.ProofsB.IndIntDeriv
public import RieszChaos.ProofsB.IndBInputs

@[expose] public section

open Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The triangular shell kernel has a continuous and uniformly bounded phase derivative. -/
theorem varSup_outer_smooth {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T) :
    let P := shlP T h α χ r f Φ s
    ContDiff ℝ 1 (Function.uncurry P) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖fderiv ℝ (Function.uncurry P) (x, y)‖ ≤ C := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨indd_shlP_differentiable hα hf hΦ hχ hr hh hs, ?_⟩, ?_⟩
  · have hβc := msh_shell_continuousOn hα hf hχ hr
    have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
        DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) w :=
      fun t ht w => msh_shell_differentiableAt hα hf hχ hr ht w
    have hβpg := msh_shell_fderiv_continuousOn hα hf hχ hr
    exact ind_slice_continuous (msh_micTri_fderiv_continuousOn hf.hT hΦ hh hβc hβd hβpg) hs'
  · obtain ⟨M, _, hM⟩ := rk_flow_fderiv_bound hf hΦ
    obtain ⟨M', _, hM'⟩ := indb_flow_back_fderiv_bound hf hΦ
    obtain ⟨C, hC, hbound⟩ := ind_micTri_fderiv_le hα hf hΦ hχ hr hh hM hM'
    exact ⟨C, hC, fun x y => hbound s hs' (x, y)⟩

end RieszChaos.ProofsB
