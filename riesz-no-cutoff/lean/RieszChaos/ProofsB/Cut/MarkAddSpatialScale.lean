module

public import RieszChaos.ProofsB.Cut.MarkAddScales

@[expose] public section
namespace RieszChaos.ProofsB

/-- An added spatial or drift gradient of size h r^{1+d} and its
velocity derivative of size h² r^{1+d} fit the h-normalized M3 rows. -/
theorem cut_mark_add_scaled_sizes (a : MidScales) (N : ℕ)
    {A bg bH : ℝ} (hA : 0 ≤ A) (hr : 0 < a.r N)
    (hrh : a.r N ≤ a.h N) (hh1 : a.h N ≤ 1)
    (hg : bg ≤ A*a.h N*(a.r N)^(1+a.d))
    (hH : bH ≤ A*(a.h N)^2*(a.r N)^(1+a.d)) :
    bg ≤ A*midG a N/(a.h N) ∧
    bH ≤ A*midM2 a N/(a.h N) ∧ bH ≤ A*midM1 a N/(a.h N) := by
  have hh := hr.trans_le hrh
  have hg' : a.h N*bg ≤ A*(a.h N)^2*(a.r N)^(1+a.d) :=
    (mul_le_mul_of_nonneg_left hg hh.le).trans_eq (by ring)
  have hH' : a.h N*bH ≤ A*(a.h N)^3*(a.r N)^(1+a.d) :=
    (mul_le_mul_of_nonneg_left hH hh.le).trans_eq (by ring)
  have hM' : (0:ℝ) ≤ A*(a.h N)^4*(a.r N)^(1+a.d) := by positivity
  have cap := cut_mark_add_sizes_of_projection a N (show (0:ℝ) ≤ 0 from le_rfl) hA hr hrh hh1 hg' hH' hM'
  refine ⟨(le_div_iff₀ hh).2 ?_, (le_div_iff₀ hh).2 ?_, (le_div_iff₀ hh).2 ?_⟩
  · simpa only [mul_comm bg,add_zero,mul_one] using cap.grad_square
  · simpa only [mul_comm bH,add_zero,mul_one] using cap.hess_square
  · simpa only [mul_comm bH,add_zero,mul_one] using cap.hess_mass

end RieszChaos.ProofsB
