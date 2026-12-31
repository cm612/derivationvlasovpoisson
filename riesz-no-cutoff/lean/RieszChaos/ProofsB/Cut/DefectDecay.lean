module

public import RieszChaos.Estimates.MidScaleBasic

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- On the full subcritical range of shell parameters, the first row
(D=h^2 r^d) absorbs a small power loss and still gains a power over
the normalization by (h). -/
theorem cut_defect_subcritical_decay {N : ℕ} (hN : 1 ≤ N)
    {z η : ℝ} (hz : z ∈ Icc ((17:ℝ)/100) (5612/10000)) (hη : η ≤ 1/100) :
    let sc := expScalesSubcritical z
    (N:ℝ)^η * midD sc N / sc.h N ≤ (N:ℝ)^(-(1:ℝ)/100) := by
  intro sc
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hz₀ : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 17/100).trans hz.1
  have hb : 1/50 ≤ midSubXi * z := by
    rw [midSubXi_eq]
    calc
      _ ≤ ((812/10000:ℝ)/(5612/10000))*(17/100) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hz.1 (by norm_num)
  have hr : sc.r N ≤ 1 := by
    change (N:ℝ)^(-z) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hz₀)
  have hrd : sc.r N ^ sc.d ≤ 1 := by
    have hr₀ : 0 ≤ sc.r N := by dsimp [sc,expScalesSubcritical,expScales,lengthScale]; positivity
    exact Real.rpow_le_one (by exact hr₀) hr (by norm_num [sc,expScalesSubcritical,expScales])
  have hh : 0 < sc.h N := by dsimp [sc,expScalesSubcritical,expScales,lengthScale]; positivity
  have he : (N:ℝ)^η * midD sc N / sc.h N = ((N:ℝ)^η * sc.h N) * sc.r N^sc.d := by
    unfold midD
    field_simp
  rw [he]
  refine (mul_le_of_le_one_right (by positivity) hrd).trans ?_
  change (N:ℝ)^η * (N:ℝ)^(-(midSubXi*z)) ≤ (N:ℝ)^(-(1:ℝ)/100)
  rw [← Real.rpow_add hn₀]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end RieszChaos.ProofsB
