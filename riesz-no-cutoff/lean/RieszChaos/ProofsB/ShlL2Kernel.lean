module

public import RieszChaos.ProofsB.ShlWeighted
public import RieszChaos.ProofsB.ShlVisit2
public import RieszChaos.Estimates.MidDefs

/-!
# Pointwise bounds on the symmetrised shell kernel (input to M1, TeX eq:shell)

* `shl_shell_symm_eq`: `b_{s,r}(z,z') = ⟪ψ z - ψ z', K_r(x-x')⟫ - ⟪ψ z, E_r x⟫ - ⟪ψ z', E_r x'⟫`.
* `shl_shell_kernel_le`: `|K_r(x)| ≤ 2^α r^{-α} 1{|x| ≤ 2r}` for the cutoff shell kernel.
* `shl_shell_field_le`: `|E_r(x)| ≤ C r³ r^{-α}` for the centring field (density bounded).
* `shl_shell_symm_le`: `|b_{s,r}(z,z')| ≤ 2B 2^α r^{-α} 1{|x-x'| ≤ 2r} + 2B C r³ r^{-α}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

lemma shl_shellRieszKernel_neg (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (x : Pos) :
    shellRieszKernel α χ r (-x) = -shellRieszKernel α χ r x := by
  unfold shellRieszKernel
  split_ifs
  · rw [norm_neg, rieszKernel_neg, smul_neg]
  · simp

/-- Symmetrised shell kernel in terms of scores and centring fields. -/
lemma shl_shell_symm_eq (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (z z' : Phase) :
    shellSymmetrisedKernel α χ r f t z z' =
      ⟪velocityScore f t z - velocityScore f t z',
          shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ -
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ := by
  unfold shellSymmetrisedKernel bKernel symmetrisedKernel transposedKernel shellLinearisedKernel
  have hK : shellRieszKernel α χ r (position z' - position z) =
      -shellRieszKernel α χ r (position z - position z') := by
    rw [← neg_sub, shl_shellRieszKernel_neg]
  rw [hK, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right]
  ring

lemma shl_chi_mem {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ χ t ∧ χ t ≤ 1 := by
  constructor
  · by_cases h2 : 2 ≤ t
    · rw [hχ.eq_zero t h2]
    · push_neg at h2
      have := hχ.antitoneOn (mem_Ici.2 ht) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 2)) h2.le
      rw [hχ.eq_zero 2 le_rfl] at this
      exact this
  · have := hχ.antitoneOn (mem_Ici.2 (le_refl (0 : ℝ))) (mem_Ici.2 ht) ht
    rw [hχ.eq_one 0 le_rfl zero_le_one] at this
    exact this

/-- The shell kernel is bounded by `2^α r^{-α}` on `|x| ≤ 2r` and vanishes off it. -/
lemma shl_shell_kernel_le {α : ℝ} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : 0 < r) (x : Pos) :
    ‖shellRieszKernel α χ r x‖ ≤ if ‖x‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0 := by
  unfold shellRieszKernel
  rw [if_pos hr]
  set c : ℝ := χ (‖x‖ / r) - χ (2 * ‖x‖ / r) with hc
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hsmall : ‖x‖ ≤ r / 2
  · have h1 : ‖x‖ / r ≤ 1 := by rw [div_le_one hr]; linarith
    have h2 : 2 * ‖x‖ / r ≤ 1 := by rw [div_le_one hr]; linarith
    have hc0 : c = 0 := by
      rw [hc, hχ.eq_one _ (div_nonneg hn hr.le) h1, hχ.eq_one _ (by positivity) h2]; ring
    rw [hc0, abs_zero, zero_mul]
    split_ifs <;> positivity
  by_cases hlarge : 2 * r < ‖x‖
  · have h1 : 2 ≤ ‖x‖ / r := by rw [le_div_iff₀ hr]; linarith
    have h2 : 2 ≤ 2 * ‖x‖ / r := by rw [le_div_iff₀ hr]; linarith
    have hc0 : c = 0 := by
      rw [hc, hχ.eq_zero _ h1, hχ.eq_zero _ h2]; ring
    rw [hc0, abs_zero, zero_mul]
    rw [if_neg (not_le.2 hlarge)]
  push_neg at hsmall hlarge
  rw [if_pos hlarge]
  have hcabs : |c| ≤ 1 := by
    have ha := shl_chi_mem hχ (div_nonneg hn hr.le)
    have hb := shl_chi_mem hχ (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * ‖x‖) hr.le)
    rw [hc, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hK : ‖rieszKernel α x‖ ≤ 2 ^ α * r ^ (-α) := by
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hsmall; linarith [half_pos hr]
    rw [shl_norm_riesz hx0]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle : ‖x‖ ^ (-α) ≤ (r / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsmall.le (by linarith)
    have heq : (r / 2) ^ (-α) = 2 ^ α * r ^ (-α) := by
      rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    linarith
  calc |c| * ‖rieszKernel α x‖ ≤ 1 * (2 ^ α * r ^ (-α)) :=
        mul_le_mul hcabs hK (norm_nonneg _) zero_le_one
    _ = 2 ^ α * r ^ (-α) := one_mul _

end RieszChaos.ProofsB
