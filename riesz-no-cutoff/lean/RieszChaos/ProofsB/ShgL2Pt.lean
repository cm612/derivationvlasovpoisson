module

public import RieszChaos.ProofsB.ShlPointB

/-!
# Pointwise bound for the M1 L² estimate (TeX eq:shell, second line)

The symmetrised shell kernel is bounded using the uniform bound `B` on the velocity score
(not its Lipschitz constant): `|b| ≤ 2B · 1{|Δx| ≤ 2r} 2^α r^{-α} + 2 B C r^{3-α}`.
The kernel is also symmetric in its two phase arguments.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Symmetry of the shell kernel in its two phase arguments. -/
lemma shg_shell_symm (α : ℝ) (χ : ℝ → ℝ) (r : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z z' : Phase) :
    shellSymmetrisedKernel α χ r f t z z' = shellSymmetrisedKernel α χ r f t z' z := by
  have hK : shellRieszKernel α χ r (position z' - position z) =
      -shellRieszKernel α χ r (position z - position z') := by
    rw [← neg_sub, shl_shellRieszKernel_neg]
  rw [shl_shell_symm_eq, shl_shell_symm_eq, hK]
  have hs : velocityScore f t z' - velocityScore f t z =
      -(velocityScore f t z - velocityScore f t z') := (neg_sub _ _).symm
  rw [hs, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Pointwise bound on the symmetrised shell kernel with the score bound `B`. -/
theorem shg_b_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} (hα : 0 < α)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖shellSymmetrisedKernel α χ r f t z z'‖ ≤
        K * (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0) +
          K * r ^ (3 - α) := by
  obtain ⟨B, hB0, Ls, hLs0, hBd, _⟩ := shl_score_facts hbase
  obtain ⟨C, hC0, hC⟩ := shl_centre_field_le hα hbase hχ
  refine ⟨2 * B * (1 + C), by positivity, ?_⟩
  intro r hr t ht z z'
  rw [shl_shell_symm_eq]
  set ifK := (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0) with hifK
  have hifK0 : 0 ≤ ifK := by
    rw [hifK]; split_ifs <;> positivity
  have hK' : ‖shellRieszKernel α χ r (position z - position z')‖ ≤ ifK :=
    shl_shell_kernel_le hα hχ hr (position z - position z')
  have hψ : ‖velocityScore f t z - velocityScore f t z'‖ ≤ 2 * B := by
    calc ‖velocityScore f t z - velocityScore f t z'‖
        ≤ ‖velocityScore f t z‖ + ‖velocityScore f t z'‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hBd t ht z) (hBd t ht z')
      _ = 2 * B := by ring
  have T1 : |⟪velocityScore f t z - velocityScore f t z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ| ≤ 2 * B * ifK := by
    calc _ ≤ ‖velocityScore f t z - velocityScore f t z'‖ *
          ‖shellRieszKernel α χ r (position z - position z')‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * B) * ifK :=
          mul_le_mul hψ hK' (norm_nonneg _) (by linarith)
  have T2 : |⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ| ≤ B * (C * r ^ (3 - α)) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z) (hC r hr t ht _) (norm_nonneg _) hB0)
  have T3 : |⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ| ≤ B * (C * r ^ (3 - α)) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z') (hC r hr t ht _) (norm_nonneg _) hB0)
  have hsum : ‖⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ -
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ‖ ≤
      2 * B * ifK + B * (C * r ^ (3 - α)) + B * (C * r ^ (3 - α)) := by
    rw [Real.norm_eq_abs]
    have h1 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ)
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ
    have h2 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ)
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ
    linarith
  have hC1 : 2 * B ≤ 2 * B * (1 + C) := by nlinarith [mul_nonneg hB0 hC0]
  have hC2 : 2 * B * C ≤ 2 * B * (1 + C) := by nlinarith [mul_nonneg hB0 hC0]
  have hp0 : 0 ≤ r ^ (3 - α) := by positivity
  calc _ ≤ _ := hsum
    _ ≤ 2 * B * (1 + C) * ifK + 2 * B * (1 + C) * r ^ (3 - α) := by
        have e1 : 2 * B * ifK ≤ 2 * B * (1 + C) * ifK :=
          mul_le_mul_of_nonneg_right hC1 hifK0
        have e2 : B * (C * r ^ (3 - α)) + B * (C * r ^ (3 - α)) ≤
            2 * B * (1 + C) * r ^ (3 - α) := by
          have : B * (C * r ^ (3 - α)) + B * (C * r ^ (3 - α)) =
              2 * B * C * r ^ (3 - α) := by ring
          rw [this]
          nlinarith [mul_le_mul_of_nonneg_right hC2 hp0]
        linarith

end RieszChaos.ProofsB
