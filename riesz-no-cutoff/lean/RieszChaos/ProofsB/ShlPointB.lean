module

public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.ProofsB.ShlCentre

/-!
# Pointwise bound on the symmetrised shell kernel (input to M1 sup, TeX eq:shell)

`|b_{t,r}(z,z')| ≤ L_s (|Δx| + |Δv|) 2^α r^{-α} 1{|Δx| ≤ 2r} + 2 B C_E r^{3-α}` for `t ∈ [0,T+1]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

lemma shl_phaseNorm_le (w : Phase) : phaseNorm w ≤ ‖w.1‖ + ‖w.2‖ := by
  unfold phaseNorm phaseNormSq
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg w.1, norm_nonneg w.2]

lemma shl_phaseDist_le (z z' : Phase) : phaseDist z z' ≤ ‖z.1 - z'.1‖ + ‖z.2 - z'.2‖ := by
  unfold phaseDist
  have h := shl_phaseNorm_le (z - z')
  simpa [Prod.fst_sub, Prod.snd_sub] using h

lemma shl_phaseDist_pos (x x' : Pos) : phaseDist (x, 0) (x', 0) = ‖x - x'‖ := by
  unfold phaseDist phaseNorm phaseNormSq
  simp [Prod.fst_sub, Prod.snd_sub]

/-- Lipschitz constant of the centring field `E_t(x)`, uniform in `t ∈ [0,T+1]`. -/
theorem shl_field_lip {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ t ∈ profileTimeInterval T, ∀ x x' : Pos,
      ‖rieszField α f t x - rieszField α f t x'‖ ≤ Λ * ‖x - x'‖ := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  refine ⟨L, hL0, fun t ht x x' => ?_⟩
  have h := hL t ht (x, 0) (x', 0)
  simpa [position, shl_phaseDist_pos] using h

/-- Uniform bound and Lipschitz constant of the velocity score. -/
theorem shl_score_facts {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ Ls : ℝ, 0 ≤ Ls ∧ (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ B) ∧
      (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
        ‖velocityScore f t z - velocityScore f t z'‖ ≤ Ls * phaseDist z z') := by
  obtain ⟨B, hB0, hB⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨Ls, hLs0, hLs⟩ := hbase.score_boundedLipschitz.lipschitz
  exact ⟨B, hB0, Ls, hLs0, hB, hLs⟩

/-- Pointwise bound on the symmetrised shell kernel. -/
theorem shl_b_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} (hα : 0 < α)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖shellSymmetrisedKernel α χ r f t z z'‖ ≤
        K * ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
            (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0)) +
          K * r ^ (3 - α) := by
  obtain ⟨B, hB0, Ls, hLs0, hBd, hLsd⟩ := shl_score_facts hbase
  obtain ⟨C, hC0, hC⟩ := shl_centre_field_le hα hbase hχ
  refine ⟨Ls + 2 * B * C, by positivity, ?_⟩
  intro r hr t ht z z'
  rw [shl_shell_symm_eq, Real.norm_eq_abs]
  set D := ‖position z - position z'‖ + ‖velocity z - velocity z'‖ with hD
  set ifK := (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0) with hifK
  have hD0 : 0 ≤ D := by positivity
  have hifK0 : 0 ≤ ifK := by
    rw [hifK]; split_ifs <;> positivity
  have hK' : ‖shellRieszKernel α χ r (position z - position z')‖ ≤ ifK :=
    shl_shell_kernel_le hα hχ hr (position z - position z')
  have hpd : phaseDist z z' ≤ D := shl_phaseDist_le z z'
  have hΔ : ‖velocityScore f t z - velocityScore f t z'‖ ≤ Ls * D :=
    (hLsd t ht z z').trans (mul_le_mul_of_nonneg_left hpd hLs0)
  set p : ℝ := r ^ (3 - α) with hp
  have hp0 : 0 ≤ p := by positivity
  have T1 : |⟪velocityScore f t z - velocityScore f t z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ| ≤ Ls * D * ifK := by
    calc _ ≤ ‖velocityScore f t z - velocityScore f t z'‖ *
          ‖shellRieszKernel α χ r (position z - position z')‖ := abs_real_inner_le_norm _ _
      _ ≤ (Ls * D) * ifK :=
          mul_le_mul hΔ hK' (norm_nonneg _) (mul_nonneg hLs0 hD0)
      _ = Ls * D * ifK := rfl
  have T2 : |⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ| ≤ B * (C * p) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z) (hC r hr t ht _) (norm_nonneg _) hB0)
  have T3 : |⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ| ≤ B * (C * p) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z') (hC r hr t ht _) (norm_nonneg _) hB0)
  have hsum : |⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ -
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ| ≤
      Ls * D * ifK + B * (C * p) + B * (C * p) := by
    have h1 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ)
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ
    have h2 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ)
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ
    linarith
  have hKp1 : Ls * D * ifK ≤ (Ls + 2 * B * C) * (D * ifK) := by
    have : Ls * D * ifK = Ls * (D * ifK) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB0 hC0]) (mul_nonneg hD0 hifK0)
  have hKp2 : B * (C * p) + B * (C * p) ≤ (Ls + 2 * B * C) * p := by
    have : (Ls + 2 * B * C) * p = Ls * p + 2 * B * C * p := by ring
    rw [this]
    have : 0 ≤ Ls * p := mul_nonneg hLs0 hp0
    nlinarith
  calc |_| ≤ Ls * D * ifK + B * (C * p) + B * (C * p) := hsum
    _ ≤ (Ls + 2 * B * C) * (D * ifK) + (Ls + 2 * B * C) * p := by linarith
    _ = _ := by rw [hp]

end RieszChaos.ProofsB
