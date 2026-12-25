module

public import RieszChaos.Proofs.TbLink2

/-!
# `tb_link`: pairing of normalised centred bumps with `J_t`

`⟪tbNormLp a, J_t (tbNormLp b)⟫ = (√d_a)⁻¹ (√d_b)⁻¹ tbEntry D m t a b`
(`tb_link`). The constant parts of the centred bumps drop out because `J_kernel` is
separately centred (`tb_J_zero_left`, `tb_J_zero_right` in `TbLink2`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `J_kernel` times a bounded continuous function of the pair is integrable. -/
theorem tb_J_mul_integrable [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {ψ : Phase × Phase → ℝ} (hψ : Continuous ψ) {M : ℝ} (hψM : ∀ p, |ψ p| ≤ M) :
    Integrable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * ψ p)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have hb := (tb_J_integrable h D ht ht0).bdd_mul hψ.aestronglyMeasurable (c := M)
    (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hψM p)
  exact hb.congr (ae_of_all _ fun p => mul_comm _ _)

/-- Algebra of the centred pairing: the constants of `J`-integrals vanish. -/
theorem tb_expand_pair {μ' : Measure (Phase × Phase)} {J : Phase × Phase → ℝ}
    {A B : Phase → ℝ} {ma mb : ℝ} (hJ : Integrable J μ')
    (hJA : Integrable (fun p : Phase × Phase => J p * A p.1) μ')
    (hJB : Integrable (fun p : Phase × Phase => J p * B p.2) μ')
    (hJAB : Integrable (fun p : Phase × Phase => J p * (B p.2 * A p.1)) μ') :
    ∫ p, J p * (B p.2 - mb) * (A p.1 - ma) ∂μ' =
      ∫ p, J p * (B p.2 * A p.1) ∂μ' - mb * ∫ p, J p * A p.1 ∂μ' - ma * ∫ p, J p * B p.2 ∂μ'
        + ma * mb * ∫ p, J p ∂μ' := by
  have e : ∀ p : Phase × Phase, J p * (B p.2 - mb) * (A p.1 - ma) =
      (J p * (B p.2 * A p.1) - mb * (J p * A p.1)) - ma * (J p * B p.2) + (ma * mb) * J p := by
    intro p; ring
  simp_rw [e]
  have i1 : Integrable (fun p : Phase × Phase => J p * (B p.2 * A p.1) - mb * (J p * A p.1)) μ' :=
    hJAB.sub (hJA.const_mul mb)
  have i2 : Integrable (fun p : Phase × Phase =>
      J p * (B p.2 * A p.1) - mb * (J p * A p.1) - ma * (J p * B p.2)) μ' :=
    i1.sub (hJB.const_mul ma)
  rw [integral_add i2 (hJ.const_mul (ma * mb)), integral_sub i1 (hJB.const_mul ma),
    integral_sub hJAB (hJA.const_mul mb), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **`tb_link`**: the pairing of two normalised centred bumps with `J_t` is the normalised
kernel entry `tbEntry`. -/
theorem tb_link [IsFiniteMeasure (vlasovMeasure f 0)]
    (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t) {m : ℕ} (a b : Phase) :
    inner ℝ (tbNormLp (vlasovMeasure f 0) m a) (J_t D.Tfam t (tbNormLp (vlasovMeasure f 0) m b)) =
      (Real.sqrt (tbDen (vlasovMeasure f 0) m a))⁻¹ * (Real.sqrt (tbDen (vlasovMeasure f 0) m b))⁻¹ *
        tbEntry D m t a b := by
  obtain ⟨hcA, MA, hMA⟩ := tb_sb_props (centredBump_isSmoothBounded (μ := vlasovMeasure f 0) m a)
  obtain ⟨hcB, MB, hMB⟩ := tb_sb_props (centredBump_isSmoothBounded (μ := vlasovMeasure f 0) m b)
  obtain ⟨hbA, NA, hNA⟩ := tb_sb_props (bumpAt_isSmoothBounded m a)
  obtain ⟨hbB, NB, hNB⟩ := tb_sb_props (bumpAt_isSmoothBounded m b)
  have hJ := tb_J_integrable h D ht ht0
  have hJA := tb_J_mul_integrable h D ht ht0 (ψ := fun p : Phase × Phase => bumpAt m a p.1)
    (hbA.comp continuous_fst) (M := NA) (fun p => hNA p.1)
  have hJB := tb_J_mul_integrable h D ht ht0 (ψ := fun p : Phase × Phase => bumpAt m b p.2)
    (hbB.comp continuous_snd) (M := NB) (fun p => hNB p.2)
  have hJAB := tb_J_mul_integrable h D ht ht0
    (ψ := fun p : Phase × Phase => bumpAt m b p.2 * bumpAt m a p.1)
    ((hbB.comp continuous_snd).mul (hbA.comp continuous_fst)) (M := NB * NA)
    (fun p => by
      rw [abs_mul]
      exact mul_le_mul (hNB p.2) (hNA p.1) (abs_nonneg _) (le_trans (abs_nonneg _) (hNB p.2)))
  have z1 := tb_J_zero_left h D ht ht0 hbA hNA
  have z2 := tb_J_zero_right h D ht ht0 hbB hNB
  have z3 : ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * (fun _ => (1 : ℝ)) p.1
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = 0 :=
    tb_J_zero_left h D ht ht0 continuous_const (M := 1) (fun _ => by simp)
  simp only [mul_one] at z3
  have hexp := tb_expand_pair (μ' := (vlasovMeasure f 0).prod (vlasovMeasure f 0))
    (J := fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
    (A := bumpAt m a) (B := bumpAt m b) (ma := bumpMass (vlasovMeasure f 0) m a)
    (mb := bumpMass (vlasovMeasure f 0) m b) hJ hJA hJB hJAB
  have hent : ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * (bumpAt m b p.2 * bumpAt m a p.1)
      ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) = tbEntry D m t a b := by
    unfold tbEntry
    congr 1
    ext p
    ring
  unfold tbNormLp
  rw [map_smul, real_inner_smul_left, real_inner_smul_right,
    tb_lp_link h D ht ht0 hcA hcB hMA hMB (tb_smooth_coe _) (tb_smooth_coe _)]
  have key : ∫ p, J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2 * centredBump (vlasovMeasure f 0) m b p.2
      * centredBump (vlasovMeasure f 0) m a p.1 ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = tbEntry D m t a b := by
    simp only [centredBump]
    rw [hexp, hent, z1, z2, z3]
    ring
  rw [key]
  ring

end RieszChaos
