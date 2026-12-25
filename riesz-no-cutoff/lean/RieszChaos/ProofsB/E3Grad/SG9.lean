module

public import RieszChaos.ProofsB.E3Grad.SG8

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
/-- Source-gradient estimate of TeX 3146: the first-variable derivative of
the time integral of the symmetrised regularised generator kernel has
Hilbert--Schmidt norm at most `C d⁻¹ min(√Δ, Δ/√d)`, with no logarithm. -/
theorem eq_softgrad_source_grad
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 →
        gradL2 (vlasovMeasure f 0)
            (fun z z' => ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') ≤
          C * (1 / d) * min (Real.sqrt (b0 - a0)) ((b0 - a0) / Real.sqrt d) := by
  obtain ⟨Csh, hCsh0, hCsh⟩ := eq_softgrad_shell hb hΦ
  obtain ⟨Cdy, hCdy0, hCdy⟩ := dyadic_shell_sum_le_general
  obtain ⟨Cc, hCc0, hCc⟩ := gradNorm_bSource_timeIntegral_le hb hΦ
  obtain ⟨Cf, hCf0, hCf⟩ := rawGradTimeIntegral_le_sum_shells hb hΦ
  let K : ℝ := 4 * (Cf + Cc) * (1 + Real.sqrt T0)
  have hsqrtT : 0 ≤ Real.sqrt T0 := Real.sqrt_nonneg T0
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  let C : ℝ := Csh * Cdy + K + 1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun d hd0 hd1 a0 b0 ha0 hbT hab => ?_⟩
  set μ : Measure Phase := vlasovMeasure f 0 with hμ
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  haveI hprobμ : IsProbabilityMeasure μ :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  haveI hprobρ : IsProbabilityMeasure ρ := by infer_instance
  set Δ : ℝ := b0 - a0 with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
  have hΔT : Δ ≤ T0 := by dsimp [Δ]; linarith
  set J : ℕ := dyadCutoffIndex d hd0 with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd0
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd0 hd1
  let S : ℕ → Phase × Phase → ℝ := fun j p =>
    ∫ v in a0..b0, rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2
  let B : ℕ → ℝ := fun j =>
    Csh * min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))
  have hS0 : ∀ j p, 0 ≤ S j p := by
    intro j p
    exact intervalIntegral.integral_nonneg hab (fun v _ =>
      rawGradShell_nonneg χ d f Φ (dyadRadius j) v p.1 p.2)
  have hSmeas : ∀ j, AEMeasurable (S j) ρ := by
    intro j
    simpa [S, hρ, hμ] using
      rawGradShell_timeIntegral_aemeasurable hb hΦ hd0 ha0 hab hbT (dyadRadius j)
  have hB0 : ∀ j, 0 ≤ B j := by
    intro j
    refine mul_nonneg hCsh0 (le_min ?_ ?_)
    · have hapos : 0 < dyadRadius j := dyadRadius_pos j
      positivity
    · have hapos : 0 < dyadRadius j := dyadRadius_pos j
      positivity
  have hSB : ∀ j < J,
      (∫⁻ p : Phase × Phase, ENNReal.ofReal ((S j p) ^ 2) ∂ρ) ≤
        ENNReal.ofReal (B j ^ 2) := by
    intro j hj
    have hdlt : d < dyadRadius j := dyadRadius_gt_of_lt_cutoff hd0 hj
    have hsh := hCsh d hd0 hd1 (dyadRadius j) (dyadRadius_pos j)
      (le_of_lt hdlt) (dyadRadius_le_one j) a0 b0 ha0 hbT hab
    have hKbound := lintegral_sq_le_of_kernelHSNorm_le (μ := μ)
      (K := timeIntegratedKernel (fun v z z' =>
        rawGradShell χ d f Φ (dyadRadius j) v z z') a0 b0)
      (C := B j) (hB0 j) hsh.1 (by
        dsimp [B, Δ]
        exact hsh.2)
    simpa [S, ρ, hρ, hμ, timeIntegratedKernel, Δ] using hKbound
  let Cconst : ℝ := Cf * Δ + Cc * (1 + Real.log (1 / d)) * Δ
  have hCconst0 : 0 ≤ Cconst := by
    dsimp [Cconst]
    have hlog0 : 0 ≤ 1 + Real.log (1 / d) := by
      have hlog : 0 ≤ Real.log (1 / d) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hd0]
        linarith
      linarith
    positivity
  have hpt : ∀ p : Phase × Phase,
      gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') p.1 p.2 ≤
        Cconst + ∑ j ∈ Finset.range J, S j p := by
    intro p
    have h1 := hCc d hd0 hd1 a0 b0 ha0 hbT hab p.1 p.2
    have h2 := hCf d hd0 hd1 a0 b0 ha0 hbT hab p
    dsimp only [S, Cconst, Δ, J]
    linarith
  have hgradMeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') p.1 p.2) ^ 2) ρ := by
    simpa [ρ, hρ, hμ] using
      gradNorm_bSource_timeIntegral_aemeasurable hb hΦ hd0 hd1 ha0 hbT hab
  have hlin2 := lintegral_sq_const_add_finset_sum_le (ρ := ρ) Cconst hCconst0
    S J hS0 hSmeas B hB0 hSB
  have hsum_Sp_meas : ∀ p : Phase × Phase,
      AEMeasurable (fun _ : Phase × Phase => Cconst) ρ := fun _ => aemeasurable_const
  have hGmeas0 : AEMeasurable (fun p : Phase × Phase =>
      Cconst + ∑ j ∈ Finset.range J, S j p) ρ := by
    have hsum := aemeasurable_finset_sum (μ := ρ) (Finset.range J)
      (g := S) (fun j _ => hSmeas j)
    exact (aemeasurable_const).add hsum
  have hGmeas : AEMeasurable (fun p : Phase × Phase =>
      (Cconst + ∑ j ∈ Finset.range J, S j p) ^ 2) ρ :=
    hGmeas0.pow_const 2
  have hGnonneg : ∀ p : Phase × Phase,
      0 ≤ Cconst + ∑ j ∈ Finset.range J, S j p := by
    intro p
    have hsum : 0 ≤ ∑ j ∈ Finset.range J, S j p :=
      Finset.sum_nonneg (fun j _ => hS0 j p)
    linarith
  have hsumB0 : 0 ≤ Cconst + ∑ j ∈ Finset.range J, B j := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range J, B j :=
      Finset.sum_nonneg (fun j _ => hB0 j)
    linarith
  have hGlin_final : (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((Cconst + ∑ j ∈ Finset.range J, S j p) ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal ((Cconst + ∑ j ∈ Finset.range J, B j) ^ 2) := by
    change (∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((Cconst + ∑ j ∈ Finset.range J, S j p) ^ 2) ∂ρ) ≤
      ENNReal.ofReal ((Cconst + ∑ j ∈ Finset.range J, B j) ^ 2)
    exact hlin2
  have hgradL2_le : gradL2 μ (fun z z' =>
      ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') ≤
      Cconst + ∑ j ∈ Finset.range J, B j :=
    gradL2_le_of_gradNormKernel_le_lintegral (μ := μ)
      (Q := fun z z' => ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z')
      (G := fun p : Phase × Phase => Cconst + ∑ j ∈ Finset.range J, S j p)
      (B := Cconst + ∑ j ∈ Finset.range J, B j) hsumB0 hgradMeas hpt
      hGnonneg hGmeas hGlin_final
  -- arithmetic conclusion
  have hconst_le := far_centring_const_le (T0 := T0) (d := d) (Δ := Δ)
    hCf0 hCc0 hb.hT0 hd0 hd1 hΔ0 hΔT
  have hmin0 : 0 ≤ min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
    refine le_min (Real.sqrt_nonneg Δ) ?_
    positivity
  have hX0 : 0 ≤ (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by positivity
  have hconst_le' : Cconst ≤ K * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := by
    dsimp [Cconst, Δ] at hconst_le ⊢
    dsimp [K]
    simpa [mul_assoc] using hconst_le
  have hsumMin := hCdy d Δ hd0 hd1 hΔ0 J hJle hJge
  have hsumB_eq : ∑ j ∈ Finset.range J, B j =
      Csh * ∑ j ∈ Finset.range J,
        min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ)) := by
    dsimp [B]
    exact (Finset.mul_sum (Finset.range J)
      (fun j => min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ)))
      Csh).symm
  have hsumB_le : ∑ j ∈ Finset.range J, B j ≤
      (Csh * Cdy) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := by
    rw [hsumB_eq]
    calc Csh * ∑ j ∈ Finset.range J,
          min (Real.sqrt Δ / dyadRadius j) (Δ / (dyadRadius j) ^ (3 / 2 : ℝ))
        ≤ Csh * (Cdy * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) :=
          mul_le_mul_of_nonneg_left hsumMin hCsh0
      _ = (Csh * Cdy) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := by ring
  have hbase_le : Cconst + ∑ j ∈ Finset.range J, B j ≤
      (Csh * Cdy + K) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := by
    calc Cconst + ∑ j ∈ Finset.range J, B j
        ≤ K * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) +
          (Csh * Cdy) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) :=
          add_le_add hconst_le' hsumB_le
      _ = (Csh * Cdy + K) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := by ring
  have hbase0 : 0 ≤ Csh * Cdy + K := by positivity
  have htarget_le : Csh * Cdy + K ≤ C := by dsimp [C]; linarith
  calc gradL2 μ (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z')
      ≤ Cconst + ∑ j ∈ Finset.range J, B j := hgradL2_le
    _ ≤ (Csh * Cdy + K) * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) := hbase_le
    _ ≤ C * ((1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d)) :=
        mul_le_mul_of_nonneg_right htarget_le hX0
    _ = C * (1 / d) * min (Real.sqrt (b0 - a0)) ((b0 - a0) / Real.sqrt d) := by
        dsimp [Δ]
        ring
