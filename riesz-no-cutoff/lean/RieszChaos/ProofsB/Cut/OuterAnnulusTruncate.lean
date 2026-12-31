module

public import RieszChaos.ProofsB.Cut.OuterAnnulusRegular
public import RieszChaos.ProofsB.IndCShell

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 600000 in
/-- Scalar clipping preserves the full-annulus error with the same
moment correction as the dyadic shells. -/
theorem cut_outer_annulus_truncate {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hχ : SmoothCutoff χ)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1)
    (hΛb : ∀ x : ℝ, |Λ x| ≤ 2) (hΛd : ∀ x : ℝ, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1)
    {η : ℝ} {l : ℕ} (hl1 : 1 ≤ l) (hηl : 3 ≤ η * l) (hη : 0 < η)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {a r h s e CB Cm : ℝ} (ha : 0 < a) (har : a ≤ r) (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r ≤ h) (hh0 : 0 < h) (hhb : h ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hCB : 0 ≤ CB) (hCm : 0 ≤ Cm)
    (hB : eLpNorm (fun Z : Config N => pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) 2
        (productLaw f s N) ≤ ENNReal.ofReal (CB * r ^ (-1 / 2 + d)))
    (hmom : eLpNorm (fun Z : Config N =>
        pairKernelAverage (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z)
        (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤ ENNReal.ofReal (Cm * r ^ η))
    (hSSC : SmoothSymmetricCorrection T S
      (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ))
    (hint : MicroIntegrable T f S
      (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ)
      (bKernel (cut_annulus_pair α χ a r f)) s)
    (he : configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S
            (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z +
          pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) ≤ e) :
    (∀ Z : Config N, |micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ) s Z| ≤ 2 * r ^ (η / 2)) ∧
    SmoothSymmetricCorrection T S (micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ)) ∧
    MicroIntegrable T f S (micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ))
        (bKernel (cut_annulus_pair α χ a r f)) s ∧
    configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S (micTruncObs Λ (r ^ (η / 2))
            (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ)) s Z +
          pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z) ≤
      e + CB * Cm ^ l * r := by
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hR : IsRieszExponent α := ⟨hα1, by linarith⟩
  have hprobs : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hsub
  have hprodP : IsProbabilityMeasure (productLaw f s N) := by
    rw [show productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s from rfl]
    infer_instance
  have hfs : Measurable (f s) := (hbase.schwartz.contDiff s hsub).continuous.measurable
  have hβc := cut_outer_annulus_continuousOn hR hbase hχ ha har
  have hPm := msh_mshPClamp_measurable (N := N) (h := h) hbase.hT hframe hβc
  have hcont : Continuous (fun p : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) s p.1 p.2) :=
    continuous_iff_continuousAt.2 fun w =>
      (cut_outer_annulus_hasFDerivAt hR hbase hχ ha har hsub w).differentiableAt.continuousAt
  have hqm : Measurable (Function.uncurry (bKernel (cut_annulus_pair α χ a r f) s)) :=
    Continuous.measurable hcont
  have hBm := measurable_pairKernelAverage (N := N) hqm
  have hBmem : MemLp (fun Z : Config N => pairKernelAverage (bKernel (cut_annulus_pair α χ a r f) s) Z)
      2 (productLaw f s N) := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num)]
    exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  have hlam : 0 < r ^ (η / 2) := Real.rpow_pos_of_pos hr _
  have hPeq : ∀ Z : Config N, mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ s Z =
      pairKernelAverage (micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s) Z := by
    intro Z
    simp only [mshPClamp]
    rw [indc_micClamp_of_mem hs]
  have hmomP : eLpNorm (fun Z : Config N =>
      mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ s Z)
      (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤ ENNReal.ofReal (Cm * r ^ η) := by
    simp only [hPeq]
    exact hmom
  have hCm' : 0 ≤ Cm * r ^ η := mul_nonneg hCm (Real.rpow_nonneg hr.le _)
  have hmark := indc_markov (productLaw f s N)
    (fun Z : Config N => mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ s Z)
    hl1 hCm' hlam hmomP
  have hr_eta : r ^ η = r ^ (η / 2) * r ^ (η / 2) := by
    rw [← Real.rpow_add hr]
    ring_nf
  have hX : (Cm * r ^ η / r ^ (η / 2)) ^ (2 * l) = ((Cm * r ^ (η / 2)) ^ l) ^ 2 := by
    have : Cm * r ^ η / r ^ (η / 2) = Cm * r ^ (η / 2) := by
      rw [hr_eta]
      field_simp
    rw [this]
    ring
  have hδ : (productLaw f s N {Z : Config N | r ^ (η / 2) <
      |mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ s Z|}).toReal ≤
      ((Cm * r ^ (η / 2)) ^ l) ^ 2 := by
    rw [← hX]
    exact hmark
  have hb0 : 0 ≤ CB * r ^ (-1 / 2 + d) := mul_nonneg hCB (Real.rpow_nonneg hr.le _)
  have hmt := mic_trunc_observable hS hbase.hT hΛc hΛ1 hΛb hΛd hlam
    (mshPClamp (N := N) T h (bKernel (cut_annulus_pair α χ a r f)) Φ)
    (bKernel (cut_annulus_pair α χ a r f)) hsub hfs hSSC.toBoundedTransportCorrection.transport hPm hint
    e (CB * r ^ (-1 / 2 + d)) (((Cm * r ^ (η / 2)) ^ l) ^ 2) hb0 hBmem hB he hδ
  obtain ⟨-, -, hsup', hint', hres⟩ := hmt
  have hSSC2 := msh_trunc_ssc hSSC hΛc hΛb hlam
  refine ⟨hsup', hSSC2, hint', ?_⟩
  refine hres.trans ?_
  rw [Real.sqrt_sq (pow_nonneg (mul_nonneg hCm (Real.rpow_nonneg hr.le _)) _)]
  have hexp : r ^ (-1 / 2 + d) * r ^ (η / 2 * l) = r ^ (-1 / 2 + d + η / 2 * l) :=
    (Real.rpow_add hr _ _).symm
  have hle : r ^ (-1 / 2 + d + η / 2 * l) ≤ r := by
    have h3 : η / 2 * (l : ℝ) = η * l / 2 := by ring
    calc r ^ (-1 / 2 + d + η / 2 * l) ≤ r ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr hr1 (by rw [h3]; linarith)
      _ = r := Real.rpow_one r
  have key : CB * r ^ (-1 / 2 + d) * (Cm * r ^ (η / 2)) ^ l ≤ CB * Cm ^ l * r := by
    calc CB * r ^ (-1 / 2 + d) * (Cm * r ^ (η / 2)) ^ l
        = CB * Cm ^ l * (r ^ (-1 / 2 + d) * r ^ (η / 2 * l)) := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (η / 2)) l, ← Real.rpow_mul hr.le]
          ring
      _ = CB * Cm ^ l * r ^ (-1 / 2 + d + η / 2 * l) := by rw [hexp]
      _ ≤ CB * Cm ^ l * r := mul_le_mul_of_nonneg_left hle (mul_nonneg hCB (pow_nonneg hCm _))
  linarith

end RieszChaos.ProofsB
