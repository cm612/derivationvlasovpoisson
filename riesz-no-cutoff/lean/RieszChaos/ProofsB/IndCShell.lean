module

public import RieszChaos.ProofsB.IndCMom
public import RieszChaos.ProofsB.IndCDefs
public import RieszChaos.ProofsB.MicTrunc
public import RieszChaos.ProofsB.IndBDischarge
public import RieszChaos.ProofsB.MshSSC

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

/-- Markov bound for the truncation event `{λ < |G|}` from an `L^{2l}` bound on `G`. -/
lemma indc_markov {N : ℕ} (μ : Measure (Config N)) (G : Config N → ℝ) {l : ℕ} (hl : 1 ≤ l) {M lam : ℝ} (hM : 0 ≤ M)
    (hlam : 0 < lam)
    (hG_bd : eLpNorm G (ENNReal.ofReal (2 * (l : ℝ))) μ ≤ ENNReal.ofReal M) :
    (μ {Z : Config N | lam < |G Z|}).toReal ≤ (M / lam) ^ (2 * l) := by
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp0 : ENNReal.ofReal (2 * (l : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hε : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have key := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := μ) hp0 ENNReal.ofReal_ne_top (f := G) hε
    (fun h => absurd h ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal (by positivity)] at key
  have hsub : {Z : Config N | lam < |G Z|} ⊆ {x : Config N | ENNReal.ofReal lam ≤ ‖G x‖ₑ} := by
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ ⊢
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hZ.le
  have h1 := (measure_mono hsub).trans key
  have hA : (ENNReal.ofReal lam)⁻¹ ^ (2 * (l : ℝ)) = ENNReal.ofReal ((lam⁻¹) ^ (2 * l)) := by
    rw [← ENNReal.ofReal_inv_of_pos hlam, show (2 * (l : ℝ)) = ((2 * l : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hlam.le) (by positivity), Real.rpow_natCast]
  have hB' : eLpNorm G (ENNReal.ofReal (2 * (l : ℝ))) μ ^ (2 * (l : ℝ)) ≤
      ENNReal.ofReal (M ^ (2 * l)) := by
    calc eLpNorm G (ENNReal.ofReal (2 * (l : ℝ))) μ ^ (2 * (l : ℝ))
        ≤ (ENNReal.ofReal M) ^ (2 * (l : ℝ)) := ENNReal.rpow_le_rpow hG_bd (by positivity)
      _ = ENNReal.ofReal (M ^ (2 * l)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hM (by positivity),
          show (2 * (l : ℝ)) = ((2 * l : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2 : μ {Z : Config N | lam < |G Z|} ≤ ENNReal.ofReal ((M / lam) ^ (2 * l)) := by
    refine h1.trans ?_
    rw [hA]
    calc ENNReal.ofReal (lam⁻¹ ^ (2 * l)) * eLpNorm G (ENNReal.ofReal (2 * (l : ℝ))) μ ^ (2 * (l : ℝ))
        ≤ ENNReal.ofReal (lam⁻¹ ^ (2 * l)) * ENNReal.ofReal (M ^ (2 * l)) :=
          mul_le_mul_of_nonneg_left hB' bot_le
      _ = ENNReal.ofReal (lam⁻¹ ^ (2 * l) * M ^ (2 * l)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal ((M / lam) ^ (2 * l)) := by
          congr 1
          rw [div_eq_mul_inv, mul_pow, mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Step 3 (IndCShell).** One truncated shell correction `Λ_λ ∘ P_r` with `λ = r^{η/2}`:
its sup norm is at most `2λ`, it is a smooth symmetric correction, it is micro-integrable, and its
transport residual is at most `e + C r` (Markov with `l` moments, `ηl ≥ 3`). -/
theorem indc_shell_thm {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    {d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hχ : SmoothCutoff χ)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {Λ : ℝ → ℝ} (hΛc : ContDiff ℝ 1 Λ) (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1)
    (hΛb : ∀ x : ℝ, |Λ x| ≤ 2) (hΛd : ∀ x : ℝ, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1)
    {η : ℝ} {l : ℕ} (hl1 : 1 ≤ l) (hηl : 3 ≤ η * l) (hη : 0 < η)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {r h b s e CB Cm : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrh : r ≤ h) (hh0 : 0 < h) (hhb : h ≤ 1)
    (hb : 0 ≤ b) (hs : s ∈ Set.Icc (0 : ℝ) T) (hCB : 0 ≤ CB) (hCm : 0 ≤ Cm)
    (hB : eLpNorm (fun Z : Config N => pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) 2
        (productLaw f s N) ≤ ENNReal.ofReal (CB * r ^ (-1 / 2 + d)))
    (hmom : eLpNorm (fun Z : Config N =>
        pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s) Z)
        (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤ ENNReal.ofReal (Cm * r ^ η))
    (he : configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S
            (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ) s Z +
          pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) ≤ e) :
    (∀ Z : Config N, |micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ) s Z| ≤ 2 * r ^ (η / 2)) ∧
    SmoothSymmetricCorrection T S (micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ)) ∧
    MicroIntegrable T f S (micTruncObs Λ (r ^ (η / 2))
        (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ))
        (shellSymmetrisedKernel α χ r f) s ∧
    configL1Norm f s (fun Z : Config N =>
        particleTransportDerivative T S (micTruncObs Λ (r ^ (η / 2))
            (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ)) s Z +
          pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) ≤
      e + CB * Cm ^ l * r := by
  have hsub : s ∈ profileTimeInterval T := Set.Icc_subset_Icc le_rfl (by linarith [hs.2]) hs
  have hR : IsRieszExponent α := ⟨hα1, by linarith⟩
  have hprobs : IsProbabilityMeasure (vlasovMeasure f s) := msh_mass hbase hframe hsub
  have hprodP : IsProbabilityMeasure (productLaw f s N) := by
    rw [show productLaw f s N = Measure.pi fun _ : Fin N => vlasovMeasure f s from rfl]
    infer_instance
  have hfs : Measurable (f s) := (hbase.schwartz.contDiff s hsub).continuous.measurable
  have hβc := msh_shell_continuousOn hR hbase hχ hr
  have hSSC := msh_pairAvg_ssc hR hbase hframe hh0 χ hχ r hr hS
  have hint := indb_microIntegrable_mshPClamp hR hbase hframe hS hχ hr hh0 hsub
  have hPm := msh_mshPClamp_measurable (N := N) (h := h) hbase.hT hframe hβc
  have hcont : Continuous (fun p : Phase × Phase => shellSymmetrisedKernel α χ r f s p.1 p.2) :=
    continuous_iff_continuousAt.2 fun w =>
      (msh_shell_differentiableAt hR hbase hχ hr hsub w).continuousAt
  have hqm : Measurable (Function.uncurry (shellSymmetrisedKernel α χ r f s)) :=
    Continuous.measurable hcont
  have hBm := measurable_pairKernelAverage (N := N) hqm
  have hBmem : MemLp (fun Z : Config N => pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z)
      2 (productLaw f s N) := by
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num)]
    exact lt_of_le_of_lt hB ENNReal.ofReal_lt_top
  have hlam : 0 < r ^ (η / 2) := Real.rpow_pos_of_pos hr _
  have hPeq : ∀ Z : Config N, mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ s Z =
      pairKernelAverage (micTriKernel T h (shellSymmetrisedKernel α χ r f) Φ s) Z := by
    intro Z
    simp only [mshPClamp]
    rw [indc_micClamp_of_mem hs]
  have hmomP : eLpNorm (fun Z : Config N =>
      mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ s Z)
      (ENNReal.ofReal (2 * (l : ℝ))) (productLaw f s N) ≤ ENNReal.ofReal (Cm * r ^ η) := by
    simp only [hPeq]
    exact hmom
  have hCm' : 0 ≤ Cm * r ^ η := mul_nonneg hCm (Real.rpow_nonneg hr.le _)
  have hmark := indc_markov (productLaw f s N)
    (fun Z : Config N => mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ s Z)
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
      |mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ s Z|}).toReal ≤
      ((Cm * r ^ (η / 2)) ^ l) ^ 2 := by
    rw [← hX]
    exact hmark
  have hb0 : 0 ≤ CB * r ^ (-1 / 2 + d) := mul_nonneg hCB (Real.rpow_nonneg hr.le _)
  have hmt := mic_trunc_observable hS hbase.hT hΛc hΛ1 hΛb hΛd hlam
    (mshPClamp (N := N) T h (shellSymmetrisedKernel α χ r f) Φ)
    (shellSymmetrisedKernel α χ r f) hsub hfs hSSC.toBoundedTransportCorrection.transport hPm hint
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
