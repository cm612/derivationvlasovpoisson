module

public import RieszChaos.ProofsB.M3.RowTon
public import RieszChaos.ProofsB.M3.WeightedSlice

/-! # Uniform weighted bounds for the integrated gradient majorant -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- The constants are uniform for all shell exponents, including zero. -/
theorem mthree_weighted {α T θ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hθ : 0 < θ) (hθ1 : θ < 1) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ H : ℝ, 0 < H ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (C d r h s : ℝ), 0 ≤ C → 0 ≤ d → d ≤ 2 - α → 0 < r → r ≤ h → h ≤ H →
        s ∈ Icc (0 : ℝ) T → ∀ (x : Phase) (ζ : Pos),
        (∫⁻ y, ENNReal.ofReal ((∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s x y u) *
            ‖rieszKernel α (position y - ζ)‖) ∂vlasovMeasure f s) ≤
          ENNReal.ofReal (C * K * r ^ (d - θ)) := by
  obtain ⟨H, hH, hH1, D, M, hD, hM, hslice⟩ := mthree_weighted_slice hf hα hα2 hΦ
  refine ⟨H, hH, D / θ + 2 * M, by positivity, ?_⟩
  intro C d r h s hC _ hd hr hrh hh hs x ζ
  have hh0 := hr.trans_le hrh
  have hh1 := hh.trans hH1
  have hr1 := hrh.trans hh1
  let W (y : Phase) := ‖rieszKernel α (position y - ζ)‖
  have hW : Measurable W :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm
  refine (mthree_grad_ton hf hα hχ hΦ hr hh0 hh1 hs hC x hW
    (fun _ => norm_nonneg _)).trans ?_
  let R := C * r ^ (d - θ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∫⁻ u in Ioc (0 : ℝ) h, ENNReal.ofReal R *
        ENNReal.ofReal (D * u ^ (-1 + θ) + 2 * M) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have huI : u ∈ Ioc (0 : ℝ) h := hu
      have hu0 := huI.1
      refine (hslice C r h s u hC hr hrh hh hs (Ioc_subset_Icc_self huI) x ζ).trans ?_
      rw [← ENNReal.ofReal_mul hR]
      apply ENNReal.ofReal_le_ofReal
      have hrpow : r ^ (2 - α) * r ^ (-θ) ≤ r ^ (d - θ) := by
        rw [← Real.rpow_add hr]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      have htail : r ^ (2 - α) ≤ r ^ (d - θ) :=
        Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
      have hru2 : r + u ≤ 2 := by linarith [huI.2]
      calc
        _ ≤ C * r ^ (2 - α) * (D * (r ^ (-θ) * u ^ (-1 + θ)) + M * (r + u)) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left
              (mthree_weighted_inv_le hr hu0 hθ.le hθ1.le) hD) le_rfl) (by positivity)
        _ = C * D * (r ^ (2 - α) * r ^ (-θ)) * u ^ (-1 + θ) +
            C * M * r ^ (2 - α) * (r + u) := by ring
        _ ≤ C * D * r ^ (d - θ) * u ^ (-1 + θ) + C * M * r ^ (d - θ) * 2 := by
          exact add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
              (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left htail (by positivity)) hru2
              (by positivity) (by positivity))
        _ = _ := by dsimp [R]; ring
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal (D / θ + 2 * M) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (mthree_weighted_time hh0 hh1 hθ hD (by positivity)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hR]
      congr 1
      dsimp [R]
      ring

end RieszChaos.ProofsB
