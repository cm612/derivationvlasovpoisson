module
public import RieszChaos.ProofsB.Cut.MixJetSpatialRows
public import RieszChaos.ProofsB.Cut.MixJetDriftRows

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

theorem cut_mix_spatial_envelope_rows (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    (hpush : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval V.T, ∀ t ∈ profileTimeInterval V.T,
      MeasurePreserving (V.flow.Φ t s) (vlasovMeasure (V.F N) s) (vlasovMeasure (V.F N) t)) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ N, 1 ≤ N → ∀ C, 0 ≤ C → ∀ d : ℝ, 0 ≤ d → d ≤ 2 - V.α → ∀ r h s : ℝ,
        0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) V.T → ∀ x : Phase,
        let E := mthree_spatial_envelope V.α C r h V.flow.Φ s
        let μ := vlasovMeasure (V.F N) s
        (∫⁻ y, ENNReal.ofReal (E x y ^ 2) ∂μ) ≤
          ENNReal.ofReal ((K*C) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal (((2 * (h / r)) * E x y) ^ 2) ∂μ) ≤
          ENNReal.ofReal ((K*C) ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * E y x) ∂μ) ≤
          ENNReal.ofReal ((K*C) * (h / r) * h * r ^ d) := by
  obtain ⟨Cm, hCm, hmass⟩ := cut_mix_spatial_mass V hm hpush
  obtain ⟨H, hH, Cs, hCs, hsquare⟩ := cut_mix_spatial_square V hm hpush
  let K := 2 * (Cm + Cs)
  refine ⟨min H 1, lt_min hH zero_lt_one, min_le_right _ _, K, by dsimp [K]; positivity, ?_⟩
  intro N hN C hC d hd had r h s hr hrh hhH hs x
  let L := Cm*C
  let Q := Cs*C
  have hL : 0 ≤ L := by unfold L; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hh : 0 < h := hr.trans_le hrh
  have hh1 : h ≤ 1 := hhH.trans (min_le_right _ _)
  let μ := vlasovMeasure (V.F N) s
  let U y := mthree_spatial_envelope V.α C r h V.flow.Φ s x y
  let R := r ^ (2 * (-1 + d))
  have hmassU := hmass N hN C d r h s hC had hr hrh hh1 hs x
  have hsqU := hsquare N hN C hC d hd had r h s hr hrh (hhH.trans (min_le_left _ _)) hs x
  have hKQ : 2 * Q ≤ K*C := by unfold K; rw [mul_assoc,add_mul]; change _ ≤ 2*(L+Q); linarith
  have hKL : 2 * L ≤ K*C := by unfold K; rw [mul_assoc,add_mul]; change _ ≤ 2*(L+Q); linarith
  have hQK : Q ≤ K*C := by linarith
  refine ⟨hsqU.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hQ hQK 2) hh.le) (by positivity)
  · change (∫⁻ y, ENNReal.ofReal (((2 * (h / r)) * U y) ^ 2) ∂μ) ≤ _
    simp_rw [fun y : Phase => mul_pow (2 * (h / r)) (U y) 2]
    refine (mthree_drift_lintegral_scale (sq_nonneg (2 * (h / r))) hsqU).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 * Q) ^ 2 * (h / r) ^ 2 * h * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKQ 2) (sq_nonneg _)) hh.le)
        (by dsimp [R]; positivity)
  · simp_rw [mthree_spatial_envelope_symm V.α C r h V.flow.Φ s _ x]
    change (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * U y) ∂μ) ≤ _
    refine (mthree_drift_lintegral_scale (by positivity) hmassU).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 * L) * (h / r) * h * r ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKL (by positivity)) hh.le) (by positivity)

end RieszChaos.ProofsB
