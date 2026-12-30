module

public import RieszChaos.ProofsB.M3.DriftEnvelope
public import RieszChaos.ProofsB.M3.SpatialMass

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

noncomputable def mthree_spatial_envelope (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h, mthree_spatial_bound α C r Φ s x y u

theorem mthree_spatial_envelope_symm (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) :
    mthree_spatial_envelope α C r h Φ s x y = mthree_spatial_envelope α C r h Φ s y x := by
  unfold mthree_spatial_envelope mthree_spatial_bound
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  simp only [indicator_apply, mem_ofPred_eq,
    norm_sub_rev (position (Φ (s + u) s x)) (position (Φ (s + u) s y))]

/-- The spatial envelope and its extra velocity derivative. -/
theorem mthree_spatial_rows {α T C : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ 2 - α → ∀ r h s : ℝ,
        0 < r → r ≤ h → h ≤ H → s ∈ Icc (0 : ℝ) T → ∀ x : Phase,
        let E := mthree_spatial_envelope α C r h Φ s
        let μ := vlasovMeasure f s
        (∫⁻ y, ENNReal.ofReal (E x y ^ 2) ∂μ) ≤
          ENNReal.ofReal (K ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal (((2 * (h / r)) * E x y) ^ 2) ∂μ) ≤
          ENNReal.ofReal (K ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
        (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * E y x) ∂μ) ≤
          ENNReal.ofReal (K * (h / r) * h * r ^ d) := by
  obtain ⟨Cm, hCm, hmass⟩ := mthree_spatial_l1 hf hα hχ hΦ hC
  obtain ⟨H, hH, Cs, hCs, hsquare⟩ := mthree_spatial_l2 hf hα hχ hΦ hC
  let L := Cm
  let Q := Cs
  let K := 2 * (L + Q)
  have hL : 0 ≤ L := hCm
  have hQ : 0 ≤ Q := hCs
  refine ⟨min H 1, lt_min hH zero_lt_one, min_le_right _ _, K, by dsimp [K]; positivity, ?_⟩
  intro d hd had r h s hr hrh hhH hs x
  have hh : 0 < h := hr.trans_le hrh
  have hh1 : h ≤ 1 := hhH.trans (min_le_right _ _)
  let μ := vlasovMeasure f s
  let U y := mthree_spatial_envelope α C r h Φ s x y
  let R := r ^ (2 * (-1 + d))
  have hmassU := hmass d had r h s hr hrh hh1 hs x
  have hsqU := hsquare d hd had r h s hr hrh (hhH.trans (min_le_left _ _)) hs x
  have hKQ : 2 * Q ≤ K := by dsimp [K]; linarith
  have hKL : 2 * L ≤ K := by dsimp [K]; linarith
  have hQK : Q ≤ K := by linarith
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
  · simp_rw [mthree_spatial_envelope_symm α C r h Φ s _ x]
    change (∫⁻ y, ENNReal.ofReal ((2 * (h / r)) * U y) ∂μ) ≤ _
    refine (mthree_drift_lintegral_scale (by positivity) hmassU).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 * L) * (h / r) * h * r ^ d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKL (by positivity)) hh.le) (by positivity)

end RieszChaos.ProofsB
