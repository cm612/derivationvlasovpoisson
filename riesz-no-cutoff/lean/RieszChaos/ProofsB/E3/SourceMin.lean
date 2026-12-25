module

public import RieszChaos.ProofsB.E3.RowBound2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma rowL2_bSource_min_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T0) (z : Phase),
        rowL2 (vlasovMeasure f 0)
          (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z ≤
          C * min (Real.sqrt ((b - a) * (1 + Real.log (1 / d))))
            ((b - a) / Real.sqrt d) := by
  obtain ⟨C1, hC10, hC1⟩ := rowL2_bSource_linear_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ
  obtain ⟨C2, hC20, hC2⟩ := rowL2_bSource_sqrt_le (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ L hL0 hTaylor
  refine ⟨max C1 C2, le_trans hC10 (le_max_left _ _), ?_⟩
  intro d hd hd1 a b ha hab hbT z
  have h1 := hC1 d hd hd1 a b ha hab hbT z
  have h2 := hC2 d hd hd1 a b ha hab hbT z
  have hC1le : C1 ≤ max C1 C2 := le_max_left _ _
  have hC2le : C2 ≤ max C1 C2 := le_max_right _ _
  have hA0 : 0 ≤ Real.sqrt ((b - a) * (1 + Real.log (1 / d))) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ (b - a) / Real.sqrt d := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  have hA_le : C2 * Real.sqrt ((b - a) * (1 + Real.log (1 / d))) ≤
      max C1 C2 * Real.sqrt ((b - a) * (1 + Real.log (1 / d))) :=
    mul_le_mul_of_nonneg_right hC2le hA0
  have hB_le : C1 * ((b - a) / Real.sqrt d) ≤ max C1 C2 * ((b - a) / Real.sqrt d) :=
    mul_le_mul_of_nonneg_right hC1le hB0
  have htarget : min (max C1 C2 * Real.sqrt ((b - a) * (1 + Real.log (1 / d))))
      (max C1 C2 * ((b - a) / Real.sqrt d)) =
      max C1 C2 * min (Real.sqrt ((b - a) * (1 + Real.log (1 / d))))
        ((b - a) / Real.sqrt d) := by
    rcases le_total (Real.sqrt ((b - a) * (1 + Real.log (1 / d)))) ((b - a) / Real.sqrt d) with hle | hle
    · rw [min_eq_left hle, min_eq_left (mul_le_mul_of_nonneg_left hle
        (le_trans hC10 (le_max_left _ _)))]
    · rw [min_eq_right hle, min_eq_right (mul_le_mul_of_nonneg_left hle
        (le_trans hC10 (le_max_left _ _)))]
  calc rowL2 (vlasovMeasure f 0)
        (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z
      ≤ min (max C1 C2 * Real.sqrt ((b - a) * (1 + Real.log (1 / d))))
          (max C1 C2 * ((b - a) / Real.sqrt d)) :=
        le_min (le_trans h2 hA_le) (le_trans h1 hB_le)
    _ = max C1 C2 * min (Real.sqrt ((b - a) * (1 + Real.log (1 / d))))
          ((b - a) / Real.sqrt d) := htarget

end RieszChaos.ProofsB.SoftGrad
