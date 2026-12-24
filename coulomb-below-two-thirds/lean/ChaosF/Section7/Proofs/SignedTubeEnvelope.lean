module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- The envelope of a single dyadic encounter class. The gain
`min(1,u³) ≤ u` is what makes the incidence contribution to the second
moment independent of the dyadic radius. -/
theorem signed_tube_envelope {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (hD : Measurable D)
    (N W B q h y u cap : ℝ) (hN : 0 ≤ N) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hq : 0 ≤ q) (hh : 0 ≤ h) (hy : 0 < y) (hu : 0 < u) (hc : 0 ≤ cap)
    (hpos : ∀ z, 0 ≤ D z)
    (hsup : ∀ z, D z ≤ (W*(h*y^2*u*min 1 (u^3))+B)*min cap (q/(y*u)))
    (hmean : N*(∫ z, D z ∂μ) ≤ W*h*y*min 1 (u^3)) :
    (∀ z, D z ≤ W*q*h*y*min 1 (u^3)+B*min cap (q/(y*u))) ∧
      N*(∫ z, D z^2 ∂μ) ≤ q*h*W*(W*h*y^2+B) := by
  let a := min 1 (u^3)
  let k := min cap (q/(y*u))
  let C := W*q*h*y*a+B*k
  have ha : 0 ≤ a := le_min zero_le_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hau : a ≤ u := by
    by_cases hu1 : u ≤ 1
    · refine (min_le_right _ _).trans ?_
      calc
        u^3 = u*u*u := by ring
        _ ≤ 1*1*u := by gcongr
        _ = u := by ring
    · exact ha1.trans (le_of_not_ge hu1)
  have hk : 0 ≤ k := le_min hc (by positivity)
  have hku : k ≤ q/(y*u) := min_le_right _ _
  have hC : 0 ≤ C := by unfold C; positivity
  have hc1 : W*(h*y^2*u*a)*k ≤ W*q*h*y*a := by
    calc
      _ ≤ W*(h*y^2*u*a)*(q/(y*u)) := mul_le_mul_of_nonneg_left hku (by positivity)
      _ = _ := by field_simp [hy.ne',hu.ne']
  have hc2 : B*k*(W*h*y*a) ≤ q*h*W*B := by
    calc
      _ ≤ B*(q/(y*u))*(W*h*y*a) := by gcongr
      _ ≤ B*(q/(y*u))*(W*h*y*u) := by gcongr
      _ = _ := by field_simp [hy.ne',hu.ne']
  have hc3 : W*q*h*y*a*(W*h*y*a) ≤ q*h*W*(W*h*y^2) := by
    calc
      _ ≤ W*q*h*y*1*(W*h*y*1) := by gcongr
      _ = _ := by ring
  have hDC (z : Ω) : D z ≤ C := by
    have hh := hsup z
    change D z ≤ (W*(h*y^2*u*a)+B)*k at hh
    rw [add_mul] at hh
    exact hh.trans (add_le_add hc1 le_rfl)
  have hDi : Integrable D μ :=
    Integrable.of_bound hD.aestronglyMeasurable C
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hpos z)]; exact hDC z)
  have hD2i : Integrable (fun z => D z^2) μ :=
    Integrable.of_bound (hD.pow_const 2).aestronglyMeasurable (C^2)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hpos z) (hDC z) 2)
  refine ⟨hDC,?_⟩
  have h2 : ∫ z, D z^2 ∂μ ≤ C*(∫ z, D z ∂μ) := by
    rw [←integral_const_mul]
    exact integral_mono hD2i (hDi.const_mul _) fun z => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hDC z) (hpos z)
  calc
    _ ≤ N*(C*∫ z, D z ∂μ) := mul_le_mul_of_nonneg_left h2 hN
    _ = C*(N*∫ z, D z ∂μ) := by ring
    _ ≤ C*(W*h*y*a) := mul_le_mul_of_nonneg_left hmean hC
    _ ≤ _ := by
      unfold C
      rw [add_mul,mul_add]
      exact add_le_add hc3 hc2

end ChaosF.S7
