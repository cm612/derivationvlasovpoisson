module

public import RieszChaos.ProofsB.Mid.MidCoordinateProj

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- The coordinate projections are orthogonal in the actual product
L² law. In particular each centering operation is a contraction, so
the N7 table of raw projection bounds controls all Hoeffding modes. -/
theorem mid_projection_orthogonal {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} (a : Fin n) (V : (Fin n→X)→ℝ) (hm : Measurable V)
    {B : ℝ} (hB : 0≤B) (hb : ∀ z,|V z|≤B) :
    (∫ z,V z^2 ∂(Measure.pi fun _ : Fin n=>μ)) =
      (∫ z,midP μ a V z^2 ∂(Measure.pi fun _ : Fin n=>μ))+
      (∫ z,midC μ a V z^2 ∂(Measure.pi fun _ : Fin n=>μ)) := by
  let ρ := Measure.pi fun _ : Fin n=>μ
  let P := midP μ a V
  let C := midC μ a V
  obtain ⟨hPm,hPb,hPconst,_⟩ := midP_basic μ a V hm hb
  obtain ⟨hCm,hCb,hC0⟩ := midC_basic μ a V hm hb
  have hInt (f : (Fin n→X)→ℝ) (hm : Measurable f) (D : ℝ) (hD : 0≤D) (hb : ∀ z,|f z|≤D) :
      Integrable (fun z=>f z^2) ρ :=
    (integrable_const (D^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        change ‖f z^2‖ ≤ D^2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
  have hPi := hInt P hPm B hB hPb
  have hCi := hInt C hCm (2*B) (by positivity) hCb
  have hPC : Integrable (fun z=>P z*C z) ρ :=
    (integrable_const (B*(2*B))).mono' (hPm.mul hCm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        change ‖P z*C z‖ ≤ B*(2*B)
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul (hPb z) (hCb z) (abs_nonneg _) hB)
  have hPC0 : ∫ z,P z*C z ∂ρ=0 := by
    apply be_integral_zero_of_update a hPm hCm hPconst _ hPC
    intro z
    have H := congrFun hC0 z
    exact H
  have he (z : Fin n→X) : V z^2=P z^2+C z^2+2*(P z*C z) := by
    change V z^2=P z^2+(V z-P z)^2+2*(P z*(V z-P z))
    ring
  simp_rw [he]
  change (∫ z, (P z ^ 2 + C z ^ 2) + 2*(P z*C z) ∂ρ) = _
  calc
    _ = (∫ z,P z^2+C z^2 ∂ρ) + (∫ z,2*(P z*C z) ∂ρ) := integral_add (hPi.add hCi) (hPC.const_mul 2)
    _ = _ := by rw [integral_add hPi hCi, integral_const_mul,hPC0,mul_zero,add_zero]

end RieszChaos.ProofsB
