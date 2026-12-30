module

public import RieszChaos.ProofsB.Mid.MidN8Force

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- The exact exponent of the conditional force discrepancy after the
N^-1/3 split, including d=0. No rounding of the affine exponent. -/
theorem mid_N8_force_power {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (S : Finset (Fin N)) (Kin Kout : X→Pos)
    (hKi : Integrable Kin μ) (hKo : Measurable Kout)
    (d : ℝ) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hKin : ∫ x,‖Kin x‖ ∂μ≤C*((N:ℝ)^(-(1:ℝ)/3))^(1+d))
    (hKb : ∀ x,‖Kout x‖≤B)
    (hKr : ∫ x,‖Kout x-(∫ z,Kout z ∂μ)‖^2 ∂μ≤
      (C*((N:ℝ)^(-(1:ℝ)/3))^(-(1:ℝ)/2+d))^2) :
    ∫ Z : Fin N→X,‖(N:ℝ)⁻¹•(∑ k∈S,(Kin (Z k)-(∫ x,Kin x ∂μ))+
      ∑ k∈S,(Kout (Z k)-(∫ x,Kout x ∂μ)))‖ ∂(Measure.pi fun _ : Fin N=>μ)≤
      3*C*(N:ℝ)^(-(1+d)/3) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have H := mid_N8_force_split hN S Kin Kout hKi hKo (by positivity) hB (by positivity) hKin hKb hKr
  refine H.trans_eq ?_
  have h1 : ((N:ℝ)^(-(1:ℝ)/3))^(1+d)=(N:ℝ)^(-(1+d)/3) := by
    rw [←Real.rpow_mul hn.le]
    congr 1; ring
  have h2 : ((N:ℝ)^(-(1:ℝ)/3))^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ)=(N:ℝ)^(-(1+d)/3) := by
    rw [←Real.rpow_mul hn.le,Real.sqrt_eq_rpow,←Real.rpow_sub hn]
    congr 1; ring
  rw [h1,mul_div_assoc,h2]
  ring

end RieszChaos.ProofsB
