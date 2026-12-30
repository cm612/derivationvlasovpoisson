module

public import RieszChaos.ProofsB.Mid.MidShellRow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Exact rate assembly for the two instantaneous physical derivative
parts. The geometry provides the sharp shell rows; multiplying by u
and ν⁻¹ gives u B^d and ν² B^(1+d), respectively. -/
theorem mid_derivative_row_assembly {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (G R1 R2 : X→ℝ) (hGm : Measurable G) (hG0 : ∀ z,0≤G z)
    (h1I : Integrable R1 μ) (h2I : Integrable R2 μ)
    {D C1 C2 J B d u ν : ℝ} (hD : 0≤D) (hC1 : 0≤C1) (hC2 : 0≤C2)
    (hJ : 0≤J) (hB : 0<B) (hu : 0≤u) (hν : 0<ν)
    (hdom : ∀ z,G z≤D*u*R1 z+D/ν*R2 z)
    (h1 : ∫ z,R1 z ∂μ≤C1*J*B^d)
    (h2 : ∫ z,R2 z ∂μ≤C2*J*ν^3*B^(1+d)) :
    Integrable G μ ∧ ∫ z,G z ∂μ≤D*max C1 C2*J*(u*B^d+ν^2*B^(1+d)) := by
  have hdomI : Integrable (fun z=>D*u*R1 z+D/ν*R2 z) μ := (h1I.const_mul _).add (h2I.const_mul _)
  have hGI : Integrable G μ := hdomI.mono' hGm.aestronglyMeasurable (ae_of_all _ fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (hG0 z)]; exact hdom z)
  refine ⟨hGI,?_⟩
  have H := integral_mono hGI hdomI hdom
  rw [integral_add (h1I.const_mul _) (h2I.const_mul _),integral_const_mul,integral_const_mul] at H
  have h1' : D*u*(∫ z,R1 z ∂μ)≤D*max C1 C2*J*(u*B^d) := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0≤D*u)).trans ?_
    calc D*u*(C1*J*B^d)=D*C1*J*(u*B^d) := by ring
      _ ≤ D*max C1 C2*J*(u*B^d) := by gcongr; exact le_max_left _ _
  have h2' : D/ν*(∫ z,R2 z ∂μ)≤D*max C1 C2*J*(ν^2*B^(1+d)) := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0≤D/ν)).trans ?_
    calc D/ν*(C2*J*ν^3*B^(1+d))=D*C2*J*(ν^2*B^(1+d)) := by field_simp
      _ ≤ D*max C1 C2*J*(ν^2*B^(1+d)) := by gcongr; exact le_max_right _ _
  exact H.trans ((add_le_add h1' h2').trans_eq (by ring))

end RieszChaos.ProofsB
