module

public import RieszChaos.ProofsB.Mid.MidDerivativeRowAssembly

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Two sharp row estimates for the normalized derivative weights:
the first spatial weight and the velocity-restricted force weight.
This separates geometric visit estimates from the physical derivative. -/
theorem mid_derivative_shell_rows {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (Y W : X→ℝ) (hYm : Measurable Y) (hWm : Measurable W) (hY0 : ∀ z,0≤Y z)
    {α B c ν d Cv Cp : ℝ} (hα : 1<α) (hα2 : α≤2)
    (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν) (hd : 0≤d) (hdα : d≤2-α)
    (hCv : 0≤Cv) (hCp : 0≤Cp)
    (hV : ∀ a : ℝ,0<a→μ.real {z | Y z≤a}≤Cv*a^3)
    (hP : ∀ a : ℝ,0<a→μ.real {z | Y z≤a ∧ W z≤2*ν}≤Cp*a^3*(2*ν)^3) :
    let R1 (z : X) := if c≤Y z ∧ Y z≤2*B then (Y z)^(-(1+α)) else 0
    let R2 (z : X) := if c≤Y z ∧ Y z≤2*B ∧ ν≤W z ∧ W z≤2*ν then (Y z)^(-α) else 0
    let J : ℝ := shellJ B (c/2)
    let C1 := Cv*(2:ℝ)^(1+α)*(2:ℝ)^(2-α)
    let C2 := Cp*(2:ℝ)^α*(2:ℝ)^(3-α)*8
    Integrable R1 μ ∧ Integrable R2 μ ∧
    (∫ z,R1 z ∂μ)≤C1*J*B^d ∧
    (∫ z,R2 z ∂μ)≤C2*J*ν^3*B^(1+d) := by
  intro R1 R2 J C1 C2
  have hB : 0<B := hc.trans_le hcB
  let E := {z : X | ν≤W z ∧ W z≤2*ν}
  have hE : MeasurableSet E := (measurableSet_le measurable_const hWm).inter (measurableSet_le hWm measurable_const)
  have hV1 (a : ℝ) (ha : 0<a) : μ.real ({z | Y z≤a}∩(univ : Set X))≤Cv*a^3 := by
    rw [inter_univ]; exact hV a ha
  have hV2 (a : ℝ) (ha : 0<a) : μ.real ({z | Y z≤a}∩E)≤(Cp*(2*ν)^3)*a^3 := by
    have hsub : {z | Y z≤a}∩E⊆{z : X | Y z≤a ∧ W z≤2*ν} := fun z hz=>⟨hz.1,hz.2.2⟩
    exact ((measureReal_mono hsub).trans (hP a ha)).trans_eq (by ring)
  have h1 := mid_shell_row_of_visit Y hYm hY0 (univ : Set X) MeasurableSet.univ
    hc hcB (p:=1+α) (by linarith) (by linarith) hCv hV1
  have h2 := mid_shell_row_of_visit Y hYm hY0 E hE
    hc hcB (p:=α) (by linarith) (by linarith) (by positivity) hV2
  simp only [indicator_univ] at h1
  have he : E.indicator (fun z=>if c≤Y z ∧ Y z≤2*B then (Y z)^(-α) else 0)=R2 := by
    funext z
    by_cases hy : c≤Y z ∧ Y z≤2*B <;> by_cases hw : ν≤W z ∧ W z≤2*ν <;>
      simp [E,R2,Set.indicator,hy,hw] <;> aesop
  rw [he] at h2
  have hpow1 : (2*B)^(3-(1+α))≤(2:ℝ)^(2-α)*B^d := by
    have he : 3-(1+α)=2-α := by ring
    rw [he,Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hB.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hB hB1 hdα) (by positivity)
  have hpow2 : (2*B)^(3-α)≤(2:ℝ)^(3-α)*B^(1+d) := by
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hB.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)) (by positivity)
  refine ⟨h1.1,h2.1,?_,?_⟩
  · have H := h1.2.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity : 0≤Cv*(2:ℝ)^(1+α)*J))
    exact H.trans_eq (by unfold C1; ring)
  · have H := h2.2.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity : 0≤Cp*(2*ν)^3*(2:ℝ)^α*J))
    exact H.trans_eq (by unfold C2; ring)

end RieszChaos.ProofsB
