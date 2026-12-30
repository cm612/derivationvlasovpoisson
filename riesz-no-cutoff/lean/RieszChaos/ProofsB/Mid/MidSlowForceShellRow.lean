module
public import RieszChaos.ProofsB.Mid.MidPhysicalShellRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Unlike the derivative cutoff transition, the discarded slow
force includes the entire velocity ball (no lower speed condition).
Its physical row still costs ν³. -/
theorem mid_slow_force_shell_row {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (Y W : X→ℝ) (hYm : Measurable Y) (hWm : Measurable W) (hY0 : ∀ z,0≤Y z)
    {α B c ν d Cp : ℝ} (hα : 1<α) (hα2 : α≤2)
    (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν) (hd : 0≤d) (hdα : d≤2-α)
    (hCp : 0≤Cp)
    (hP : ∀ a : ℝ,0<a→μ.real {z | Y z≤a ∧ W z≤2*ν}≤Cp*a^3*(2*ν)^3) :
    let R (z : X) := if c≤Y z ∧ Y z≤2*B ∧ W z≤2*ν then (Y z)^(-α) else 0
    let J : ℝ := shellJ B (c/2)
    let C := Cp*(2:ℝ)^α*(2:ℝ)^(3-α)*8
    Integrable R μ ∧ (∫ z,R z ∂μ)≤C*J*ν^3*B^(1+d) := by
  intro R J C
  have hB : 0<B := hc.trans_le hcB
  let E := {z : X | W z≤2*ν}
  have hE : MeasurableSet E := measurableSet_le hWm measurable_const
  have hV (a : ℝ) (ha : 0<a) : μ.real ({z | Y z≤a}∩E)≤(Cp*(2*ν)^3)*a^3 :=
    (hP a ha).trans_eq (by ring)
  have H := mid_shell_row_of_visit Y hYm hY0 E hE hc hcB (p:=α) (by linarith) (by linarith) (by positivity) hV
  have he : E.indicator (fun z=>if c≤Y z ∧ Y z≤2*B then (Y z)^(-α) else 0)=R := by
    funext z
    by_cases hy : c≤Y z ∧ Y z≤2*B <;> by_cases hw : W z≤2*ν <;>
      simp [E,R,Set.indicator,hy,hw] <;> aesop
  rw [he] at H
  have hp : (2*B)^(3-α)≤(2:ℝ)^(3-α)*B^(1+d) := by
    rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hB.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)) (by positivity)
  exact ⟨H.1,(H.2.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0≤Cp*(2*ν)^3*(2:ℝ)^α*J))).trans_eq (by unfold C; ring)⟩
end RieszChaos.ProofsB
