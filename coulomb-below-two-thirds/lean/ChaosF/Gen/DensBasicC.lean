module

public import ChaosF.Gen.DensBasicB

/-! # Density copies of Part D lemmas (`dns_`): `DensData` (or `BaseData` where the equation or the field clause is used) in place of `RepulsiveData`.

Bodies as in RepulsiveChaos; only the hypothesis type changes. -/

@[expose] public section

namespace ChaosF

section

open RepulsiveChaos
open MeasureTheory Set Filter Classical
open scoped ENNReal
open RepulsiveChaos.StepRest
open scoped ENNReal NNReal


theorem dns_speed_tail_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) (t : ℝ) (ht : t∈Icc 0 T) (R : ℝ) :
    let K := Cd*((∫ x : Pos, Real.exp (-cd*‖x‖))*
        ∫ v : Pos, Real.exp (-(cd/2)*‖v‖))
    let w := fun z : Phase => Real.exp (cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0))
    Integrable w (oneLaw f t) ∧
      (∫ z, w z ∂oneLaw f t) ≤ 1+K*Real.exp (-(cd/4)*R) := by
  intro K w
  let ψ := fun z : Phase => cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0)
  let ψ' := fun z : Phase => cd/2*‖z.2‖
  have hcd := hf.c_pos
  have htP := dns_stop_padded hf ht
  have hm := (dns_density_continuous hf htP).measurable
  have hnn := fun z => (hf.positive t htP z).le
  have hψm : Measurable ψ := measurable_const.mul
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd.norm) measurable_snd.norm measurable_const)
  have hψm' : Measurable ψ' := measurable_const.mul measurable_snd.norm
  have hψ (z : Phase) : ψ z≤0+cd/2*‖z.2‖ := by
    unfold ψ; split_ifs <;> nlinarith [norm_nonneg z.2]
  have hψ' (z : Phase) : ψ' z≤0+cd/2*‖z.2‖ := by simp [ψ']
  have hw : Integrable w (oneLaw f t) := oneLaw_integrable hm hnn (by simpa only [mul_comm] using dns_weight_integrable hf htP hψm hψ)
  have hw' : Integrable (fun z => Real.exp (ψ' z)) (oneLaw f t) :=
    oneLaw_integrable hm hnn (by simpa only [mul_comm] using dns_weight_integrable hf htP hψm' hψ')
  haveI := dns_oneLaw_finite hf htP
  have hpt (z : Phase) : w z≤1+Real.exp (-(cd/4)*R)*Real.exp (ψ' z) := by
    unfold w
    split_ifs with h
    · rw [← Real.exp_add]
      have hh : Real.exp (cd/4*‖z.2‖)≤Real.exp (-(cd/4)*R+ψ' z) := by
        apply Real.exp_le_exp.mpr
        unfold ψ'
        nlinarith
      linarith
    · simp [Real.exp_zero,(Real.exp_pos _).le,mul_nonneg]
  refine ⟨hw,?_⟩
  have hM := dns_weight_moment hf htP hψm' hψ'
  have hM' : (∫ z,Real.exp (ψ' z) ∂oneLaw f t)≤K := by
    rw [oneLaw_integral hm hnn]
    simpa [K,mul_comm] using hM
  have hμ : (∫ _z : Phase, (1:ℝ) ∂oneLaw f t)=1 := by
    have hprob := (dns_markLaw_facts hf t htP).1
    change IsProbabilityMeasure (oneLaw f t) at hprob
    letI := hprob
    simp
  calc
    _ ≤ ∫ z, 1+Real.exp (-(cd/4)*R)*Real.exp (ψ' z) ∂oneLaw f t :=
      integral_mono hw ((integrable_const _).add (hw'.const_mul _)) hpt
    _ = 1+Real.exp (-(cd/4)*R)*(∫ z,Real.exp (ψ' z) ∂oneLaw f t) := by
      rw [integral_add (integrable_const _) (hw'.const_mul _),integral_const_mul,hμ]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM' (Real.exp_pos (-(cd/4)*R)).le]

end

end ChaosF
