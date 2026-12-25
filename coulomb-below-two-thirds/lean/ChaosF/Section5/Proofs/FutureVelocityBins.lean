module
public import ChaosF.Section5.Proofs.FutureOneWitness

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Finset

/-- Dyadic bins of the relative-speed parameter starting at d/h. The
adaptive distribution of marks among bins requires only the sum of
their conditional upper bounds. -/
theorem future_velocity_bins {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (b U M : ℝ) (hb : 0<b) (hU : b≤U) (hM : 0≤M) (K : ℕ) (hK : U/b<(2:ℝ)^K)
    (v F : α→ℝ) (hv : ∀ z,b≤v z) (hFm : Measurable F) (hvm : Measurable v)
    (hFb : ∀ z,0≤F z ∧ F z≤M) (hF0 : ∀ z,U<v z → F z=0)
    (C : ℝ) (hC : 0≤C)
    (hbin : ∀ k∈range K, (∫ z, if b*(2:ℝ)^k≤v z ∧ v z≤2*(b*(2:ℝ)^k) then F z else 0 ∂μ)≤C) :
    (∫ z,F z ∂μ)≤(K:ℝ)*C := by
  let G := fun k z=>if b*(2:ℝ)^k≤v z ∧ v z≤2*(b*(2:ℝ)^k) then F z else 0
  have hGm (k : ℕ) : Measurable (G k) :=
    Measurable.ite ((measurableSet_le measurable_const hvm).inter (measurableSet_le hvm measurable_const)) hFm measurable_const
  have hGb (k : ℕ) (z : α) : 0≤G k z ∧ G k z≤M := by
    unfold G; split
    · exact hFb z
    · exact ⟨le_rfl,hM⟩
  have hGi (k : ℕ) : Integrable (G k) μ := visit_integrable_bounded μ _ (hGm k) M (hGb k)
  have hcover (z : α) : F z≤∑ k∈range K,G k z := by
    by_cases h : v z≤U
    · have hvb : 1≤v z/b := (le_div_iff₀ hb).mpr (by simpa using hv z)
      obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hvb (by norm_num : (1:ℝ)<2)
      have hk : k<K := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
        (hlo.trans_lt ((div_le_div_of_nonneg_right h hb.le).trans_lt hK))
      have h₁ : b*(2:ℝ)^k≤v z := by
        have hh := (le_div_iff₀ hb).mp hlo
        simpa [mul_comm] using hh
      have h₂ : v z≤2*(b*(2:ℝ)^k) := by
        have hh := (div_lt_iff₀ hb).mp hhi
        rw [pow_succ] at hh
        nlinarith only [hh]
      have hEq : G k z=F z := if_pos ⟨h₁,h₂⟩
      rw [← hEq]
      exact single_le_sum (fun k _=>(hGb k z).1) (mem_range.mpr hk)
    · rw [hF0 z (lt_of_not_ge h)]
      exact sum_nonneg fun k _=>(hGb k z).1
  have hI := integral_mono (visit_integrable_bounded μ F hFm M hFb) (integrable_finsetSum _ (fun k _=>hGi k)) hcover
  rw [integral_finsetSum _ (fun k _=>hGi k)] at hI
  exact hI.trans ((sum_le_sum fun k hk=>hbin k hk).trans_eq (by simp))
end ChaosF.Proofs
