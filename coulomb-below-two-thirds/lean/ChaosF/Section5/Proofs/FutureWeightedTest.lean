module
public import ChaosF.Section5.Proofs.FutureTupleBudgetDom

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset
open scoped ENNReal

/-- Indicator and weighted disjoint tuple tests for any fixed family.
The indicator cost is bounded by the weighted expectation divided
by the omission threshold. -/
theorem future_weighted_test {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : Type} [Fintype ι] {N n d : ℕ} (hn : 1≤n) (hd : 1≤d)
    (support : ι→Finset (Fin N)) (hcard : ∀ p,(support p).card≤d)
    (F : ι→(Fin N→α)→ℝ) (M m s : ℝ) (hM : 0≤M) (hm : 0≤m) (hs : 0<s)
    (hFm : ∀ p,Measurable (F p)) (hFb : ∀ p z,0≤F p z ∧ F p z≤M)
    (hdep : ∀ p z z',(∀ i∈support p,z i=z' i) → F p z=F p z')
    (hmean : ∑ p,∫ z,F p z ∂Measure.pi (fun _ : Fin N=>μ)≤m) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi (fun _ : Fin N=>μ)) Gᶜ≤2*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ z∈G,FutureTupleBudget support (fun p=>F p z) m n d ∧
        FutureTupleBudget support (fun p=>if s<F p z then 1 else 0) (m/s) n d := by
  let μN := Measure.pi (fun _ : Fin N=>μ)
  let flag := fun p z=>if s<F p z then (1:ℝ) else 0
  have hfM (p : ι) : Measurable (flag p) :=
    Measurable.ite (measurableSet_lt measurable_const (hFm p)) measurable_const measurable_const
  have hfb (p : ι) (z : Fin N→α) : 0≤flag p z ∧ flag p z≤1 := by unfold flag; split <;> norm_num
  have hfd (p : ι) (z z' : Fin N→α) (h : ∀ i∈support p,z i=z' i) : flag p z=flag p z' := by unfold flag; rw [hdep p z z' h]
  have hInt (p : ι) : Integrable (F p) μN := visit_integrable_bounded μN _ (hFm p) M (hFb p)
  have hfInt (p : ι) : Integrable (flag p) μN := visit_integrable_bounded μN _ (hfM p) 1 (hfb p)
  have hfmean : ∑ p,∫ z,flag p z ∂μN≤m/s := by
    have h (p : ι) : ∫ z,flag p z ∂μN≤∫ z,F p z/s ∂μN := by
      apply integral_mono (hfInt p) ((hInt p).div_const _)
      intro z
      unfold flag
      split
      · rename_i h; exact (le_div_iff₀ hs).2 (by linarith)
      · exact div_nonneg (hFb p z).1 hs.le
    calc
      _ ≤ ∑ p,∫ z,F p z/s ∂μN := sum_le_sum fun p _=>h p
      _ = (∑ p,∫ z,F p z ∂μN)/s := by simp_rw [integral_div]; rw [sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right hmean hs.le
  obtain ⟨G,hGm,hGp,hGV⟩ := RepulsiveChaos.disjoint_tuple_test μ hd hn support hcard F hFm (fun p z=>(hFb p z).1) hInt hdep
  obtain ⟨H,hHm,hHp,hHF⟩ := RepulsiveChaos.disjoint_tuple_test μ hd hn support hcard flag hfM (fun p z=>(hfb p z).1) hfInt hfd
  refine ⟨G∩H,hGm.inter hHm,?_,?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGp hHp).trans_eq (by rw [two_mul]))
  · intro z hz
    constructor
    · intro w hw J hJ hI
      exact (hGV z hz.1 w hw J hJ hI).trans (by
        have h := mul_le_mul_of_nonneg_left hmean (show 0≤2*Real.exp 1 by positivity)
        linarith only [h])
    · intro w hw J hJ hI
      exact (hHF z hz.2 w hw J hJ hI).trans (by
        have h := mul_le_mul_of_nonneg_left hfmean (show 0≤2*Real.exp 1 by positivity)
        linarith only [h])
end ChaosF.Proofs
