module

public import ChaosF.Section7.Proofs.SignedTubeWeightMean

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- A single-class replacement envelope built from the retained
placement weights. The pointwise estimate uses the tube-mass bound;
the mean uses only the one-source probability for each fixed receiver.
This keeps the geometric and probabilistic uses of the tube separate. -/
theorem signed_envelope_from_placement {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ι → Set Ω) (hS : ∀ i, MeasurableSet (S i))
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (N q W B h y u cap : ℝ) (hN : 0 ≤ N) (hq : 0 ≤ q) (hNq : N*q=1)
    (hW : ∑ i, π i ≤ W) (hW0 : 0 ≤ W) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hy : 0 < y) (hu : 0 < u) (hc : 0 ≤ cap)
    (hprob : ∀ i, μ.real (S i) ≤ h*y^2*u*min 1 (u^3))
    (hgeom : ∀ z, ∑ i∈Finset.univ.filter (fun i => z∈S i), π i ≤ W*(h*y^2*u*min 1 (u^3))+B) :
    let D := fun z => (min cap (q/(y*u)))*(∑ i∈Finset.univ.filter (fun i => z∈S i), π i)
    Measurable D ∧ (∀ z, 0 ≤ D z) ∧
      (∀ z, D z ≤ W*q*h*y*min 1 (u^3)+B*min cap (q/(y*u))) ∧
      N*(∫ z, D z^2 ∂μ) ≤ q*h*W*(W*h*y^2+B) := by
  let k := min cap (q/(y*u))
  let D := fun z => k*(∑ i∈Finset.univ.filter (fun i => z∈S i), π i)
  have hk : 0 ≤ k := le_min hc (by positivity)
  have hm (i) : Measurable ((S i).indicator (fun _ : Ω => π i)) := measurable_const.indicator (hS i)
  have he (z) : (∑ i∈Finset.univ.filter (fun i => z∈S i), π i) =
      ∑ i, (S i).indicator (fun _ : Ω => π i) z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : z∈S i <;> simp [h]
  have hDm : Measurable D := by
    unfold D
    simp_rw [he]
    exact (Finset.measurable_sum _ (fun i _ => hm i)).const_mul k
  have hD0 (z) : 0 ≤ D z := mul_nonneg hk (Finset.sum_nonneg fun i _ => hπ i)
  have hDsup (z) : D z ≤ (W*(h*y^2*u*min 1 (u^3))+B)*k := by
    rw [mul_comm _ k]
    exact mul_le_mul_of_nonneg_left (hgeom z) hk
  have hDmean : N*(∫ z, D z ∂μ) ≤ W*h*y*min 1 (u^3) :=
    signed_tube_weight_mean_scaled μ S hS π hπ N q W h y u cap hN hq hNq hW hW0 hh hy hu hc hprob
  exact ⟨hDm,hD0,signed_tube_envelope μ D hDm N W B q h y u cap hN hW0 hB hq hh hy hu hc
    hD0 hDsup hDmean⟩

end ChaosF.S7
