module

public import ChaosF.Section7.Proofs.SignedTubeEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The actual weighted one-source mean on a dyadic tube test. The
receiver labels are fixed, and the probability is integrated in the
source mark only. -/
theorem signed_tube_weight_mean {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ι → Set Ω)
    (hS : ∀ i, MeasurableSet (S i))
    (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (W v k : ℝ)
    (hW : ∑ i, π i ≤ W) (hv : 0 ≤ v) (hk : 0 ≤ k)
    (hprob : ∀ i, μ.real (S i) ≤ v) :
    (∫ z, k*(∑ i ∈ Finset.univ.filter (fun i => z∈S i), π i) ∂μ) ≤ k*(W*v) := by
  let F := fun i => (S i).indicator (fun _ : Ω => π i)
  have hFi (i : ι) : Integrable (F i) μ := (integrable_const _).indicator (hS i)
  have he (z : Ω) : (∑ i ∈ Finset.univ.filter (fun i => z∈S i), π i) = ∑ i, F i z := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : z∈S i <;> simp [F,h]
  simp_rw [he]
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [integral_finsetSum Finset.univ (fun i _ => hFi i)]
  calc
    _ = ∑ i, π i * μ.real (S i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold F
      rw [integral_indicator (hS i),setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i, π i*v := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hprob i) (hπ i)
    _ = _ * v := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hW hv

/-- With (Nq=1), the source mean pays exactly the same spatial and
speed powers as in the single-class tube estimate. -/
theorem signed_tube_weight_mean_scaled {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ι → Set Ω)
    (hS : ∀ i, MeasurableSet (S i)) (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (N q W h y u cap : ℝ) (hN : 0 ≤ N) (hq : 0 ≤ q) (hNq : N*q=1)
    (hW : ∑ i, π i ≤ W) (hW0 : 0 ≤ W) (hh : 0 ≤ h) (hy : 0 < y) (hu : 0 < u) (hc : 0 ≤ cap)
    (hprob : ∀ i, μ.real (S i) ≤ h*y^2*u*min 1 (u^3)) :
    N*(∫ z, (min cap (q/(y*u)))*(∑ i ∈ Finset.univ.filter (fun i => z∈S i), π i) ∂μ) ≤
      W*h*y*min 1 (u^3) := by
  let v := h*y^2*u*min 1 (u^3)
  let k := min cap (q/(y*u))
  have ha : 0 ≤ min 1 (u^3) := le_min zero_le_one (by positivity)
  have hv : 0 ≤ v := by unfold v; positivity
  have hk : 0 ≤ k := le_min hc (by positivity)
  have hku : k ≤ q/(y*u) := min_le_right _ _
  calc
    _ ≤ N*(k*(W*v)) := mul_le_mul_of_nonneg_left (signed_tube_weight_mean μ S hS π hπ W v k hW hv hk hprob) hN
    _ ≤ N*((q/(y*u))*(W*v)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hku (mul_nonneg hW0 hv)) hN
    _ = (N*q)*(W*h*y*min 1 (u^3)) := by unfold v; field_simp [hy.ne',hu.ne']
    _ = _ := by rw [hNq,one_mul]

end ChaosF.S7
