module
public import RepulsiveChaos.Fast.Metric.Mass
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

/-- The sharp two-cluster estimate can be proved without a product measure:
use the distances from the mean to the two half-lines, clipped at zero. -/
theorem variance_two_cluster {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : MemLp f 2 ν) {K₁ K₂ : Set Ω} (hK₁ : MeasurableSet K₁)
    (hK₂ : MeasurableSet K₂) {α β : ℝ} (hαβ : β ≤ α) (h₁ : ∀ ω ∈ K₁, α ≤ f ω)
    (h₂ : ∀ ω ∈ K₂, f ω ≤ β) :
    ν.real K₁ * ν.real K₂ * (α-β)^2 ≤ ∫ ω, (f ω-∫ ω', f ω' ∂ν)^2 ∂ν := by
  let m := ∫ ω, f ω ∂ν
  let p := ν.real K₁
  let q := ν.real K₂
  let A := max 0 (α-m)
  let B := max 0 (m-β)
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : 0 ≤ q := measureReal_nonneg
  have hA : 0 ≤ A := le_max_left _ _
  have hB : 0 ≤ B := le_max_left _ _
  have hsum : α-β ≤ A+B := by unfold A B; linarith [le_max_right (0:ℝ) (α-m),le_max_right (0:ℝ) (m-β)]
  have hi : Integrable (fun ω => (f ω-m)^2) ν := (hf.sub (memLp_const m)).integrable_sq
  by_cases he : α=β
  · rw [he,sub_self,zero_pow (by norm_num),mul_zero]
    exact integral_nonneg fun ω => sq_nonneg _
  have hlt : β < α := lt_of_le_of_ne hαβ (Ne.symm he)
  have hdis : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun ω hω₁ hω₂ =>
    (not_le_of_gt hlt) ((h₁ ω hω₁).trans (h₂ ω hω₂))
  have hpq : p+q ≤ 1 := by
    unfold p q
    rw [← measureReal_union hdis hK₂]
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  have hpoint (ω : Ω) :
      K₁.indicator (fun _ => A^2) ω + K₂.indicator (fun _ => B^2) ω ≤ (f ω-m)^2 := by
    by_cases hω₁ : ω ∈ K₁
    · have hω₂ : ω ∉ K₂ := fun h => Set.disjoint_left.mp hdis hω₁ h
      rw [Set.indicator_of_mem hω₁,Set.indicator_of_notMem hω₂,add_zero]
      unfold A
      by_cases ha : 0 ≤ α-m
      · rw [max_eq_right ha]
        apply pow_le_pow_left₀ ha
        linarith [h₁ ω hω₁]
      · rw [max_eq_left (le_of_not_ge ha),zero_pow (by norm_num)]
        positivity
    · rw [Set.indicator_of_notMem hω₁,zero_add]
      by_cases hω₂ : ω ∈ K₂
      · rw [Set.indicator_of_mem hω₂]
        unfold B
        by_cases hb : 0 ≤ m-β
        · rw [max_eq_right hb]
          have hle : m-β ≤ m-f ω := by linarith [h₂ ω hω₂]
          calc
            _ ≤ (m-f ω)^2 := pow_le_pow_left₀ hb hle 2
            _ = _ := by ring
        · rw [max_eq_left (le_of_not_ge hb),zero_pow (by norm_num)]
          positivity
      · rw [Set.indicator_of_notMem hω₂]
        positivity
  have hi1 : Integrable (K₁.indicator (fun _ : Ω => A^2)) ν := (integrable_const _).indicator hK₁
  have hi2 : Integrable (K₂.indicator (fun _ : Ω => B^2)) ν := (integrable_const _).indicator hK₂
  have h := integral_mono (hi1.add hi2) hi hpoint
  change _ ≤ ∫ ω, (f ω-m)^2 ∂ν at h
  have he' : (∫ ω, K₁.indicator (fun _ => A^2) ω+K₂.indicator (fun _ => B^2) ω ∂ν) =
      p*A^2+q*B^2 := by
    rw [integral_add hi1 hi2,integral_indicator_const _ hK₁,integral_indicator_const _ hK₂]
    rfl
  change (∫ ω, K₁.indicator (fun _ => A^2) ω+K₂.indicator (fun _ => B^2) ω ∂ν) ≤ _ at h
  rw [he'] at h
  change p*q*(α-β)^2 ≤ ∫ ω, (f ω-m)^2 ∂ν
  calc
    _ ≤ p*q*(A+B)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hαβ) hsum 2) (mul_nonneg hp hq)
    _ ≤ (p+q)*(p*A^2+q*B^2) := by nlinarith [sq_nonneg (p*A-q*B)]
    _ ≤ p*A^2+q*B^2 := by simpa using mul_le_mul_of_nonneg_right hpq (by positivity : 0 ≤ p*A^2+q*B^2)
    _ ≤ _ := h

end RepulsiveChaos
