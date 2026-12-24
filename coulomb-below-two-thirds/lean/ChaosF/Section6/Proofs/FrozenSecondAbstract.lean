module

public import ChaosF.Section6.Proofs.DyadicSecond
public import ChaosF.Section6.Proofs.DyadicRadii

@[expose] public section

namespace ChaosF.S6

open MeasureTheory

/-- Reduction of the frozen work estimate to single-radius bounds. Each
nonnegative shell bound has cap `D / z` and mean `E * z`; their correlations
are not assumed to vanish. -/
theorem frozen_second_of_shells {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Finset ℕ) (X : Ω → ℝ) (f : ℕ → Ω → ℝ) (z : ℕ → ℝ)
    (ε D E : ℝ) (hε : 0 < ε) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hX : Measurable X) (hf : ∀ j ∈ S, Measurable (f j))
    (hpos : ∀ j ∈ S, ∀ ω, 0 ≤ f j ω)
    (hz₁ : ∀ j ∈ S, ε*(2:ℝ)^j/2 ≤ z j) (hz₂ : ∀ j ∈ S, z j ≤ ε*(2:ℝ)^j)
    (hcap : ∀ j ∈ S, ∀ ω, f j ω ≤ D/z j)
    (hmean : ∀ j ∈ S, ∫ ω, f j ω ∂μ ≤ E*z j)
    (hdom : ∀ᵐ ω ∂μ, |X ω| ≤ ∑ j ∈ S, f j ω) :
    (∫ ω, (X ω)^2 ∂μ) ≤ 8*(S.card:ℝ)*(D*E) := by
  let A := E*ε
  let B := 2*D/ε
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hc (j : ℕ) (hj : j ∈ S) (ω : Ω) : f j ω ≤ B*(1/2:ℝ)^j := by
    have he : 0 < ε*(2:ℝ)^j/2 := by positivity
    refine (hcap j hj ω).trans ((div_le_div_of_nonneg_left hD he (hz₁ j hj)).trans_eq ?_)
    unfold B
    rw [one_div_pow]
    have hj₀ : (2:ℝ)^j ≠ 0 := by positivity
    field_simp [hε.ne',hj₀]
    <;> ring
  have hm (j : ℕ) (hj : j ∈ S) : ∫ ω, f j ω ∂μ ≤ A*(2:ℝ)^j :=
    (hmean j hj).trans ((mul_le_mul_of_nonneg_left (hz₂ j hj) hE).trans_eq (by unfold A; ring))
  have hsum : Integrable (fun ω => (∑ j ∈ S, f j ω)^2) μ := by
    have hM : Measurable (fun ω => (∑ j ∈ S, f j ω)^2) :=
      (Finset.measurable_sum _ hf).pow_const 2
    let K := ∑ j ∈ S, B*(1/2:ℝ)^j
    have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => by positivity)
    refine Integrable.mono' (integrable_const (K^2)) hM.aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun j hj => hpos j hj ω)
        (Finset.sum_le_sum fun j hj => hc j hj ω) _
  have hdom' : ∀ᵐ ω ∂μ, (X ω)^2 ≤ (∑ j ∈ S, f j ω)^2 := by
    filter_upwards [hdom] with ω hω
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hx : Integrable (fun ω => (X ω)^2) μ := by
    refine hsum.mono' (hX.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hdom'] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine (integral_mono_ae hx hsum hdom').trans ((dyadic_second_moment μ S f A B hA hB hf hpos hc hm).trans_eq ?_)
  dsimp [A,B]
  field_simp [hε.ne']
  <;> ring

end ChaosF.S6
