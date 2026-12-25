module
public import ChaosF.Section7.Proofs.SignedNearMeanCorrection

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Separate the physical error into the uniform centred far row,
the total true-law bias, the omitted repeated-source means, and the
two clipping and boxing corrections. -/
theorem signed_physical_impulse_error {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Q : Set Phase) (hQ : MeasurableSet Q) (p : ℝ) (hp : 0 < p)
    (Z : Fin N → Phase) (i : Fin N) (X F : Phase → Phase) (F₀ : Phase)
    (hXm : Measurable X) (hX : Integrable X μ) (hX₂ : Integrable (fun z => ‖X z‖^2) μ)
    (hF : Integrable F μ) (m : ℕ) :
    let n := ((Finset.univ.erase i).card:ℝ)
    let M := ∫ z, X z ∂μ
    let M' := ∫ z, rproj p (Q.indicator X z) ∂μ
    let β := (∑ j∈Finset.univ.erase i, F (Z j))-F₀+n • M
    (N:ℝ)*‖M'-M‖+(m:ℝ)*‖M‖+‖β‖ ≤
      (N:ℝ)*((∫ z, ‖X z‖^2 ∂μ)/p+p*μ.real Qᶜ)+(m:ℝ)*‖M‖+
      ‖∑ j∈Finset.univ.erase i, (F (Z j)-∫ z, F z ∂μ)‖+
      ‖n • (∫ z, (X z+F z) ∂μ)-F₀‖ := by
  classical
  dsimp only
  let n := ((Finset.univ.erase i).card:ℝ)
  let M := ∫ z, X z ∂μ
  let Fm := ∫ z, F z ∂μ
  have he : (∑ j∈Finset.univ.erase i, F (Z j))-F₀+n • M =
      (∑ j∈Finset.univ.erase i, (F (Z j)-Fm))+
        (n • (∫ z, (X z+F z) ∂μ)-F₀) := by
    rw [integral_add hX hF]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,smul_add,Fm,M,n,Nat.cast_smul_eq_nsmul]
    abel
  rw [he]
  have hm := signed_near_mean_correction μ Q hQ X hXm hX hX₂ p hp
  have hh := norm_add_le (∑ j∈Finset.univ.erase i, (F (Z j)-Fm)) (n • (∫ z, (X z+F z) ∂μ)-F₀)
  dsimp only [n,Fm] at hh
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

end ChaosF.S7
