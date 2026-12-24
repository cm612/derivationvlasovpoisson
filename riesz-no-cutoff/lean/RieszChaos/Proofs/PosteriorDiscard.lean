module
public import RieszChaos.Proofs.PosteriorLocalAffinity

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

noncomputable def densityAffinity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, f x^((1:ℝ)/2)*g x^((1:ℝ)/2) ∂μ

theorem densityAffinity_cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    densityAffinity μ f g ≤ (∫⁻ x, f x ∂μ)^((1:ℝ)/2)*(∫⁻ x, g x ∂μ)^((1:ℝ)/2) := by
  simpa [densityAffinity] using density_test_bound μ f g (fun _ => 0) hf hg measurable_const

theorem densityAffinity_discard {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f f' g g' : X → ℝ≥0∞) (hf : Measurable f) (hf' : Measurable f')
    (hg : Measurable g) (hg' : Measurable g')
    (M τ : ℝ≥0∞)
    (hF : (∫⁻ x, f x+f' x ∂μ)≤M) (hG : (∫⁻ x, g x+g' x ∂μ)≤M)
    (hF' : (∫⁻ x, f' x ∂μ)≤τ*M) (hG' : (∫⁻ x, g' x ∂μ)≤τ*M) :
    densityAffinity μ (fun x => f x+f' x) (fun x => g x+g' x) ≤
      densityAffinity μ f g + 2*τ^((1:ℝ)/2)*M := by
  have hmon (x : X) :
      (f x+f' x)^((1:ℝ)/2)*(g x+g' x)^((1:ℝ)/2) ≤
      f x^((1:ℝ)/2)*g x^((1:ℝ)/2) +
      f x^((1:ℝ)/2)*g' x^((1:ℝ)/2) +
      f' x^((1:ℝ)/2)*(g x+g' x)^((1:ℝ)/2) := by
    calc
      _ ≤ (f x^((1:ℝ)/2)+f' x^((1:ℝ)/2))*(g x+g' x)^((1:ℝ)/2) := by
        gcongr; exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ = _ + _ := add_mul _ _ _
      _ ≤ f x^((1:ℝ)/2)*(g x^((1:ℝ)/2)+g' x^((1:ℝ)/2))+
        f' x^((1:ℝ)/2)*(g x+g' x)^((1:ℝ)/2) := by
        gcongr; exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ = _ := by rw [mul_add]
  have hfM : (∫⁻ x, f x ∂μ)≤M := (lintegral_mono (fun x => le_add_right le_rfl)).trans hF
  have hM : M^((1:ℝ)/2)*(τ*M)^((1:ℝ)/2)=τ^((1:ℝ)/2)*M := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)/2),
      show M^((1:ℝ)/2)*(τ^((1:ℝ)/2)*M^((1:ℝ)/2)) =
        τ^((1:ℝ)/2)*(M^((1:ℝ)/2)*M^((1:ℝ)/2)) by ac_rfl,
      ←ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]
    norm_num
  have h1 : densityAffinity μ f g'≤τ^((1:ℝ)/2)*M := (densityAffinity_cauchy μ f g' hf hg').trans
    (by rw [←hM]; gcongr)
  have h2 : densityAffinity μ f' (fun x => g x+g' x)≤τ^((1:ℝ)/2)*M :=
    (densityAffinity_cauchy μ f' _ hf' (hg.add hg')).trans (by rw [←hM,mul_comm]; gcongr; exact hG)
  calc
    _ ≤ ∫⁻ x, f x^((1:ℝ)/2)*g x^((1:ℝ)/2) +
      f x^((1:ℝ)/2)*g' x^((1:ℝ)/2) + f' x^((1:ℝ)/2)*(g x+g' x)^((1:ℝ)/2) ∂μ :=
      lintegral_mono hmon
    _ = densityAffinity μ f g + densityAffinity μ f g' + densityAffinity μ f' (fun x => g x+g' x) := by
      rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop)]
      rfl
    _ ≤ densityAffinity μ f g + τ^((1:ℝ)/2)*M + τ^((1:ℝ)/2)*M := by gcongr
    _ = _ := by rw [add_assoc,←two_mul,←mul_assoc]

end RieszChaos.Proofs
