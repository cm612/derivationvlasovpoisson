module
public import RieszChaos.Proofs.PosteriorDiscard

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

theorem integrate_local_affinity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f g : X → Y → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g)) (T M : ℝ≥0∞)
    (hrow : ∀ y, densityAffinity μ (fun x => f x y) (fun x => g x y) ≤
      T*(∫⁻ x, f x y ∂μ)^((1:ℝ)/2)*(∫⁻ x, g x y ∂μ)^((1:ℝ)/2))
    (hF : (∫⁻ x, ∫⁻ y, f x y ∂ν ∂μ)≤M)
    (hG : (∫⁻ x, ∫⁻ y, g x y ∂ν ∂μ)≤M) :
    (∫⁻ x, densityAffinity ν (f x) (g x) ∂μ) ≤ T*M := by
  let F := fun y => ∫⁻ x, f x y ∂μ
  let G := fun y => ∫⁻ x, g x y ∂μ
  have hFm : Measurable F := hf.lintegral_prod_left'
  have hGm : Measurable G := hg.lintegral_prod_left'
  have hμ : (∫⁻ y,F y ∂ν)≤M := by
    dsimp [F]; rw [←lintegral_lintegral_swap hf.aemeasurable]; exact hF
  have hν : (∫⁻ y,G y ∂ν)≤M := by
    dsimp [G]; rw [←lintegral_lintegral_swap hg.aemeasurable]; exact hG
  have hfg : Measurable (Function.uncurry fun x y => f x y^((1:ℝ)/2)*g x y^((1:ℝ)/2)) :=
    (hf.pow_const _).mul (hg.pow_const _)
  have hC : densityAffinity ν F G ≤ M := by
    refine (densityAffinity_cauchy ν F G hFm hGm).trans ?_
    calc
      _ ≤ M^((1:ℝ)/2)*M^((1:ℝ)/2) := by gcongr
      _ = _ := by rw [←ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]; norm_num
  calc
    _ = ∫⁻ y, densityAffinity μ (fun x => f x y) (fun x => g x y) ∂ν := by
      unfold densityAffinity
      exact lintegral_lintegral_swap hfg.aemeasurable
    _ ≤ ∫⁻ y, T*(F y^((1:ℝ)/2)*G y^((1:ℝ)/2)) ∂ν := by
      apply lintegral_mono
      intro y
      change densityAffinity μ (fun x => f x y) (fun x => g x y) ≤ T*(F y^((1:ℝ)/2)*G y^((1:ℝ)/2))
      rw [←mul_assoc]
      exact hrow y
    _ = T*densityAffinity ν F G := by
      rw [densityAffinity,lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := by gcongr

theorem integrate_discard {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f f' g g' : X → Y → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hf' : Measurable (Function.uncurry f'))
    (hg : Measurable (Function.uncurry g)) (hg' : Measurable (Function.uncurry g'))
    (M τ : ℝ≥0∞)
    (hF : (∫⁻ x, ∫⁻ y, f x y+f' x y ∂ν ∂μ)≤M)
    (hG : (∫⁻ x, ∫⁻ y, g x y+g' x y ∂ν ∂μ)≤M)
    (hF' : (∫⁻ x, ∫⁻ y, f' x y ∂ν ∂μ)≤τ*M)
    (hG' : (∫⁻ x, ∫⁻ y, g' x y ∂ν ∂μ)≤τ*M) :
    (∫⁻ x, densityAffinity ν (fun y => f x y+f' x y) (fun y => g x y+g' x y) ∂μ) ≤
      (∫⁻ x, densityAffinity ν (f x) (g x) ∂μ)+2*τ^((1:ℝ)/2)*M := by
  have hfg : Measurable (Function.uncurry fun x y => (f x y+f' x y)^((1:ℝ)/2)*(g x y+g' x y)^((1:ℝ)/2)) :=
    ((hf.add hf').pow_const _).mul ((hg.add hg').pow_const _)
  have hfg' : Measurable (Function.uncurry fun x y => f x y^((1:ℝ)/2)*g x y^((1:ℝ)/2)) :=
    (hf.pow_const _).mul (hg.pow_const _)
  unfold densityAffinity
  have he := lintegral_prod (μ := μ) (ν := ν) _ hfg.aemeasurable
  have he' := lintegral_prod (μ := μ) (ν := ν) _ hfg'.aemeasurable
  simp only [Function.uncurry] at he he'
  dsimp only
  rw [←he,←he']
  have h1 : (∫⁻ p, f p.1 p.2+f' p.1 p.2 ∂μ.prod ν)≤M := by
    have h := lintegral_prod (μ := μ) (ν := ν) _ (hf.add hf').aemeasurable
    simp only [Function.uncurry,Pi.add_apply] at h
    rw [h]; exact hF
  have h2 : (∫⁻ p, g p.1 p.2+g' p.1 p.2 ∂μ.prod ν)≤M := by
    have h := lintegral_prod (μ := μ) (ν := ν) _ (hg.add hg').aemeasurable
    simp only [Function.uncurry,Pi.add_apply] at h
    rw [h]; exact hG
  have h3 : (∫⁻ p, f' p.1 p.2 ∂μ.prod ν)≤τ*M := by
    have h := lintegral_prod (μ := μ) (ν := ν) _ hf'.aemeasurable
    simp only [Function.uncurry,Pi.add_apply] at h
    rw [h]; exact hF'
  have h4 : (∫⁻ p, g' p.1 p.2 ∂μ.prod ν)≤τ*M := by
    have h := lintegral_prod (μ := μ) (ν := ν) _ hg'.aemeasurable
    simp only [Function.uncurry,Pi.add_apply] at h
    rw [h]; exact hG'
  exact densityAffinity_discard (μ.prod ν) (Function.uncurry f) (Function.uncurry f')
    (Function.uncurry g) (Function.uncurry g') hf hf' hg hg' M τ h1 h2 h3 h4

end RieszChaos.Proofs
