module
public import RieszChaos.Proofs.PosteriorIntegratedAffinity

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

noncomputable def maskDensity {X Y : Type*} (f : X → Y → ℝ≥0∞) (A : Set Y) :
    X → Y → ℝ≥0∞ := fun x => A.indicator (f x)

theorem maskDensity_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) (A : Set Y) (hA : MeasurableSet A) :
    Measurable (Function.uncurry (maskDensity f A)) := by
  have he : Function.uncurry (maskDensity f A) = (Prod.snd ⁻¹' A).indicator (Function.uncurry f) := by
    classical
    funext p
    simp [maskDensity,Function.uncurry,indicator]
  rw [he]
  exact hf.indicator (measurable_snd hA)

theorem maskDensity_add {X Y : Type*} (f : X → Y → ℝ≥0∞) (A : Set Y) (x : X) (y : Y) :
    maskDensity f A x y+maskDensity f Aᶜ x y=f x y := by
  classical
  by_cases h : y∈A <;> simp [maskDensity,h]

theorem maskDensity_le {X Y : Type*} (f : X → Y → ℝ≥0∞) (A : Set Y) (x : X) (y : Y) :
    maskDensity f A x y≤f x y := by
  classical
  by_cases h : y∈A <;> simp [maskDensity,h]

noncomputable def marginalDensity {X Y Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (f : X → Y×Z → ℝ≥0∞) (x : X) (y : Y) : ℝ≥0∞ :=
  ∫⁻ z, f x (y,z) ∂ν

theorem marginalDensity_measurable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Z) [SFinite ν] (f : X → Y×Z → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (marginalDensity ν f)) := by
  have h : Measurable (fun p : (X×Y)×Z => f p.1.1 (p.1.2,p.2)) :=
    hf.comp (by fun_prop : Measurable (fun p : (X×Y)×Z => (p.1.1,(p.1.2,p.2))))
  exact h.lintegral_prod_right'

theorem marginalDensity_mask_add {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Z) (f : X → Y×Z → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (A : Set (Y×Z)) (hA : MeasurableSet A) (x : X) (y : Y) :
    marginalDensity ν (maskDensity f A) x y + marginalDensity ν (maskDensity f Aᶜ) x y =
      marginalDensity ν f x y := by
  unfold marginalDensity
  have hm : Measurable (fun z => maskDensity f A x (y,z)) :=
    (maskDensity_measurable f hf A hA).comp (by fun_prop : Measurable (fun z : Z => (x,(y,z))))
  rw [←lintegral_add_left hm]
  apply lintegral_congr
  intro z
  exact maskDensity_add f A x (y,z)

theorem marginalDensity_mass {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (f : X → Y×Z → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) (x : X) :
    (∫⁻ y, marginalDensity ν f x y ∂μ) = ∫⁻ yz, f x yz ∂μ.prod ν := by
  unfold marginalDensity
  have hm : Measurable (fun yz => f x yz) := hf.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod _ hm.aemeasurable).symm

theorem marginalDensity_mono {X Y Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (f g : X → Y×Z → ℝ≥0∞) (h : ∀ x yz, f x yz≤g x yz) (x : X) (y : Y) :
    marginalDensity ν f x y≤marginalDensity ν g x y := lintegral_mono (fun z => h x (y,z))

end RieszChaos.Proofs
