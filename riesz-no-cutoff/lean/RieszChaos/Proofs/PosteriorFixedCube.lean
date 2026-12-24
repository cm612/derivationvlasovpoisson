module
public import RieszChaos.Proofs.PosteriorMaskedDensity
public import RieszChaos.Proofs.PosteriorCubeVolume

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem fixed_cube_selected_bound {ell : ℕ} {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure Y) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (o : Euc ell) (d r : ℝ) (hrd : r≤d)
    (f : Euc ell → Y×Z → ℝ≥0∞) (g : Euc ell → Y → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (A : Set (Y×Z)) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (T τ : ℝ≥0∞)
    (hF : ∀ x∈cube o d, (∫⁻ yz, f x yz ∂μ.prod ν)=1)
    (hG : ∀ x∈cube o d, (∫⁻ y, g x y ∂μ)=1)
    (hFb : ∀ x∈cube o r, (∫⁻ yz in Aᶜ, f x yz ∂μ.prod ν)≤τ)
    (hGb : ∀ x∈cube o r, (∫⁻ y in Bᶜ, g x y ∂μ)≤τ)
    (hrow : ∀ y, densityAffinity (volume.restrict (cube o d))
        (fun x => marginalDensity ν (maskDensity f A) x y) (fun x => maskDensity g B x y) ≤
      T*(∫⁻ x in cube o d, marginalDensity ν (maskDensity f A) x y)^((1:ℝ)/2)*
        (∫⁻ x in cube o d, maskDensity g B x y)^((1:ℝ)/2)) :
    (∫⁻ x in cube o r, densityAffinity μ (marginalDensity ν f x) (g x)) ≤
      T*volume (cube o d)+2*τ^((1:ℝ)/2)*volume (cube o r) := by
  let F := marginalDensity ν (maskDensity f A)
  let Fb := marginalDensity ν (maskDensity f Aᶜ)
  let G := maskDensity g B
  let Gb := maskDensity g Bᶜ
  let D := cube o d
  let R := cube o r
  have hD := (cube_closed o d).measurableSet
  have hR := (cube_closed o r).measurableSet
  have hsub : R ⊆ D := fun x hx i => (hx i).trans hrd
  have hFm := marginalDensity_measurable ν _ (maskDensity_measurable f hf A hA)
  have hFbm := marginalDensity_measurable ν _ (maskDensity_measurable f hf Aᶜ hA.compl)
  have hGm := maskDensity_measurable g hg B hB
  have hGbm := maskDensity_measurable g hg Bᶜ hB.compl
  have hFadd (x : Euc ell) (y : Y) : F x y+Fb x y=marginalDensity ν f x y :=
    marginalDensity_mask_add ν f hf A hA x y
  have hGadd (x : Euc ell) (y : Y) : G x y+Gb x y=g x y := maskDensity_add g B x y
  have hMassF (x : Euc ell) (hx : x∈D) : (∫⁻ y, marginalDensity ν f x y ∂μ)=1 := by
    rw [marginalDensity_mass μ ν f hf x,hF x hx]
  have hMassFg : (∫⁻ x in D, ∫⁻ y, F x y ∂μ)≤volume D := by
    calc
      _ ≤ ∫⁻ x in D, 1 := by
        apply setLIntegral_mono' hD
        intro x hx
        exact (lintegral_mono (fun y => marginalDensity_mono ν _ _ (maskDensity_le f A) x y)).trans_eq (hMassF x hx)
      _ = _ := by simp
  have hMassGg : (∫⁻ x in D, ∫⁻ y, G x y ∂μ)≤volume D := by
    calc
      _ ≤ ∫⁻ x in D, 1 := by
        apply setLIntegral_mono' hD
        intro x hx
        exact (lintegral_mono (maskDensity_le g B x)).trans_eq (hG x hx)
      _ = _ := by simp
  have hMassFtotal : (∫⁻ x in R, ∫⁻ y, F x y+Fb x y ∂μ)≤volume R := by
    calc
      _ = ∫⁻ x in R, 1 := by
        apply setLIntegral_congr_fun hR
        intro x hx
        simp_rw [hFadd]
        exact hMassF x (hsub hx)
      _ = volume R := by simp
      _ ≤ _ := le_rfl
  have hMassGtotal : (∫⁻ x in R, ∫⁻ y, G x y+Gb x y ∂μ)≤volume R := by
    calc
      _ = ∫⁻ x in R, 1 := by
        apply setLIntegral_congr_fun hR
        intro x hx
        simp_rw [hGadd]
        exact hG x (hsub hx)
      _ = volume R := by simp
      _ ≤ _ := le_rfl
  have hMassFb : (∫⁻ x in R, ∫⁻ y, Fb x y ∂μ)≤τ*volume R := by
    calc
      _ ≤ ∫⁻ x in R, τ := by
        apply setLIntegral_mono' hR
        intro x hx
        dsimp [Fb]
        rw [marginalDensity_mass μ ν _ (maskDensity_measurable f hf Aᶜ hA.compl),maskDensity,lintegral_indicator hA.compl]
        exact hFb x hx
      _ = _ := by simp
  have hMassGb : (∫⁻ x in R, ∫⁻ y, Gb x y ∂μ)≤τ*volume R := by
    calc
      _ ≤ ∫⁻ x in R, τ := by
        apply setLIntegral_mono' hR
        intro x hx
        dsimp [Gb,maskDensity]
        rw [lintegral_indicator hB.compl]
        exact hGb x hx
      _ = _ := by simp
  have hgood := integrate_local_affinity (volume.restrict D) μ F G hFm hGm T (volume D) hrow hMassFg hMassGg
  have hdiscard := integrate_discard (volume.restrict R) μ F Fb G Gb hFm hFbm hGm hGbm (volume R) τ hMassFtotal hMassGtotal hMassFb hMassGb
  calc
    _ = ∫⁻ x in R, densityAffinity μ (fun y => F x y+Fb x y) (fun y => G x y+Gb x y) := by
      simp_rw [hFadd,hGadd]
      rfl
    _ ≤ _ := hdiscard
    _ ≤ _ := by
      gcongr
      exact (lintegral_mono_set hsub).trans hgood

end RieszChaos.Proofs
