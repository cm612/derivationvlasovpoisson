module
public import ThermalChaos.Infra.Torus.SplitSmooth
public import ThermalChaos.Infra.Torus.Unfold

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set
open scoped Topology ENNReal

noncomputable def geConv (F φ : Pos → ℝ) : Pos → ℝ :=
  MeasureTheory.convolution F φ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem ge_smooth_eq_conv (g : Geometry) (a : ℝ) : smoothGreen g a = geConv (green g) (nu a) := by
  funext x
  let H := fun y => green g y * nu a (x-y)
  have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
    (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
  have hE : MeasurableEmbedding (fun y : Pos => x-y) :=
    (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
  have hh := hmp.integral_comp hE H
  change (∫ y, green g (x-y)*nu a (x-(x-y))) = ∫ y, green g y*nu a (x-y) at hh
  simpa [smoothGreen,geConv,MeasureTheory.convolution,sub_sub_cancel] using hh

theorem ge_conv_directional {F φ : Pos → ℝ} (hF : LocallyIntegrable F volume)
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (u x : Pos) :
    fderiv ℝ (geConv F φ) x u = geConv F (fun y => fderiv ℝ φ y u) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hc.hasFDerivAt_convolution_right L hF hφ x
  have hI := (hc.fderiv ℝ).convolutionExists_right (L.precompR Pos) hF
    (hφ.continuous_fderiv (by norm_num)) x
  change Integrable (fun y => (L.precompR Pos) (F y) (fderiv ℝ φ (x-y))) at hI
  rw [geConv,h.fderiv]
  change ((∫ y, (L.precompR Pos) (F y) (fderiv ℝ φ (x-y))) u) = _
  have hh := (ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hI
  change (∫ y, ((L.precompR Pos) (F y) (fderiv ℝ φ (x-y))) u) =
    (∫ y, (L.precompR Pos) (F y) (fderiv ℝ φ (x-y))) u at hh
  rw [← hh]
  rfl

theorem ge_conv_lap {F φ : Pos → ℝ} (hF : LocallyIntegrable F volume)
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Pos) :
    laplacian (geConv F φ) x = geConv F (laplacian φ) x := by
  unfold laplacian
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hδ (u : Pos) : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ φ y u) :=
    ((contDiff_infty_iff_fderiv.mp hφ).2).clm_apply contDiff_const
  have hδc (u : Pos) : HasCompactSupport (fun y => fderiv ℝ φ y u) := by
    apply (hc.fderiv ℝ).mono
    intro y hy
    exact fun h => hy (by change fderiv ℝ φ y u = 0; rw [h]; rfl)
  simp_rw [ge_conv_directional hF hc hφ1]
  have he (i : Fin 3) :
      fderiv ℝ (geConv F fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      geConv F (fun y => fderiv ℝ (fun z => fderiv ℝ φ z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) x :=
    ge_conv_directional hF (hδc _) ((hδ _).of_le (by norm_num)) _ x
  simp_rw [he]
  unfold geConv MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply',Finset.mul_sum]
  rw [integral_finsetSum]
  intro i hi
  let u : Pos := EuclideanSpace.single i 1
  let ψ : Pos → ℝ := fun y => fderiv ℝ φ y u
  have hψc : HasCompactSupport ψ := hδc u
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hδ u
  have hκc : HasCompactSupport (fun y => fderiv ℝ ψ y u) := by
    apply (hψc.fderiv ℝ).mono
    intro y hy h
    apply hy
    change fderiv ℝ ψ y u = 0
    rw [show fderiv ℝ ψ y = 0 from h]
    rfl
  exact hκc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hF
    ((contDiff_infty_iff_fderiv.mp hψ).2.clm_apply contDiff_const).continuous x

end ThermalChaos.GreenProofs
