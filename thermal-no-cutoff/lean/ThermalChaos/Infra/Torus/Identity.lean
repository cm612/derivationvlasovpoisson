module

public import ThermalChaos.Setting.Oddness
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Torus identities: coordinate Laplacian bridge (GB1) and periodic Green second identity (GB2)

Part E plan `harness/blueprint/E-PROOFS.md` sections 1.2 and `harness/blueprint/lean/GreenProofs.lean` block GB.
Statements `gb_laplacian_bridge` (GB1) and `gb_periodic_green_second` (GB2) are verbatim from GreenProofs.lean.

Provenance of the proof ingredients:
* `ThermalChaos.Oddness` (copy of Part C `VPFPChaos/Setting/Oddness.lean`): `T`, `lap_eq_sum_basis`,
  `lapV_eq` (coordinate Laplacian of `F ∘ T` equals `Laplacian.laplacian F (T y)`), `fderiv_periodic`,
  `insertNth_add_single`.
* GB2 is the divergence-theorem argument of Part C `Oddness.int_Gsq_zero` with the flux
  `u ∇φ - φ ∇u` (components `gbid_flux`), on the cube `[0,1]³` (periodic faces cancel), transferred to `cell`
  by `PiLp`/`EuclideanSpace` volume preservation and `Measure.univ_pi_Ico_ae_eq_Icc`.
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-! ## GB1. Coordinate Laplacian versus Mathlib's Laplacian -/

theorem gbid_T_apply_eq (y : Fin 3 → ℝ) : Oddness.T y = WithLp.toLp 2 y := rfl

theorem gbid_basis_mem_lattice (i : Fin 3) : Oddness.T (Pi.single i 1) ∈ lattice := by
  intro j
  refine ⟨if j = i then 1 else 0, ?_⟩
  by_cases h : j = i <;> simp [Oddness.T, h]

/-- GB1. Bridge between the coordinate Laplacian of E2a and Mathlib's (`Laplacian.laplacian`), for a
function that is `C²` at the point.  Route: `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`
with `EuclideanSpace.basisFun`; Part C `Setting/Oddness.lean` `lap_eq_sum_basis`, `lapV_eq` do this for
`(Fin 3 → ℝ)` coordinates.  Needed to quote Part C `potential_laplacian`.  60 lines. -/
theorem gb_laplacian_bridge {f : Pos → ℝ} {x : Pos} (hf : ContDiffAt ℝ 2 f x) :
    laplacian f x = Laplacian.laplacian f x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.basisFun_apply]
  have hA : fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      = (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hD.hasFDerivAt).fderiv
  rw [hA]
  rfl

/-! ## GB2. Periodic Green second identity (divergence theorem on the cube) -/

/-- The flux `z ↦ (U z ∂_jΦ z - Φ z ∂_jU z)_j` of the Green second identity. -/
noncomputable def gbid_flux (U Φ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => U z * fderiv ℝ Φ z (Pi.single j 1) - Φ z * fderiv ℝ U z (Pi.single j 1)

/-- The derivative of `gbid_flux`. -/
noncomputable def gbid_fluxD (U Φ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    (U y • (fderiv ℝ (fderiv ℝ Φ) y).flip (Pi.single j 1)
      + fderiv ℝ Φ y (Pi.single j 1) • fderiv ℝ U y)
    - (Φ y • (fderiv ℝ (fderiv ℝ U) y).flip (Pi.single j 1)
      + fderiv ℝ U y (Pi.single j 1) • fderiv ℝ Φ y)

theorem gbid_hasFDerivAt_partial {W : (Fin 3 → ℝ) → ℝ} (hW : ContDiff ℝ 2 W) (y : Fin 3 → ℝ)
    (j : Fin 3) :
    HasFDerivAt (fun z => fderiv ℝ W z (Pi.single j 1))
      ((fderiv ℝ (fderiv ℝ W) y).flip (Pi.single j 1)) y := by
  have hD : Differentiable ℝ (fderiv ℝ W) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have := (hD y).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1 : Fin 3 → ℝ) y)
  convert this using 1
  ext v
  simp

theorem gbid_hasFDerivAt_flux {U Φ : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hΦ : ContDiff ℝ 2 Φ)
    (y : Fin 3 → ℝ) : HasFDerivAt (gbid_flux U Φ) (gbid_fluxD U Φ y) y := by
  refine (hasFDerivAt_pi).2 fun j => ?_
  have h1 : HasFDerivAt U (fderiv ℝ U y) y := (hU.differentiable (by norm_num) y).hasFDerivAt
  have h2 : HasFDerivAt Φ (fderiv ℝ Φ y) y := (hΦ.differentiable (by norm_num) y).hasFDerivAt
  exact (h1.mul (gbid_hasFDerivAt_partial hΦ y j)).sub (h2.mul (gbid_hasFDerivAt_partial hU y j))

theorem gbid_trace {U Φ : (Fin 3 → ℝ) → ℝ} (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, gbid_fluxD U Φ y (Pi.single i 1) i
      = U y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ Φ) y (Pi.single i 1) (Pi.single i 1)
        - Φ y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gbid_fluxD, ContinuousLinearMap.pi_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

theorem gbid_trace_continuous {U Φ : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hΦ : ContDiff ℝ 2 Φ) :
    Continuous fun y => ∑ i : Fin 3, gbid_fluxD U Φ y (Pi.single i 1) i := by
  have hc1 : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by norm_num)
  have hc1' : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have hc3 : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have e : (fun y => ∑ i : Fin 3, gbid_fluxD U Φ y (Pi.single i 1) i)
      = fun y => U y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ Φ) y (Pi.single i 1) (Pi.single i 1)
        - Φ y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1) :=
    funext fun y => gbid_trace y
  rw [e]
  refine (hU.continuous.mul (continuous_finsetSum _ fun i _ => ?_)).sub
    (hΦ.continuous.mul (continuous_finsetSum _ fun i _ => ?_))
  · exact ((hc2.clm_apply continuous_const).clm_apply continuous_const)
  · exact ((hc3.clm_apply continuous_const).clm_apply continuous_const)

/-- The divergence theorem on the cube `[0,1]³` for the Green second-identity flux: the integral of
`U ΔΦ - Φ ΔU` vanishes when `U` and `Φ` are `C²` and periodic (opposite faces carry equal flux). -/
theorem gbid_cube {U Φ : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (hΦ : ContDiff ℝ 2 Φ)
    (hperU : ∀ z i, U (z + Pi.single i 1) = U z) (hperΦ : ∀ z i, Φ (z + Pi.single i 1) = Φ z) :
    ∫ y in Icc (0 : Fin 3 → ℝ) 1,
      (U y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ Φ) y (Pi.single i 1) (Pi.single i 1)
        - Φ y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1)) = 0 := by
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable (n := 2)
    (0 : Fin 3 → ℝ) 1 (fun _ => zero_le_one) (gbid_flux U Φ) (gbid_fluxD U Φ) ∅ countable_empty
    (fun z _ => (gbid_hasFDerivAt_flux hU hΦ z).continuousAt.continuousWithinAt)
    (fun z _ => gbid_hasFDerivAt_flux hU hΦ z)
    (gbid_trace_continuous hU hΦ).integrableOn_Icc
  have hface : ∑ i : Fin 3,
      ((∫ x : Fin 2 → ℝ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove) ((1 : Fin 3 → ℝ) ∘ i.succAbove),
          gbid_flux U Φ (Fin.insertNth (α := fun _ => ℝ) i ((1 : Fin 3 → ℝ) i) x) i)
        - ∫ x : Fin 2 → ℝ in Icc ((0 : Fin 3 → ℝ) ∘ i.succAbove) ((1 : Fin 3 → ℝ) ∘ i.succAbove),
          gbid_flux U Φ (Fin.insertNth (α := fun _ => ℝ) i ((0 : Fin 3 → ℝ) i) x) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hface_i : ∀ x : Fin 2 → ℝ,
        gbid_flux U Φ (Fin.insertNth (α := fun _ => ℝ) i ((1 : Fin 3 → ℝ) i) x) i
          = gbid_flux U Φ (Fin.insertNth (α := fun _ => ℝ) i ((0 : Fin 3 → ℝ) i) x) i := by
      intro x
      have h10 : ((1 : Fin 3 → ℝ) i) = ((0 : Fin 3 → ℝ) i) + 1 := by simp
      rw [h10, Oddness.insertNth_add_single]
      simp only [gbid_flux]
      rw [hperU _ i, hperΦ _ i, Oddness.fderiv_periodic _ (fun z => hperΦ z i),
        Oddness.fderiv_periodic _ (fun z => hperU z i)]
    simp only [hface_i, sub_self]
  have hzero := hdiv.trans hface
  refine Eq.trans ?_ hzero
  congr 1
  funext x
  exact (gbid_trace x).symm

/-- Transfer of a cell integral to the cube `[0,1]³` of coordinates. -/
theorem gbid_transfer (G : Pos → ℝ) :
    ∫ x in cell, G x = ∫ y in Icc (0 : Fin 3 → ℝ) 1, G (Oddness.T y) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)).symm _
  have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    G cell
  rw [← h1]
  have hset : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ⁻¹' cell
      = Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1) := by
    ext y
    simp [cell]
  rw [hset]
  have hae : Set.pi univ (fun _ : Fin 3 => Ico (0 : ℝ) 1) =ᵐ[volume] Icc (0 : Fin 3 → ℝ) 1 :=
    Measure.univ_pi_Ico_ae_eq_Icc
  rw [setIntegral_congr_set hae]
  rfl

/-- GB2. Periodic Green identity.  Route: coordinates `U = u ∘ T`, `Φ = φ ∘ T` on `Fin 3 → ℝ`; the flux
`U ∇Φ - Φ ∇U` (`gbid_flux`) has divergence `U ΔΦ - Φ ΔU` (`gbid_trace`, the cross terms cancel); the divergence
theorem on the cube `[0,1]³` (`gbid_cube`, periodic faces cancel as in Part C `int_Gsq_zero`) and the measure
preservation of `T` with `Measure.univ_pi_Ico_ae_eq_Icc` (`gbid_transfer`) give the integral over `cell`. -/
theorem gb_periodic_green_second {u φ : Pos → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (pu : Periodic u) (pφ : Periodic φ) :
    ∫ x in cell, (u x * laplacian φ x - φ x * laplacian u x) = 0 := by
  have hLφ : ∀ x, laplacian φ x = Laplacian.laplacian φ x :=
    fun x => gb_laplacian_bridge hφ.contDiffAt
  have hLu : ∀ x, laplacian u x = Laplacian.laplacian u x :=
    fun x => gb_laplacian_bridge hu.contDiffAt
  simp only [hLφ, hLu]
  have htr := gbid_transfer (fun x => u x * Laplacian.laplacian φ x - φ x * Laplacian.laplacian u x)
  rw [htr]
  have hU : ContDiff ℝ 2 (u ∘ Oddness.T) := hu.comp Oddness.T.contDiff
  have hΦ : ContDiff ℝ 2 (φ ∘ Oddness.T) := hφ.comp Oddness.T.contDiff
  have hperU : ∀ z i, (u ∘ Oddness.T) (z + Pi.single i 1) = (u ∘ Oddness.T) z := by
    intro z i
    simp only [Function.comp_apply, map_add]
    exact pu _ _ (gbid_basis_mem_lattice i)
  have hperΦ : ∀ z i, (φ ∘ Oddness.T) (z + Pi.single i 1) = (φ ∘ Oddness.T) z := by
    intro z i
    simp only [Function.comp_apply, map_add]
    exact pφ _ _ (gbid_basis_mem_lattice i)
  have hcongr : (∫ y in Icc (0 : Fin 3 → ℝ) 1,
      (u (Oddness.T y) * Laplacian.laplacian φ (Oddness.T y)
        - φ (Oddness.T y) * Laplacian.laplacian u (Oddness.T y)))
      = ∫ y in Icc (0 : Fin 3 → ℝ) 1,
      ((u ∘ Oddness.T) y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (φ ∘ Oddness.T)) y (Pi.single i 1)
          (Pi.single i 1)
        - (φ ∘ Oddness.T) y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (u ∘ Oddness.T)) y (Pi.single i 1)
          (Pi.single i 1)) := by
    congr 1
    funext y
    rw [← Oddness.lapV_eq φ hφ y, ← Oddness.lapV_eq u hu y]
    rfl
  rw [hcongr]
  exact gbid_cube hU hΦ hperU hperΦ

end ThermalChaos.GreenProofs
