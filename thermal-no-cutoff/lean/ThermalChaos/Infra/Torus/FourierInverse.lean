module

public import ThermalChaos.Infra.Torus.FourierCoefficients
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Invert the nonzero Fourier modes of the smooth periodic source.

Provenance (Part E copy): from Part C `VPFPChaos/Infra/Torus/FourierInverse.lean` (read-only source); namespace `VPFPChaos.Torus` changed to `ThermalChaos.Torus`, Part C imports replaced by the Part E prelude and geometry. Declarations: frequencyVec_injective, frequencyVec_zero, frequency_norm_ge, latticeBasis, FourierLattice, latticeFrequency, latticeFrequency_injective, fourierLattice_rank, lattice_inverse_summable, sum_freq_inverse, source_coeff_bound, source_coeffs_weighted_summable, source_coeffs_summable, inverseCoeff, eigenvalue_ge, inverseCoeff_norm_le, term, correctionComplex, correction, derivativeCost, term_smooth, derivativeCost_sum, term_derivative, term_derivative_bound, correctionComplex_smooth, correction_smooth, sourceCoeff_zero, laplacian_term, correctionComplex_laplacian_tsum, mode_zero, correction_laplacian, torusPoint_periodic, correction_periodic.
-/

@[expose] public section

namespace ThermalChaos.Torus

open CoulombCutoff InnerProductSpace MeasureTheory Set
open scoped Topology ENNReal FourierTransform

private theorem frequencyVec_injective : Function.Injective frequencyVec := by
  intro m n hm
  funext i
  have h : (m i : ℝ) = (n i : ℝ) := congrArg (fun x : Pos => x i) hm
  exact_mod_cast h

private theorem frequencyVec_zero : frequencyVec 0 = 0 := by ext i; simp [frequencyVec]

private theorem frequency_norm_ge {n : Frequency} (hn : n ≠ 0) :
    1 ≤ ‖frequencyVec n‖ := by
  apply ThermalChaos.lattice_norm_ge
  · exact fun i => ⟨n i,rfl⟩
  · intro he
    exact hn (frequencyVec_injective (he.trans frequencyVec_zero.symm))

private noncomputable abbrev latticeBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private noncomputable abbrev FourierLattice : Submodule ℤ Pos :=
  Submodule.span ℤ (Set.range latticeBasis)

private noncomputable def latticeFrequency (n : Frequency) : FourierLattice := ⟨frequencyVec n, by
  apply (latticeBasis.mem_span_iff_repr_mem ℤ _).2
  intro i
  refine ⟨n i,?_⟩
  simp only [latticeBasis,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]
  rw [real_inner_comm,EuclideanSpace.inner_basisFun_real]
  rfl⟩

private theorem latticeFrequency_injective : Function.Injective latticeFrequency :=
  fun _ _ h => frequencyVec_injective (congrArg (fun x : FourierLattice => (x:Pos)) h)

private theorem fourierLattice_rank : Module.finrank ℤ FourierLattice = 3 := by
  rw [Module.finrank_eq_card_basis (latticeBasis.restrictScalars ℤ),Fintype.card_fin]

private theorem lattice_inverse_summable :
    Summable (fun v : FourierLattice => ‖v‖⁻¹ ^ 4) := by
  exact ZLattice.summable_norm_pow_inv FourierLattice 4 (by rw [fourierLattice_rank]; norm_num)

private theorem sum_freq_inverse : Summable (fun n : Frequency => ‖frequencyVec n‖⁻¹ ^ 4) := by
  have hs : Summable (fun n : Frequency => ‖latticeFrequency n‖⁻¹ ^ 4) :=
    lattice_inverse_summable.comp_injective latticeFrequency_injective
  exact hs.congr (fun n => show ‖latticeFrequency n‖⁻¹ ^ 4 = ‖frequencyVec n‖⁻¹ ^ 4 from rfl)

local notation "aS" => UnitAddTorus.mFourierCoeff sourceTorus

private theorem source_coeff_bound (k : ℕ) (n : Frequency) :
    ‖aS n‖ * ‖frequencyVec n‖^k ≤
      ((if n = 0 then ‖aS 0‖ else 0)) +
        (SchwartzMap.seminorm ℝ (k+4) 0 (𝓕 sourceSchwartz))*‖frequencyVec n‖⁻¹ ^ 4 := by
  by_cases hn : n = 0
  · subst n
    have hh : ‖frequencyVec 0‖^k ≤ 1 := by cases k <;> simp [frequencyVec_zero]
    rw [ite_eq_left rfl]
    exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans
      (le_add_of_nonneg_right (by positivity))
  · have hr : 0 < ‖frequencyVec n‖ := zero_lt_one.trans_le (frequency_norm_ge hn)
    have hs := SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 sourceSchwartz) (k+4) (frequencyVec n)
    rw [← sourceTorus_fourier] at hs
    rw [ite_eq_right hn,zero_add]
    have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ ‖frequencyVec n‖⁻¹ ^ 4 by positivity)
    convert h using 1
    rw [pow_add,inv_pow]
    field_simp

private theorem source_coeffs_weighted_summable (k : ℕ) :
    Summable (fun n : Frequency => ‖aS n‖*‖frequencyVec n‖^k) := by
  have h₀ : Summable (fun n : Frequency => if n = 0 then ‖aS 0‖ else 0) :=
    (hasSum_single (0:Frequency) (f := fun n => if n = 0 then ‖aS 0‖ else 0)
      (fun n hn => ite_eq_right hn)).summable
  have hs := h₀.add (sum_freq_inverse.mul_left (SchwartzMap.seminorm ℝ (k+4) 0 (𝓕 sourceSchwartz)))
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (source_coeff_bound k) hs

private theorem source_coeffs_summable : Summable aS :=
  .of_norm (by simpa only [pow_zero,mul_one] using source_coeffs_weighted_summable 0)

/-- Coefficient of the smooth correction. The zero mode is left out. -/
noncomputable def inverseCoeff (n : Frequency) : ℂ :=
  if n = 0 then 0 else aS n / (eigenvalue n : ℂ)

private theorem eigenvalue_ge {n : Frequency} (hn : n ≠ 0) : 1 ≤ eigenvalue n := by
  unfold eigenvalue
  have hπ := Real.pi_gt_three
  have h₁ := frequency_norm_ge hn
  have ha : 1 ≤ (2*Real.pi)^2 := by nlinarith only [hπ,sq_nonneg (2*Real.pi-1)]
  have hb : 1 ≤ ‖frequencyVec n‖^2 := by nlinarith only [h₁,sq_nonneg (‖frequencyVec n‖-1)]
  exact one_le_mul_of_one_le_of_one_le ha hb

private theorem inverseCoeff_norm_le (n : Frequency) : ‖inverseCoeff n‖ ≤ ‖aS n‖ := by
  by_cases hn : n = 0
  · simp [inverseCoeff,hn]
  · rw [inverseCoeff,ite_eq_right hn,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (eigenvalue_ge hn))]
    exact div_le_self (norm_nonneg _) (eigenvalue_ge hn)

noncomputable def term (n : Frequency) (x : Pos) := inverseCoeff n * mode n x

noncomputable def correctionComplex (x : Pos) : ℂ := ∑' n, term n x

noncomputable def correction (x : Pos) : ℝ := (correctionComplex x).re

private noncomputable def derivativeCost (k : ℕ) (n : Frequency) : ℝ :=
  (2*Real.pi)^k * (‖aS n‖*‖frequencyVec n‖^k)

private theorem term_smooth (n : Frequency) {k : ℕ∞} : ContDiff ℝ k (term n) :=
  contDiff_const.mul (mode_contDiff n)

private theorem derivativeCost_sum (k : ℕ) : Summable (derivativeCost k) :=
  (source_coeffs_weighted_summable k).mul_left _

private theorem term_derivative {k : ℕ} (n : Frequency) (x : Pos) :
    iteratedFDeriv ℝ k (term n) x = inverseCoeff n • iteratedFDeriv ℝ k (mode n) x := by
  change iteratedFDeriv ℝ k (fun y => inverseCoeff n • mode n y) x = _
  exact iteratedFDeriv_const_smul_apply' (a := inverseCoeff n) (mode_contDiff n (k := k)).contDiffAt

private theorem term_derivative_bound (k : ℕ) (n : Frequency) (x : Pos) :
    ‖iteratedFDeriv ℝ k (term n) x‖ ≤ derivativeCost k n := by
  rw [term_derivative,norm_smul,derivativeCost]
  calc
    _ ≤ ‖aS n‖ * ((2*Real.pi)*‖frequencyVec n‖)^k :=
      mul_le_mul (inverseCoeff_norm_le n) (norm_iteratedFDeriv_mode_le n k x)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [mul_pow]; ring

theorem correctionComplex_smooth {k : ℕ∞} : ContDiff ℝ k correctionComplex :=
  contDiff_tsum (fun n => term_smooth n) (fun k _ => derivativeCost_sum k)
    (fun k n x _ => term_derivative_bound k n x)

theorem correction_smooth {k : ℕ∞} : ContDiff ℝ k correction :=
  Complex.reCLM.contDiff.comp correctionComplex_smooth

/-- The omitted coefficient is precisely the net charge of the local source. -/
theorem sourceCoeff_zero : aS 0 = (4*Real.pi : ℝ) := by
  rw [sourceTorus_fourier,SchwartzMap.fourier_coe,frequencyVec_zero,Real.fourier_eq']
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  simp_rw [sourceSchwartz_apply]
  rw [integral_complex_ofReal,localSource_integral]

private theorem laplacian_term (n : Frequency) (x : Pos) :
    Laplacian.laplacian (term n) x = if n = 0 then 0 else -aS n*mode n x := by
  have h : Laplacian.laplacian (term n) x = inverseCoeff n • Laplacian.laplacian (mode n) x := by
    change Laplacian.laplacian (inverseCoeff n • mode n) x = _
    exact InnerProductSpace.laplacian_smul (inverseCoeff n) ((mode_contDiff n (k := 2)).contDiffAt)
  rw [h,laplacian_mode,smul_eq_mul]
  by_cases hn : n = 0
  · simp [inverseCoeff,hn]
  · rw [inverseCoeff,ite_eq_right hn,ite_eq_right hn]
    have h₀ : ((eigenvalue n):ℂ) ≠ 0 := by
      exact_mod_cast (zero_lt_one.trans_le (eigenvalue_ge hn)).ne'
    field_simp


private theorem correctionComplex_laplacian_tsum (x : Pos) :
    Laplacian.laplacian correctionComplex x = ∑' n, Laplacian.laplacian (term n) x := by
  let d := fun n => iteratedFDeriv ℝ 2 (term n) x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hs : Summable d := .of_norm_bounded (derivativeCost_sum 2)
    (fun n => term_derivative_bound 2 n x)
  have hd : iteratedFDeriv ℝ 2 correctionComplex x = ∑' n, d n := by
    exact iteratedFDeriv_tsum_apply (N := (2:ℕ∞)) (fun n => term_smooth n)
      (fun k _ => derivativeCost_sum k) (fun k n y _ => term_derivative_bound k n y) le_rfl x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  change (∑ i, iteratedFDeriv ℝ 2 correctionComplex x ![b i,b i]) = _
  rw [hd]
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [tsum_apply hs]
  rw [Summable.tsum_finsetSum]
  intro i _
  exact summable_apply hs _

private theorem mode_zero (x : Pos) : mode 0 x = 1 := by
  rw [mode_eq_mFourier,UnitAddTorus.mFourier_zero]
  rfl

/-- The smooth correction has Laplacian equal to background minus the
periodisation of the smooth annular source. -/
theorem correction_laplacian (x : Pos) :
    Laplacian.laplacian correction x = 4*Real.pi - periodize localSource x := by
  have h := (correctionComplex_smooth (k := 2)).contDiffAt (x := x)
  change Laplacian.laplacian (Complex.reCLM ∘ correctionComplex) x = _
  rw [ContDiffAt.laplacian_CLM_comp_left h]
  change (Laplacian.laplacian correctionComplex x).re = _
  rw [correctionComplex_laplacian_tsum]
  have hS : HasSum (fun n : Frequency => aS n*mode n x) (sourceTorus (torusPoint x)) := by
    simpa only [mode_eq_mFourier, smul_eq_mul] using
      UnitAddTorus.hasSum_mFourier_series_apply_of_summable source_coeffs_summable (torusPoint x)
  let z : Frequency → ℂ := fun n => if n = 0 then ((4*Real.pi:ℝ):ℂ) else 0
  have hz : Summable z := (hasSum_single (0:Frequency) (f := z) (fun _ hn => ite_eq_right hn)).summable
  have he (n : Frequency) : Laplacian.laplacian (term n) x = z n - aS n*mode n x := by
    rw [laplacian_term]
    by_cases hn : n = 0
    · subst n
      simp [z,sourceCoeff_zero,mode_zero]
    · simp [z,hn,neg_mul]
  simp_rw [he]
  rw [hz.tsum_sub hS.summable,hS.tsum_eq,sourceTorus_lift]
  have hz' : (∑' n, z n) = ((4*Real.pi:ℝ):ℂ) := by
    rw [tsum_eq_single 0 (fun _ hn => ite_eq_right hn)]
    simp
  rw [hz']
  simp

theorem torusPoint_periodic (x y : Pos) (hy : y ∈ lattice) :
    torusPoint (x+y) = torusPoint x := by
  funext i
  obtain ⟨m,hm⟩ := hy i
  change (((x+y) i : ℝ) : AddCircle (1:ℝ)) = (x i : AddCircle (1:ℝ))
  rw [PiLp.add_apply,hm,← zsmul_one,AddCircle.coe_add,AddCircle.coe_zsmul,AddCircle.coe_period,
    smul_zero,add_zero]

theorem correction_periodic (x y : Pos) (hy : y ∈ lattice) :
    correction (x+y) = correction x := by
  unfold correction correctionComplex
  congr 1
  apply tsum_congr
  intro n
  rw [term,term,mode_eq_mFourier,mode_eq_mFourier,torusPoint_periodic x y hy]

end ThermalChaos.Torus
