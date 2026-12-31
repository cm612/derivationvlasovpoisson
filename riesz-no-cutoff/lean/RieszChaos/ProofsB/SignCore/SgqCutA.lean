module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Convolution

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lebesgue measure on a finite-dimensional real space is invariant under negation. -/
instance sgqc_isNegInv : (volume : Measure (ι × κ → ℝ)).IsNegInvariant := by
  have e : -(LinearMap.id : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ)) = (-1 : ℝ) • LinearMap.id :=
    (neg_one_smul ℝ _).symm
  have hd : LinearMap.det (-(LinearMap.id : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ))) =
      (-1 : ℝ) ^ Module.finrank ℝ (ι × κ → ℝ) := by
    rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hne : LinearMap.det (-(LinearMap.id : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ))) ≠ 0 := by
    rw [hd]; exact pow_ne_zero _ (by norm_num)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ι × κ → ℝ)))
    hne
  have habs : ENNReal.ofReal |(LinearMap.det (-(LinearMap.id : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ))))⁻¹|
      = 1 := by
    rw [hd]; simp
  rw [habs, one_smul] at h
  constructor
  show Measure.map (fun x : ι × κ → ℝ => -x) volume = volume
  exact h

/-- The convolution of a function with a kernel, as an integral. -/
theorem sgqc_conv_apply (f k : (ι × κ → ℝ) → ℝ) (x : ι × κ → ℝ) :
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x = ∫ t, f t * k (x - t) := by
  rw [convolution_def]
  simp

/-- The coordinate derivative of a smooth compactly supported kernel. -/
theorem sgqc_pd_kernel {k : (ι × κ → ℝ) → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hc : HasCompactSupport k) (c : ι × κ) :
    ContDiff ℝ (⊤ : ℕ∞) (sgqPd c k) ∧ HasCompactSupport (sgqPd c k) := by
  constructor
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ k) := hk.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact h1.clm_apply contDiff_const
  · have h2 := (hc.fderiv ℝ).comp_left (g := fun L : (ι × κ → ℝ) →L[ℝ] ℝ => L (Pi.single c 1))
      (by simp)
    exact h2

/-- The coordinate derivative of a convolution is the convolution with the derivative. -/
theorem sgqc_pd_conv {f : (ι × κ → ℝ) → ℝ} (hf : LocallyIntegrable f volume)
    {k : (ι × κ → ℝ) → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hc : HasCompactSupport k)
    (c : ι × κ) (x : ι × κ → ℝ) :
    sgqPd c (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] sgqPd c k) x := by
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hk.of_le (by simp)) x
  unfold sgqPd
  rw [hd.fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hc.fderiv ℝ)
    (hk.continuous_fderiv (by simp)) x (Pi.single c 1)]

/-- A uniform bound for the convolution of a function bounded by `1` with a kernel. -/
theorem sgqc_bound {f : (ι × κ → ℝ) → ℝ} (hfm : Measurable f) (hf1 : ∀ t, |f t| ≤ 1)
    {k : (ι × κ → ℝ) → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) (x : ι × κ → ℝ) :
    |(f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x| ≤ ∫ t, |k t| := by
  rw [sgqc_conv_apply]
  have hkint : Integrable k := hk.integrable_of_hasCompactSupport hc
  have hint : Integrable (fun t => |k (x - t)|) :=
    ((Integrable.comp_sub_left hkint x).abs)
  calc |∫ t, f t * k (x - t)| ≤ ∫ t, |f t * k (x - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |k (x - t)| := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun t => abs_nonneg _)) hint
      refine ae_of_all _ (fun t => ?_)
      show |f t * k (x - t)| ≤ |k (x - t)|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf1 t)
    _ = ∫ t, |k t| := integral_sub_left_eq_self (fun t => |k t|) volume x

/-- The class of the convolutions of a family of functions bounded by `1` with smooth kernels,
at every level. -/
theorem sgqc_cl {P : Type*} (U : P → Set (ι × κ → ℝ)) (f : P → (ι × κ → ℝ) → ℝ)
    (hfm : ∀ p, Measurable (f p)) (hf1 : ∀ p t, |f p t| ≤ 1)
    (hfl : ∀ p, LocallyIntegrable (f p) volume) (m : ℕ) :
    ∀ k : (ι × κ → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) k → HasCompactSupport k →
      SgqCl U (fun _ _ _ => (1 : ℝ)) (fun _ => 1) m Finset.univ
        (fun p x => (f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x) := by
  have base : ∀ k : (ι × κ → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) k → HasCompactSupport k →
      (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x)
          (U p)) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p,
          |(f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x| ≤ C * 1 * 1 := by
    intro k hk hc
    refine ⟨fun p => (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (hfl p) hk).contDiffOn,
      ∫ t, |k t|, integral_nonneg (fun t => abs_nonneg _), fun p x _ => ?_⟩
    rw [mul_one, mul_one]
    exact sgqc_bound (hfm p) (hf1 p) hk.continuous hc x
  induction m with
  | zero =>
    intro k hk hc
    exact base k hk hc
  | succ m ih =>
    intro k hk hc
    refine ⟨base k hk hc, fun c => ?_⟩
    obtain ⟨hk', hc'⟩ := sgqc_pd_kernel hk hc c
    rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have heq : (fun p => sgqPd c (fun x => (f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x)) =
        (fun p x => (f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] sgqPd c k) x) := by
      funext p x
      exact sgqc_pd_conv (hfl p) hk hc c x
    show SgqCl U (fun _ _ _ => (1 : ℝ)) (fun _ => 1) m Finset.univ
      (fun p => sgqPd c (fun x => (f p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k) x))
    rw [heq]
    exact ih (sgqPd c k) hk' hc'

end RieszChaos.ProofsB
