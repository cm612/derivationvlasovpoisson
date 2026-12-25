module

public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationClassical
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Preservation of Schwartz control and log-derivative bounds under dilation

The mass-preserving dilation transports `UniformSchwartz` and
`UniformLogDerivativeBounds` from `[0, τ]` to `[0, τ / λ]`.  The constants
change by explicit factors involving `spDilA α μ`, `‖dilLinCLM μ ν‖` and
`min 1 (min μ ν)`; no decay or smoothness hypothesis on `f` beyond the input
predicates is used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- The phase dilation `(x, v) ↦ (μ x, ν v)` as a continuous linear map. -/
noncomputable def dilLinCLM (μ ν : ℝ) : Phase →L[ℝ] Phase :=
  (μ • ContinuousLinearMap.fst ℝ Pos Pos).prod (ν • ContinuousLinearMap.snd ℝ Pos Pos)

lemma dilLinCLM_apply (μ ν : ℝ) (z : Phase) :
    dilLinCLM μ ν z = dilLin μ ν z := by
  simp [dilLinCLM, dilLin]

lemma norm_dilLinCLM_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ‖dilLinCLM μ ν‖ ≤ max μ ν := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans hμ (le_max_left _ _)) fun z => ?_
  rw [dilLinCLM_apply]
  have h1 : ‖μ • z.1‖ = μ * ‖z.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
  have h2 : ‖ν • z.2‖ = ν * ‖z.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν]
  have hz : max ‖z.1‖ ‖z.2‖ = ‖z‖ := rfl
  have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have hz2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  change max ‖μ • z.1‖ ‖ν • z.2‖ ≤ max μ ν * ‖z‖
  rw [h1, h2]
  refine max_le ?_ ?_
  · calc μ * ‖z.1‖ ≤ max μ ν * ‖z.1‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max μ ν * ‖z‖ := mul_le_mul_of_nonneg_left hz1 (le_trans hμ (le_max_left _ _))
  · calc ν * ‖z.2‖ ≤ max μ ν * ‖z.2‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ ≤ max μ ν * ‖z‖ := mul_le_mul_of_nonneg_left hz2 (le_trans hμ (le_max_left _ _))

/-- The Japanese bracket shrinks by at most `min 1 (min μ ν)` under the phase
dilation `dilLin μ ν`. -/
lemma japaneseBracket_dilLin_ge {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : Phase) :
    min 1 (min μ ν) * japaneseBracket z ≤ japaneseBracket (dilLin μ ν z) := by
  set c : ℝ := min 1 (min μ ν)
  have hc0 : 0 < c := lt_min one_pos (lt_min hμ hν)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcμ : c ≤ μ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcν : c ≤ ν := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsq : (c * japaneseBracket z) ^ 2 ≤ japaneseBracket (dilLin μ ν z) ^ 2 := by
    rw [mul_pow, japaneseBracket_sq, japaneseBracket_sq, phaseNormSq_def]
    have hQ : phaseNormSq (dilLin μ ν z) = μ ^ 2 * ‖z.1‖ ^ 2 + ν ^ 2 * ‖z.2‖ ^ 2 := by
      rw [phaseNormSq_def]
      simp only [dilLin, Prod.fst, Prod.snd, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
        abs_of_pos hν]
      ring
    rw [hQ]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
    have hca : c ^ 2 ≤ μ ^ 2 := by nlinarith [hc0, hcμ]
    have hcb : c ^ 2 ≤ ν ^ 2 := by nlinarith [hc0, hcν]
    have h2 : c ^ 2 * ‖z.1‖ ^ 2 ≤ μ ^ 2 * ‖z.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hca (sq_nonneg _)
    have h3 : c ^ 2 * ‖z.2‖ ^ 2 ≤ ν ^ 2 * ‖z.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcb (sq_nonneg _)
    nlinarith
  have hlhs : 0 ≤ c * japaneseBracket z := mul_nonneg hc0.le (Real.sqrt_nonneg _)
  have hrhs : 0 ≤ japaneseBracket (dilLin μ ν z) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (c * japaneseBracket z), sq_nonneg (japaneseBracket (dilLin μ ν z)),
    hsq, hlhs, hrhs]

lemma japaneseBracket_pow_le_dilLin {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (k : ℕ) (z : Phase) :
    japaneseBracket z ^ k ≤
      (min 1 (min μ ν))⁻¹ ^ k * japaneseBracket (dilLin μ ν z) ^ k := by
  set c : ℝ := min 1 (min μ ν)
  have hc0 : 0 < c := lt_min one_pos (lt_min hμ hν)
  have h := japaneseBracket_dilLin_ge hμ hν z
  have hJ : japaneseBracket z ≤ c⁻¹ * japaneseBracket (dilLin μ ν z) := by
    calc japaneseBracket z = c⁻¹ * (c * japaneseBracket z) := by
          field_simp
      _ ≤ c⁻¹ * japaneseBracket (dilLin μ ν z) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc0.le)
  calc japaneseBracket z ^ k ≤ (c⁻¹ * japaneseBracket (dilLin μ ν z)) ^ k :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hJ k
    _ = c⁻¹ ^ k * japaneseBracket (dilLin μ ν z) ^ k := mul_pow _ _ _

/-- The iterated phase derivative of a dilated time slice. -/
lemma iteratedFDeriv_spDil {α μ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ} {t : ℝ}
    (hcont : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t))) (n : ℕ) (z : Phase) :
    iteratedFDeriv ℝ n (spDil α μ f t) z =
      spDilA α μ • ((iteratedFDeriv ℝ n (f (spDilT α μ * t))
          (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
        (fun _ : Fin n => dilLinCLM μ (spDilV α μ))) := by
  let L : Phase →L[ℝ] Phase := dilLinCLM μ (spDilV α μ)
  have hFt : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t)) := hcont
  have hg : spDil α μ f t = fun z => spDilA α μ • (f (spDilT α μ * t) ∘ L) z := by
    funext z
    change spDilA α μ * f (spDilT α μ * t) (dilLin μ (spDilV α μ) z) =
      spDilA α μ • (f (spDilT α μ * t) (L z))
    rw [show L z = dilLin μ (spDilV α μ) z from dilLinCLM_apply _ _ z]
    simp [smul_eq_mul]
  rw [hg]
  have hsm : iteratedFDeriv ℝ n
      (fun z => spDilA α μ • (f (spDilT α μ * t) ∘ L) z) z =
      spDilA α μ • iteratedFDeriv ℝ n (f (spDilT α μ * t) ∘ L) z := by
    apply iteratedFDeriv_const_smul_apply'
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t) ∘ L) := hFt.comp L.contDiff
    exact hcd.contDiffAt.of_le (by simp)
  rw [hsm]
  congr 1
  have hcomp := L.iteratedFDeriv_comp_right (f := f (spDilT α μ * t)) hFt z
    (i := n) (hi := by simp)
  simpa [L, dilLinCLM_apply, Function.comp_def] using hcomp

/-- Preservation of `UniformSchwartz` under the dilation. -/
theorem spDil_uniformSchwartz {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ} (hf : UniformSchwartz (τ - 1) f) :
    UniformSchwartz (τ / spDilT α μ - 1) (spDil α μ f) := by
  have hlam : 0 < spDilT α μ := spDilT_pos hμ
  have hnu : 0 < spDilV α μ := spDilV_pos hμ
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  have hm0 : 0 ≤ max μ (spDilV α μ) := le_trans hμ.le (le_max_left _ _)
  have hc0 : 0 < min 1 (min μ (spDilV α μ)) := lt_min one_pos (lt_min hμ hnu)
  constructor
  · intro t ht
    rw [hT2] at ht
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    have hFt : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t)) := hf.contDiff (spDilT α μ * t) hlamt
    have hcomp : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : Phase => f (spDilT α μ * t) (dilLin μ (spDilV α μ) z)) := by
      have h := hFt.comp (dilLinCLM μ (spDilV α μ)).contDiff
      simpa [dilLinCLM_apply, Function.comp_def] using h
    have hfun : spDil α μ f t =
        fun z => spDilA α μ * f (spDilT α μ * t) (dilLin μ (spDilV α μ) z) := rfl
    rw [hfun]
    exact contDiff_const.mul hcomp
  · intro n k
    obtain ⟨C, hC0, hC⟩ := hf.bound n k
    refine ⟨spDilA α μ * (max μ (spDilV α μ)) ^ n *
      (min 1 (min μ (spDilV α μ)))⁻¹ ^ k * C, ?_, fun t ht z => ?_⟩
    · have hA : 0 ≤ spDilA α μ := (spDilA_pos hμ).le
      have hc : 0 ≤ (min 1 (min μ (spDilV α μ)))⁻¹ := inv_nonneg.mpr hc0.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hA (pow_nonneg hm0 n))
        (pow_nonneg hc k)) hC0
    · rw [hT2] at ht
      have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
      have hFt : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t)) := hf.contDiff (spDilT α μ * t) hlamt
      have hcomp_norm : ‖(iteratedFDeriv ℝ n (f (spDilT α μ * t))
          (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
            (fun _ : Fin n => dilLinCLM μ (spDilV α μ))‖ ≤
          ‖iteratedFDeriv ℝ n (f (spDilT α μ * t)) (dilLin μ (spDilV α μ) z)‖ *
            (max μ (spDilV α μ)) ^ n := by
        have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (g := iteratedFDeriv ℝ n (f (spDilT α μ * t)) (dilLin μ (spDilV α μ) z))
          (f := fun _ : Fin n => dilLinCLM μ (spDilV α μ))
        have hprod : (∏ _i : Fin n, ‖dilLinCLM μ (spDilV α μ)‖) =
            ‖dilLinCLM μ (spDilV α μ)‖ ^ n := by simp
        rw [hprod] at h
        refine h.trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_dilLinCLM_le hμ.le hnu.le) n)
          (norm_nonneg _)
      have hJ := japaneseBracket_pow_le_dilLin hμ hnu k z
      have hlight := hC (spDilT α μ * t) hlamt (dilLin μ (spDilV α μ) z)
      have hmain : japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (spDil α μ f t) z‖ ≤
          spDilA α μ * (japaneseBracket z ^ k *
            (‖iteratedFDeriv ℝ n (f (spDilT α μ * t)) (dilLin μ (spDilV α μ) z)‖ *
              (max μ (spDilV α μ)) ^ n)) := by
        rw [iteratedFDeriv_spDil hμ hFt n z, norm_smul, Real.norm_eq_abs,
          abs_of_pos (spDilA_pos hμ)]
        calc japaneseBracket z ^ k * (spDilA α μ *
              ‖(iteratedFDeriv ℝ n (f (spDilT α μ * t))
                (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
                  (fun _ : Fin n => dilLinCLM μ (spDilV α μ))‖)
            = spDilA α μ * (japaneseBracket z ^ k *
                ‖(iteratedFDeriv ℝ n (f (spDilT α μ * t))
                  (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
                    (fun _ : Fin n => dilLinCLM μ (spDilV α μ))‖) := by ring
          _ ≤ spDilA α μ * (japaneseBracket z ^ k *
                (‖iteratedFDeriv ℝ n (f (spDilT α μ * t))
                    (dilLin μ (spDilV α μ) z)‖ * (max μ (spDilV α μ)) ^ n)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcomp_norm
                  (pow_nonneg (japaneseBracket_pos z).le k))
                (spDilA_pos hμ).le
      refine hmain.trans ?_
      have hc : 0 ≤ (min 1 (min μ (spDilV α μ)))⁻¹ ^ k :=
        pow_nonneg (inv_nonneg.mpr hc0.le) k
      have hJ' : japaneseBracket z ^ k ≤
          (min 1 (min μ (spDilV α μ)))⁻¹ ^ k *
            japaneseBracket (dilLin μ (spDilV α μ) z) ^ k := hJ
      calc spDilA α μ * (japaneseBracket z ^ k *
            (‖iteratedFDeriv ℝ n (f (spDilT α μ * t)) (dilLin μ (spDilV α μ) z)‖ *
              (max μ (spDilV α μ)) ^ n))
          ≤ spDilA α μ * (((min 1 (min μ (spDilV α μ)))⁻¹ ^ k *
              japaneseBracket (dilLin μ (spDilV α μ) z) ^ k) *
            (‖iteratedFDeriv ℝ n (f (spDilT α μ * t)) (dilLin μ (spDilV α μ) z)‖ *
              (max μ (spDilV α μ)) ^ n)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hJ (by positivity)) (spDilA_pos hμ).le
        _ = spDilA α μ * (max μ (spDilV α μ)) ^ n *
              (min 1 (min μ (spDilV α μ)))⁻¹ ^ k *
              (japaneseBracket (dilLin μ (spDilV α μ) z) ^ k *
                ‖iteratedFDeriv ℝ n (f (spDilT α μ * t))
                  (dilLin μ (spDilV α μ) z)‖) := by ring
        _ ≤ spDilA α μ * (max μ (spDilV α μ)) ^ n *
              (min 1 (min μ (spDilV α μ)))⁻¹ ^ k * C := by
            exact mul_le_mul_of_nonneg_left hlight
              (mul_nonneg (mul_nonneg (spDilA_pos hμ).le (pow_nonneg hm0 n))
                (pow_nonneg (inv_nonneg.mpr hc0.le) k))

/-- Preservation of `UniformLogDerivativeBounds` under the dilation. -/
theorem spDil_uniformLogDerivativeBounds {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ}
    (hfcont : ∀ t ∈ profileTimeInterval (τ - 1), ContDiff ℝ (⊤ : ℕ∞) (f t))
    (hfpos : ∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < f t z)
    (hf : UniformLogDerivativeBounds (τ - 1) f) :
    UniformLogDerivativeBounds (τ / spDilT α μ - 1) (spDil α μ f) := by
  have hnu : 0 < spDilV α μ := spDilV_pos hμ
  have hm0 : 0 ≤ max μ (spDilV α μ) := le_trans hμ.le (le_max_left _ _)
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  constructor
  intro n hn
  obtain ⟨C, hC0, hC⟩ := hf.bound n hn
  refine ⟨(max μ (spDilV α μ)) ^ n * C, mul_nonneg (pow_nonneg hm0 n) hC0,
    fun t ht z => ?_⟩
  rw [hT2] at ht
  have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  have hFt : ContDiff ℝ (⊤ : ℕ∞) (f (spDilT α μ * t)) := hfcont _ hlamt
  have hlogcont : ContDiff ℝ (⊤ : ℕ∞)
      (fun w : Phase => Real.log (f (spDilT α μ * t) w)) :=
    hFt.log (fun w => (hfpos _ hlamt w).ne')
  have hlogeq : (fun z : Phase => Real.log (spDil α μ f t z)) =
      fun z => Real.log (spDilA α μ) +
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z) := by
    funext z
    have hposz : 0 < f (spDilT α μ * t) (dilLin μ (spDilV α μ) z) := hfpos _ hlamt _
    show Real.log (spDilA α μ * f (spDilT α μ * t) (dilLin μ (spDilV α μ) z)) = _
    rw [Real.log_mul (ne_of_gt (spDilA_pos hμ)) (ne_of_gt hposz)]
  rw [hlogeq]
  have hadd : iteratedFDeriv ℝ n
      (fun z : Phase => Real.log (spDilA α μ) +
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)) z =
      iteratedFDeriv ℝ n (fun z : Phase =>
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)) z := by
    have hfun : (fun z : Phase => Real.log (spDilA α μ) +
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)) =
        fun z : Phase => ((fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)) + Real.log (spDilA α μ) := by
      funext z
      rw [add_comm]
    rw [hfun]
    exact iteratedFDeriv_add_const_apply hn (Real.log (spDilA α μ))
  rw [hadd]
  let L : Phase →L[ℝ] Phase := dilLinCLM μ (spDilV α μ)
  have hcomp : iteratedFDeriv ℝ n (fun z : Phase =>
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)) z =
      (iteratedFDeriv ℝ n (fun w : Phase => Real.log (f (spDilT α μ * t) w))
        (dilLin μ (spDilV α μ) z)).compContinuousLinearMap (fun _ : Fin n => L) := by
    have h := L.iteratedFDeriv_comp_right
      (f := fun w : Phase => Real.log (f (spDilT α μ * t) w)) hlogcont z
      (i := n) (hi := by simp)
    simpa [L, dilLinCLM_apply, Function.comp_def] using h
  rw [hcomp]
  have hcomp_norm : ‖(iteratedFDeriv ℝ n
        (fun w : Phase => Real.log (f (spDilT α μ * t) w))
        (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
          (fun _ : Fin n => L)‖ ≤
      ‖iteratedFDeriv ℝ n (fun w : Phase => Real.log (f (spDilT α μ * t) w))
        (dilLin μ (spDilV α μ) z)‖ * (max μ (spDilV α μ)) ^ n := by
    have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (g := iteratedFDeriv ℝ n (fun w : Phase => Real.log (f (spDilT α μ * t) w))
        (dilLin μ (spDilV α μ) z))
      (f := fun _ : Fin n => L)
    have hprod : (∏ _i : Fin n, ‖L‖) = ‖L‖ ^ n := by simp
    rw [hprod] at h
    refine h.trans ?_
    have hL : ‖L‖ ≤ max μ (spDilV α μ) := by
      simpa [L] using norm_dilLinCLM_le (μ := μ) (ν := spDilV α μ) hμ.le hnu.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL n)
      (norm_nonneg _)
  calc ‖(iteratedFDeriv ℝ n (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)).compContinuousLinearMap
            (fun _ : Fin n => L)‖
      ≤ ‖iteratedFDeriv ℝ n (fun w : Phase => Real.log (f (spDilT α μ * t) w))
          (dilLin μ (spDilV α μ) z)‖ * (max μ (spDilV α μ)) ^ n := hcomp_norm
    _ ≤ C * (max μ (spDilV α μ)) ^ n :=
        mul_le_mul_of_nonneg_right (hC (spDilT α μ * t) hlamt
          (dilLin μ (spDilV α μ) z)) (pow_nonneg hm0 n)
    _ = (max μ (spDilV α μ)) ^ n * C := by ring

end RieszChaos.I1
