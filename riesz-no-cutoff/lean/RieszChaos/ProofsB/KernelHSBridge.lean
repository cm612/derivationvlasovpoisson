module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Proofs.KernelHS

/-!
# Hilbert--Schmidt closure tools at the kernel level

Generic tools connecting pointwise column `L²` estimates (the form in which
the shell estimates of TeX 383--455 are produced) with the `L²(μ × μ)`
Hilbert--Schmidt kernel condition and norm bound `IsHilbertSchmidtKernel` /
`kernelHSNorm`, plus closure under pointwise limits of finite sums with
summable norm bounds (the form in which dyadic shell sums are assembled).

These files import only definitions (and kernel infrastructure), never any
statement module.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Tonelli bound: a uniform column `L²` bound in `lintegral` form bounds the
joint `lintegral` of the squared kernel by `μ(univ) * B`. -/
lemma lintegral_uncurry_sq_le {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ)) (B : ℝ)
    (hcol : ∀ᵐ z' ∂μ, ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ) ≤
      ENNReal.ofReal B * μ Set.univ := by
  have hf_meas : AEMeasurable (fun p : X × X => ENNReal.ofReal (K p.1 p.2 ^ 2))
      (μ.prod μ) :=
    (hK_meas.pow_const 2).ennreal_ofReal
  rw [lintegral_prod_symm _ hf_meas]
  calc ∫⁻ z', ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ∂μ
      ≤ ∫⁻ z', ENNReal.ofReal B ∂μ := lintegral_mono_ae hcol
    _ = ENNReal.ofReal B * μ Set.univ := lintegral_const _

/-- A kernel with a uniform column `L²` bound in `lintegral` form is a
Hilbert--Schmidt kernel against any finite measure. -/
theorem isHilbertSchmidtKernel_of_colL2_lintegral {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} {B : ℝ}
    (hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ))
    (hcol : ∀ᵐ z' ∂μ, ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    IsHilbertSchmidtKernel μ K := by
  have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    hK_meas.aestronglyMeasurable
  rw [IsHilbertSchmidtKernel, memLp_two_iff_integrable_sq hmeas]
  refine ⟨hmeas.pow 2, ?_⟩
  change HasFiniteIntegral (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ)
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun p : X × X => sq_nonneg (K p.1 p.2))]
  exact lt_of_le_of_lt (lintegral_uncurry_sq_le hK_meas B hcol)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top IsFiniteMeasure.measure_univ_lt_top)

/-- Quantitative column `L²` bound: for a Hilbert--Schmidt kernel with a
uniform column bound `B`, the squared kernel norm is at most
`μ(univ) * B`. -/
theorem kernelHSNormSq_le_of_colL2_lintegral {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} {B : ℝ} (hK : IsHilbertSchmidtKernel μ K) (hB0 : 0 ≤ B)
    (hcol : ∀ᵐ z' ∂μ, ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    kernelHSNormSq μ K ≤ μ.real Set.univ * B := by
  have hint : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have h1 : kernelHSNormSq μ K =
      ENNReal.toReal (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ)) := by
    rw [kernelHSNormSq]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
      hint.aestronglyMeasurable
  rw [h1]
  have hfin : ENNReal.ofReal B * μ Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top IsFiniteMeasure.measure_univ_lt_top.ne
  have hbound := lintegral_uncurry_sq_le hK.aemeasurable B hcol
  calc ENNReal.toReal (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ))
      ≤ ENNReal.toReal (ENNReal.ofReal B * μ Set.univ) :=
        ENNReal.toReal_mono hfin hbound
    _ = μ.real Set.univ * B := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, Measure.real, mul_comm]

/-- Kernel Hilbert--Schmidt norm bound from a uniform column `L²` bound. -/
theorem kernelHSNorm_le_of_colL2_lintegral {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} {B : ℝ} (hK : IsHilbertSchmidtKernel μ K) (hB0 : 0 ≤ B)
    (hcol : ∀ᵐ z' ∂μ, ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    kernelHSNorm μ K ≤ Real.sqrt (μ.real Set.univ * B) := by
  rw [kernelHSNorm]
  exact Real.sqrt_le_sqrt (kernelHSNormSq_le_of_colL2_lintegral hK hB0 hcol)

/-- For a probability measure `μ`, a uniform column bound `B` gives
`kernelHSNorm μ K ≤ √B`. -/
theorem kernelHSNorm_le_of_colL2_prob {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {B : ℝ} (hK : IsHilbertSchmidtKernel μ K) (hB0 : 0 ≤ B)
    (hcol : ∀ᵐ z' ∂μ, ∫⁻ z, ENNReal.ofReal (K z z' ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    kernelHSNorm μ K ≤ Real.sqrt B := by
  have h := kernelHSNorm_le_of_colL2_lintegral hK hB0 hcol
  have hreal : μ.real Set.univ = 1 := by
    rw [Measure.real, measure_univ]
    simp
  rwa [hreal, one_mul] at h

/-- The kernel Hilbert--Schmidt norm is the `L²(μ × μ)` norm of the uncurried
kernel, in `eLpNorm` form. -/
lemma kernelHSNorm_eq_toReal_eLpNorm {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) :
    kernelHSNorm μ K = ENNReal.toReal (eLpNorm (Function.uncurry K) 2 (μ.prod μ)) := by
  have hg : MemLp (Function.uncurry K) 2 (μ.prod μ) := hK
  have hnorm : ‖hg.toLp (Function.uncurry K)‖ =
      ENNReal.toReal (eLpNorm (Function.uncurry K) 2 (μ.prod μ)) :=
    Lp.norm_toLp _ hg
  have hsq : ‖hg.toLp (Function.uncurry K)‖ ^ 2 = kernelHSNormSq μ K := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    unfold kernelHSNormSq
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hg] with p hp
    rw [hp]
    simp [Function.uncurry, sq]
  rw [kernelHSNorm, ← hsq, Real.sqrt_sq (norm_nonneg _), hnorm]

/-- Curried form of `kernelHSNorm_eq_toReal_eLpNorm`. -/
lemma kernelHSNorm_eq_toReal_eLpNorm_curried {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) :
    kernelHSNorm μ K =
      ENNReal.toReal (eLpNorm (fun p : X × X => K p.1 p.2) 2 (μ.prod μ)) := by
  exact kernelHSNorm_eq_toReal_eLpNorm hK

/-- Finite sums of Hilbert--Schmidt kernels obey the triangle inequality for
the kernel Hilbert--Schmidt norm. -/
theorem kernelHSNormSq_finset_sum_le {μ : Measure X} [SFinite μ]
    {ι : Type*} (s : Finset ι) {K : ι → X → X → ℝ}
    (hK : ∀ i ∈ s, IsHilbertSchmidtKernel μ (K i)) :
    kernelHSNormSq μ (fun x y => ∑ i ∈ s, K i x y) ≤
      (∑ i ∈ s, kernelHSNorm μ (K i)) ^ 2 := by
  classical
  set g : ι → X × X → ℝ := fun i p => K i p.1 p.2 with hgdef
  have hgi : ∀ i ∈ s, MemLp (g i) 2 (μ.prod μ) := fun i hi => hK i hi
  have hgsum : MemLp (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ) :=
    memLp_finsetSum s hgi
  have hsumHS : IsHilbertSchmidtKernel μ (fun x y => ∑ i ∈ s, K i x y) := by
    rw [IsHilbertSchmidtKernel]
    have hfun : Function.uncurry (fun x y => ∑ i ∈ s, K i x y) =
        (fun p : X × X => ∑ i ∈ s, g i p) := by
      funext p; simp [hgdef, Function.uncurry]
    rw [hfun]
    exact hgsum
  have hnorm_eq : kernelHSNorm μ (fun x y => ∑ i ∈ s, K i x y) =
      ENNReal.toReal (eLpNorm (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ)) := by
    have h := kernelHSNorm_eq_toReal_eLpNorm_curried hsumHS
    simpa only [hgdef] using h
  have hSq : kernelHSNormSq μ (fun x y => ∑ i ∈ s, K i x y) =
      (ENNReal.toReal (eLpNorm (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ))) ^ 2 := by
    rw [← kernelHSNorm_sq, hnorm_eq]
  rw [hSq]
  have htriangle : eLpNorm (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ) ≤
      ∑ i ∈ s, eLpNorm (g i) 2 (μ.prod μ) := by
    have h := eLpNorm_sum_le (μ := μ.prod μ) (s := s) (f := g) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfun : (fun p : X × X => ∑ i ∈ s, g i p) = (∑ i ∈ s, g i) := by
      funext p; simp [Finset.sum_apply]
    rw [hfun]
    exact h
  have hsum_ne : (∑ i ∈ s, eLpNorm (g i) 2 (μ.prod μ)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr (fun i hi => (hgi i hi).eLpNorm_lt_top)).ne
  have htoReal : ENNReal.toReal
        (eLpNorm (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ)) ≤
      ∑ i ∈ s, kernelHSNorm μ (K i) := by
    calc ENNReal.toReal (eLpNorm (fun p : X × X => ∑ i ∈ s, g i p) 2 (μ.prod μ))
        ≤ ENNReal.toReal (∑ i ∈ s, eLpNorm (g i) 2 (μ.prod μ)) :=
          ENNReal.toReal_mono hsum_ne htriangle
      _ = ∑ i ∈ s, ENNReal.toReal (eLpNorm (g i) 2 (μ.prod μ)) :=
          ENNReal.toReal_sum (fun i hi => (hgi i hi).eLpNorm_ne_top)
      _ = ∑ i ∈ s, kernelHSNorm μ (K i) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          exact (kernelHSNorm_eq_toReal_eLpNorm_curried (hgi i hi)).symm
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2

/-- Pointwise limits of partial sums of Hilbert--Schmidt kernels with summable
norm bounds are Hilbert--Schmidt, with the norm bounded by the sum of the
bounds. -/
theorem isHilbertSchmidtKernel_of_ae_tendsto_finset {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} {Kn : ℕ → X → X → ℝ}
    (hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ))
    (hKn : ∀ n, IsHilbertSchmidtKernel μ (Kn n))
    (hsum : Summable fun n => kernelHSNorm μ (Kn n))
    (hlim : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, Kn n p.1 p.2) atTop (𝓝 (K p.1 p.2))) :
    IsHilbertSchmidtKernel μ K ∧
      kernelHSNorm μ K ≤ ∑' n, kernelHSNorm μ (Kn n) := by
  classical
  set S : ℝ := ∑' n, kernelHSNorm μ (Kn n) with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun n => kernelHSNorm_nonneg μ (Kn n)
  set SN : ℕ → X → X → ℝ := fun N x y => ∑ n ∈ Finset.range N, Kn n x y with hSNdef
  have hSN_HS : ∀ N, IsHilbertSchmidtKernel μ (SN N) := by
    intro N
    have h := memLp_finsetSum (Finset.range N)
      (fun n _ => (hKn n : MemLp (Function.uncurry (Kn n)) 2 (μ.prod μ)))
    rw [IsHilbertSchmidtKernel]
    have hfun : Function.uncurry (SN N) =
        (fun p : X × X => ∑ n ∈ Finset.range N, Kn n p.1 p.2) := by
      funext p; simp [hSNdef, Function.uncurry]
    rw [hfun]
    simpa only [Function.uncurry] using h
  have hSN_bound : ∀ N, kernelHSNormSq μ (SN N) ≤ S ^ 2 := by
    intro N
    have h1 := kernelHSNormSq_finset_sum_le (μ := μ) (Finset.range N)
      (K := Kn) (fun n _ => hKn n)
    have h2 : ∑ n ∈ Finset.range N, kernelHSNorm μ (Kn n) ≤ S :=
      hsum.sum_le_tsum (Finset.range N) (fun n _ => kernelHSNorm_nonneg μ (Kn n))
    have h3 : 0 ≤ ∑ n ∈ Finset.range N, kernelHSNorm μ (Kn n) :=
      Finset.sum_nonneg fun n _ => kernelHSNorm_nonneg μ (Kn n)
    exact h1.trans (pow_le_pow_left₀ h3 h2 2)
  have hSN_lint : ∀ N,
      (∫⁻ p : X × X, ENNReal.ofReal (SN N p.1 p.2 ^ 2) ∂(μ.prod μ)) =
        ENNReal.ofReal (kernelHSNormSq μ (SN N)) := by
    intro N
    have hint : Integrable (fun p : X × X => SN N p.1 p.2 ^ 2) (μ.prod μ) := by
      simpa [Function.uncurry] using (hSN_HS N).integrable_sq
    rw [kernelHSNormSq]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun p => sq_nonneg _)).symm
  have hmeas_f : ∀ N,
      AEMeasurable (fun p : X × X => ENNReal.ofReal (SN N p.1 p.2 ^ 2)) (μ.prod μ) := by
    intro N
    have hm : AEMeasurable (fun p : X × X => SN N p.1 p.2) (μ.prod μ) :=
      (hSN_HS N).aemeasurable
    exact (hm.pow_const 2).ennreal_ofReal
  have hlim_ae : ∀ᵐ p ∂(μ.prod μ),
      liminf (fun N => ENNReal.ofReal (SN N p.1 p.2 ^ 2)) atTop =
        ENNReal.ofReal (K p.1 p.2 ^ 2) := by
    filter_upwards [hlim] with p hp
    have hsq : Tendsto (fun N => SN N p.1 p.2 ^ 2) atTop (𝓝 (K p.1 p.2 ^ 2)) :=
      hp.pow 2
    have hof : Tendsto (fun N => ENNReal.ofReal (SN N p.1 p.2 ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (K p.1 p.2 ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hsq
    exact hof.liminf_eq
  have hFatou : ∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (S ^ 2) := by
    have hf := lintegral_liminf_le' (μ := μ.prod μ) (u := atTop)
      (f := fun N p => ENNReal.ofReal (SN N p.1 p.2 ^ 2)) hmeas_f
    have hcongr : ∫⁻ p : X × X,
          liminf (fun N => ENNReal.ofReal (SN N p.1 p.2 ^ 2)) atTop ∂(μ.prod μ)
        = ∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ) :=
      lintegral_congr_ae hlim_ae
    rw [hcongr] at hf
    have hbdd : ∀ N,
        (∫⁻ p : X × X, ENNReal.ofReal (SN N p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤
          ENNReal.ofReal (S ^ 2) := by
      intro N
      rw [hSN_lint N]
      exact ENNReal.ofReal_le_ofReal (hSN_bound N)
    have hliminf_le :
        liminf (fun N => ∫⁻ p : X × X,
          ENNReal.ofReal (SN N p.1 p.2 ^ 2) ∂(μ.prod μ)) atTop ≤
          ENNReal.ofReal (S ^ 2) :=
      liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbdd).frequently
    exact hf.trans hliminf_le
  have hKint : IsHilbertSchmidtKernel μ K := by
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
      hK_meas.aestronglyMeasurable
    rw [IsHilbertSchmidtKernel, memLp_two_iff_integrable_sq hmeas]
    refine ⟨hmeas.pow 2, ?_⟩
    change HasFiniteIntegral (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ)
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun p : X × X => sq_nonneg (K p.1 p.2))]
    exact lt_of_le_of_lt hFatou ENNReal.ofReal_lt_top
  refine ⟨hKint, ?_⟩
  have hintK : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hKint.integrable_sq
  have hSq : kernelHSNormSq μ K =
      ENNReal.toReal (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ)) := by
    rw [kernelHSNormSq]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => sq_nonneg _)
      hintK.aestronglyMeasurable
  rw [kernelHSNorm, hSq]
  have hle : ENNReal.toReal
        (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤ S ^ 2 := by
    calc ENNReal.toReal (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ))
        ≤ ENNReal.toReal (ENNReal.ofReal (S ^ 2)) :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hFatou
      _ = S ^ 2 := ENNReal.toReal_ofReal (sq_nonneg S)
  calc Real.sqrt (ENNReal.toReal (∫⁻ p : X × X, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂(μ.prod μ)))
      ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hle
    _ = S := Real.sqrt_sq hS0

set_option linter.unusedVariables false in
/-- Dyadic shell summation at the kernel level: a base kernel plus a series of
shell kernels with geometric bounds `B * 2^{-j d}` (`d > 0`) has
Hilbert--Schmidt norm at most `B0 + B / (1 - 2^{-d})`. -/
theorem isHilbertSchmidtKernel_of_dyadic_decomp {μ : Measure X} [IsFiniteMeasure μ]
    {K K0 : X → X → ℝ} {Kj : ℕ → X → X → ℝ} {B0 B d : ℝ}
    (hB0 : 0 ≤ B0) (hB : 0 ≤ B) (hd : 0 < d)
    (hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ))
    (hK0 : IsHilbertSchmidtKernel μ K0) (hK0n : kernelHSNorm μ K0 ≤ B0)
    (hKj : ∀ j, IsHilbertSchmidtKernel μ (Kj j))
    (hKjn : ∀ j, kernelHSNorm μ (Kj j) ≤ B * (2 : ℝ) ^ (-(j : ℝ) * d))
    (hlim : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun N => K0 p.1 p.2 + ∑ j ∈ Finset.range N, Kj j p.1 p.2) atTop
        (𝓝 (K p.1 p.2))) :
    IsHilbertSchmidtKernel μ K ∧
      kernelHSNorm μ K ≤ B0 + B * (1 - (2 : ℝ) ^ (-d))⁻¹ := by
  classical
  set r : ℝ := (2 : ℝ) ^ (-d) with hrdef
  have hr0 : 0 ≤ r := le_of_lt (Real.rpow_pos_of_pos (by norm_num) (-d))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrpow : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ) * d) = r ^ j := by
    intro j
    have h1 : (-(j : ℝ) * d) = (-d) * (j : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hgeom : Summable fun j : ℕ => B * r ^ j :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  have hKj_summable : Summable fun j : ℕ => kernelHSNorm μ (Kj j) := by
    refine Summable.of_nonneg_of_le (fun j => kernelHSNorm_nonneg μ (Kj j))
      (fun j => ?_) hgeom
    calc kernelHSNorm μ (Kj j) ≤ B * (2 : ℝ) ^ (-(j : ℝ) * d) := hKjn j
      _ = B * r ^ j := by rw [hrpow j]
  have htsum_le : ∑' j : ℕ, kernelHSNorm μ (Kj j) ≤ B * (1 - r)⁻¹ := by
    calc ∑' j : ℕ, kernelHSNorm μ (Kj j)
        ≤ ∑' j : ℕ, B * r ^ j :=
          hKj_summable.tsum_le_tsum (fun j => by rw [← hrpow j]; exact hKjn j) hgeom
      _ = B * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  let Kn' : ℕ → X → X → ℝ := fun n => Nat.casesOn n K0 (fun k => Kj k)
  have hKn'0 : Kn' 0 = K0 := rfl
  have hKn'succ : ∀ k : ℕ, Kn' (k + 1) = Kj k := fun k => rfl
  have hsum' : Summable fun n : ℕ => kernelHSNorm μ (Kn' n) := by
    have hshift : Summable fun n : ℕ => kernelHSNorm μ (Kn' (n + 1)) := by
      simpa only [hKn'succ] using hKj_summable
    exact (summable_nat_add_iff 1).mp hshift
  have htsum' : ∑' n : ℕ, kernelHSNorm μ (Kn' n) ≤ B0 + B * (1 - r)⁻¹ := by
    rw [hsum'.tsum_eq_zero_add]
    have h0 : kernelHSNorm μ (Kn' 0) ≤ B0 := by
      simpa only [hKn'0] using hK0n
    have hshift_tsum : ∑' n : ℕ, kernelHSNorm μ (Kn' (n + 1)) =
        ∑' n : ℕ, kernelHSNorm μ (Kj n) := by
      apply tsum_congr
      intro n
      rw [hKn'succ]
    rw [hshift_tsum]
    exact add_le_add h0 htsum_le
  have hlim' : ∀ᵐ p ∂(μ.prod μ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, Kn' n p.1 p.2) atTop
        (𝓝 (K p.1 p.2)) := by
    filter_upwards [hlim] with p hp
    have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun n => ⟨n + 1, fun N hN => by omega⟩
    have hcomp := hp.comp hsub
    have hEq : (fun N : ℕ => ∑ n ∈ Finset.range N, Kn' n p.1 p.2) =ᶠ[atTop]
        (fun N : ℕ => K0 p.1 p.2 + ∑ j ∈ Finset.range (N - 1), Kj j p.1 p.2) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun N hN => hN⟩] with N hN
      obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      rw [Nat.succ_sub_one]
      rw [Finset.sum_range_succ', add_comm]
      simp only [hKn'0, hKn'succ]
    exact Filter.Tendsto.congr' hEq.symm hcomp
  have hmain := isHilbertSchmidtKernel_of_ae_tendsto_finset hK_meas
    (fun n => by
      change IsHilbertSchmidtKernel μ (Nat.casesOn n K0 (fun k => Kj k))
      cases n with
      | zero => exact hK0
      | succ k => exact hKj k)
    hsum' hlim'
  exact ⟨hmain.1, hmain.2.trans htsum'⟩

end RieszChaos.ProofsB
