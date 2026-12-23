module

public import VPFPChaos.Infra.Dynkin.Moments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

/-!
# The Gaussian shift (Cameron-Martin for one step)

Blueprint `harness/blueprint/GIRSANOV.md`, G1: for a vector `δ` of `N` particle velocities and a
bounded measurable `H`, the tilt `exp(-⟨δ,x⟩ - h|δ|²/2)` of the Gaussian `γ_h = N(0, h I)` on
`(ℝ³)^N` shifts the argument by `hδ`:
`∫ exp(-⟨δ,x⟩ - h|δ|²/2) H(x + hδ) dγ_h(x) = ∫ H dγ_h`.

The proof stays with probability measures. A product of Gaussians with means `-hδ_{ia}` is the
product of the centred Gaussians reweighted by the product of the exponential tilts
(`pi_withDensity_prob`, `gaussianReal_neg_shift`); translating by `hδ` brings it back to the
centred product (`gaussianReal_map_add_const`).

Main declarations: `pi_withDensity_prob`, `gaussianReal_neg_shift`, `gauss_shift`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin
open scoped NNReal ENNReal

section density

/-- The density of a product of probability measures: the product of the densities is the density
of the product measure (the factors are probability measures, so the product formula for
`lintegral` applies). -/
theorem pi_withDensity_prob {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, β i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, IsFiniteMeasure ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i))
      = (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpt : ∀ x : (∀ i, β i),
      (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x
        = ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 hx)]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i) _).symm
    · simp only [not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      rw [Set.indicator_of_notMem (fun h => hj (Set.mem_univ_pi.1 h j))]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
  have hind : iIndepFun (fun i (x : ∀ i, β i) => (s i).indicator (f i) (x i)) (Measure.pi μ) :=
    iIndepFun_pi (X := fun i => (s i).indicator (f i))
      (fun i => ((hf i).indicator (hs i)).aemeasurable)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hpt]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  calc ∫⁻ ω, (s i).indicator (f i) (ω i) ∂(Measure.pi μ)
      = ∫⁻ x, (s i).indicator (f i) x ∂((Measure.pi μ).map (Function.eval i)) :=
        (lintegral_map ((hf i).indicator (hs i)) (measurable_pi_apply i)).symm
    _ = ∫⁻ x, (s i).indicator (f i) x ∂(μ i) := by
        rw [(measurePreserving_eval μ i).map_eq]

/-- The one-dimensional tilt: the Gaussian with mean `-hd` and variance `h` is the centred
Gaussian reweighted by `exp(-dt - hd²/2)`. -/
theorem gaussianPDFReal_neg_shift (h : ℝ≥0) (hh : h ≠ 0) (d t : ℝ) :
    gaussianPDFReal (-((h : ℝ) * d)) h t
      = gaussianPDFReal 0 h t * Real.exp (-(d * t) - (h : ℝ) / 2 * d ^ 2) := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  unfold gaussianPDFReal
  have key : -(t - -((h : ℝ) * d)) ^ 2 / (2 * (h : ℝ))
      = -(t - 0) ^ 2 / (2 * (h : ℝ)) + (-(d * t) - (h : ℝ) / 2 * d ^ 2) := by
    field_simp
    ring
  rw [key, Real.exp_add]
  ring

/-- The Gaussian with mean `-hd` and variance `h` as a reweighting of the centred Gaussian. -/
theorem gaussianReal_neg_shift (h : ℝ≥0) (hh : h ≠ 0) (d : ℝ) :
    gaussianReal (-((h : ℝ) * d)) h
      = (gaussianReal 0 h).withDensity
          (fun t => ENNReal.ofReal (Real.exp (-(d * t) - (h : ℝ) / 2 * d ^ 2))) := by
  have hR : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(d * t) - (h : ℝ) / 2 * d ^ 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [gaussianReal_of_var_ne_zero _ hh, gaussianReal_of_var_ne_zero 0 hh,
    ← withDensity_mul _ (measurable_gaussianPDF 0 h) hR]
  congr 1
  funext t
  simp only [Pi.mul_apply]
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 h t), gaussianPDFReal_neg_shift h hh d t]

/-- Product of the exponential tilts over the coordinates, as one exponential. -/
theorem prod_ofReal_exp {N : ℕ} (e : Fin N → Fin 3 → ℝ) :
    ∏ i, ∏ a, ENNReal.ofReal (Real.exp (e i a))
      = ENNReal.ofReal (Real.exp (∑ i, ∑ a, e i a)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun a _ => (Real.exp_pos _).le)]

/-- Measurability of the exponential tilt as a density. -/
theorem measurable_tilt (d c : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(d * t) - c))) :=
  ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((measurable_const.mul measurable_id).neg).sub measurable_const))

/-- The reweighted Gaussian is a probability measure (the tilt is a Gaussian). -/
theorem isFiniteMeasure_gaussian_tilt (h : ℝ≥0) (hh : h ≠ 0) (d : ℝ) :
    IsFiniteMeasure ((gaussianReal 0 h).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-(d * t) - (h : ℝ) / 2 * d ^ 2)))) := by
  rw [← gaussianReal_neg_shift h hh d]
  infer_instance

end density

section gauss
variable {N : ℕ}

/-- **Gaussian shift** (Cameron-Martin for one step): for `δ` and bounded measurable `H`,
`∫ exp(-⟨δ,x⟩ - h|δ|²/2) H(x + hδ) dγ_h(x) = ∫ H dγ_h`, `γ_h = N(0, h I)` on `(ℝ³)^N`. -/
theorem gauss_shift (h : ℝ≥0) (hh : h ≠ 0) (δ : Fin N → Pos) {H : (Fin N → Pos) → ℝ}
    (hH : Measurable H) {B : ℝ} (hB : ∀ x, |H x| ≤ B) :
    ∫ x, Real.exp (-(∑ i, inner ℝ (δ i) (x i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * H (fun i => x i + (h : ℝ) • δ i) ∂(Measure.pi fun _ : Fin N => gaussPos h)
      = ∫ x, H x ∂(Measure.pi fun _ : Fin N => gaussPos h) := by
  -- coordinates: `T` puts the coordinates of `y` into the configuration space
  let T : (Fin N → Fin 3 → ℝ) → (Fin N → Pos) := fun y i => WithLp.toLp 2 (y i)
  have hTm : Measurable T :=
    measurable_pi_iff.2 fun i => (WithLp.measurable_toLp 2 _).comp (measurable_pi_apply i)
  let γ0 : Measure (Fin N → Fin 3 → ℝ) :=
    Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 3 => gaussianReal 0 h
  let cc : Fin N → Fin 3 → ℝ := fun i a => (h : ℝ) * δ i a
  let γc : Measure (Fin N → Fin 3 → ℝ) :=
    Measure.pi fun i : Fin N => Measure.pi fun a : Fin 3 => gaussianReal (-(cc i a)) h
  let Ebase : (Fin N → Fin 3 → ℝ) → ℝ :=
    fun y => ∑ i, ∑ a, (-(δ i a * y i a) - (h : ℝ) / 2 * δ i a ^ 2)
  -- the law of the configuration is the image of the coordinate Gaussian
  have hmu : Measure.pi (fun _ : Fin N => gaussPos h) = γ0.map T := by
    have hmp := Measure.pi_map_pi
      (μ := fun _ : Fin N => Measure.pi fun _ : Fin 3 => gaussianReal 0 h)
      (f := fun _ : Fin N => (WithLp.toLp 2 : (Fin 3 → ℝ) → Pos))
      (fun _ => (WithLp.measurable_toLp 2 _).aemeasurable)
    simp only [gaussPos_eq]
    exact hmp.symm
  -- the shifted Gaussian is the reweighted centred one
  have hinner : ∀ i : Fin N, Measure.pi (fun a : Fin 3 => gaussianReal (-(cc i a)) h)
      = (Measure.pi fun a : Fin 3 => gaussianReal 0 h).withDensity
          (fun v => ∏ a, ENNReal.ofReal (Real.exp (-(δ i a * v a) - (h : ℝ) / 2 * δ i a ^ 2))) := by
    intro i
    have hfun : (fun a : Fin 3 => gaussianReal (-(cc i a)) h)
        = fun a => (gaussianReal 0 h).withDensity
            (fun t => ENNReal.ofReal (Real.exp (-(δ i a * t) - (h : ℝ) / 2 * δ i a ^ 2))) :=
      funext fun a => gaussianReal_neg_shift h hh (δ i a)
    rw [hfun]
    have : ∀ a : Fin 3, IsFiniteMeasure ((gaussianReal 0 h).withDensity
        (fun t => ENNReal.ofReal (Real.exp (-(δ i a * t) - (h : ℝ) / 2 * δ i a ^ 2)))) :=
      fun a => isFiniteMeasure_gaussian_tilt h hh (δ i a)
    exact pi_withDensity_prob (fun _ : Fin 3 => gaussianReal 0 h)
      (fun a t => ENNReal.ofReal (Real.exp (-(δ i a * t) - (h : ℝ) / 2 * δ i a ^ 2)))
      (fun a => measurable_tilt (δ i a) _)
  -- the shifted product Gaussian is the centred one reweighted by `exp(Ebase)`
  have hdens : γc = γ0.withDensity (fun y => ENNReal.ofReal (Real.exp (Ebase y))) := by
    have houter : γc = Measure.pi (fun i : Fin N =>
        (Measure.pi fun a : Fin 3 => gaussianReal 0 h).withDensity
          (fun v => ∏ a, ENNReal.ofReal (Real.exp (-(δ i a * v a) - (h : ℝ) / 2 * δ i a ^ 2)))) := by
      show Measure.pi _ = _
      congr 1
      funext i
      exact hinner i
    rw [houter]
    have : ∀ i : Fin N, IsFiniteMeasure ((Measure.pi fun a : Fin 3 => gaussianReal 0 h).withDensity
        (fun v => ∏ a, ENNReal.ofReal (Real.exp (-(δ i a * v a) - (h : ℝ) / 2 * δ i a ^ 2)))) :=
      fun i => by rw [← hinner i]; infer_instance
    refine (pi_withDensity_prob (fun _ : Fin N => Measure.pi fun a : Fin 3 => gaussianReal 0 h)
      (fun i v => ∏ a, ENNReal.ofReal (Real.exp (-(δ i a * v a) - (h : ℝ) / 2 * δ i a ^ 2)))
      (fun i => Finset.measurable_prod _ fun a _ =>
        (measurable_tilt (δ i a) _).comp (measurable_pi_apply a))).trans ?_
    congr 1
    funext y
    exact prod_ofReal_exp (fun i a => -(δ i a * y i a) - (h : ℝ) / 2 * δ i a ^ 2)
  -- translating the shifted product Gaussian by `cc` gives the centred one
  have htrans : γc.map (fun y : Fin N → Fin 3 → ℝ => fun i a => y i a + cc i a) = γ0 := by
    show (Measure.pi fun i : Fin N => Measure.pi fun a : Fin 3 =>
        gaussianReal (-(cc i a)) h).map _ = Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin 3 =>
          gaussianReal 0 h
    rw [Measure.pi_map_pi (f := fun i (v : Fin 3 → ℝ) => fun a => v a + cc i a)
      (fun i => (by fun_prop : Measurable fun v : Fin 3 → ℝ => fun a => v a + cc i a).aemeasurable)]
    congr 1
    funext i
    rw [Measure.pi_map_pi (f := fun a (x : ℝ) => x + cc i a)
      (fun a => (measurable_id.add_const _).aemeasurable)]
    congr 1
    funext a
    rw [gaussianReal_map_add_const, neg_add_cancel]
  -- pointwise identities
  have hK0 : ∀ y : Fin N → Fin 3 → ℝ,
      Real.exp (-(∑ i, inner ℝ (δ i) (T y i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2) = Real.exp (Ebase y) := by
    intro y
    congr 1
    simp only [Ebase, T, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_neg_distrib, RCLike.inner_apply,
      conj_trivial]
    simp only [mul_comm (y _ _)]
  have hK2 : ∀ y : Fin N → Fin 3 → ℝ,
      (fun i => T y i + (h : ℝ) • δ i) = T (fun i a => y i a + cc i a) := by
    intro y
    funext i
    ext a
    simp [T, cc]
  have hτ : Measurable (fun y : Fin N → Fin 3 → ℝ => fun i a => y i a + cc i a) := by
    fun_prop
  have hHT : Measurable (fun y : Fin N → Fin 3 → ℝ => H (T y)) := hH.comp hTm
  have hEc : Measurable (fun x : Fin N → Pos => Real.exp (-(∑ i, inner ℝ (δ i) (x i))
      - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)) := by
    fun_prop
  have hshift : Measurable (fun x : Fin N → Pos => fun i => x i + (h : ℝ) • δ i) := by
    fun_prop
  have hHs : Measurable (fun x : Fin N → Pos => H (fun i => x i + (h : ℝ) • δ i)) :=
    hH.comp hshift
  have hF : Measurable (fun x : Fin N → Pos => Real.exp (-(∑ i, inner ℝ (δ i) (x i))
      - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2) * H (fun i => x i + (h : ℝ) • δ i)) := hEc.mul hHs
  rw [hmu, integral_map hTm.aemeasurable hF.aestronglyMeasurable,
    integral_map hTm.aemeasurable hH.aestronglyMeasurable]
  have hD : Measurable (fun y : Fin N → Fin 3 → ℝ => ENNReal.ofReal (Real.exp (Ebase y))) := by
    fun_prop
  calc ∫ y, Real.exp (-(∑ i, inner ℝ (δ i) (T y i)) - (h : ℝ) / 2 * ∑ i, ‖δ i‖ ^ 2)
        * H (fun i => T y i + (h : ℝ) • δ i) ∂γ0
      = ∫ y, Real.exp (Ebase y) * H (T (fun i a => y i a + cc i a)) ∂γ0 := by
        congr 1
        funext y
        rw [hK0 y, hK2 y]
    _ = ∫ y, H (T (fun i a => y i a + cc i a))
          ∂(γ0.withDensity (fun y => ENNReal.ofReal (Real.exp (Ebase y)))) := by
        rw [integral_withDensity_eq_integral_toReal_smul hD
          (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
        congr 1
        funext y
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    _ = ∫ y, H (T (fun i a => y i a + cc i a)) ∂γc := by rw [← hdens]
    _ = ∫ z, H (T z) ∂(γc.map (fun y : Fin N → Fin 3 → ℝ => fun i a => y i a + cc i a)) :=
        (integral_map hτ.aemeasurable hHT.aestronglyMeasurable).symm
    _ = ∫ z, H (T z) ∂γ0 := by rw [htrans]

end gauss

end VPFPChaos.Girsanov
