module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import RieszChaos.ProofsB.SoftReverse.RvsGauLaw
public import RieszChaos.ProofsB.SoftReverse.RvsNormalLimit
public import RieszChaos.ProofsB.SoftReverse.RvsTruncScale
public import RieszChaos.ProofsB.SoftReverse.RvsValTrunc
public import RieszChaos.ProofsB.SoftReverse.RvsValRepl
public import RieszChaos.ProofsB.SoftReverse.RvsValLevy
public import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set RieszChaos.Concentration
open scoped NNReal

namespace RieszChaos.ProofsB

/-- The variance `4 a²` of the limiting quadratic form, as a non-negative real. -/
abbrev rvsValV (a : ℝ) : ℝ≥0 := ⟨4 * a ^ 2, by positivity⟩

lemma rvsValV_coe (a : ℝ) : ((rvsValV a : ℝ≥0) : ℝ) = 4 * a ^ 2 := rfl

/-- Measurability of the normalised form on the product space. -/
lemma rvsVal_form_meas {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Measurable (fun x : Fin N → RvsV m => rvsForm h Finset.univ x) :=
  (Continuous.measurable (by unfold rvsForm; fun_prop))

/-- Measurability of the quadratic form on `RvsV m`. -/
lemma rvsVal_quad_meas {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) :
    Measurable (fun y : RvsV m => rvsQuad h y) :=
  (Continuous.measurable (by unfold rvsQuad; fun_prop))

/-- The law `N(a², v/2)` pulled back along `x ↦ a² + √2 a x` is the standard Gaussian. -/
lemma rvsVal_gauss_target (a : ℝ) (ha : 0 ≤ a) (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ x, F x ∂(gaussianReal (a ^ 2) (rvsValV a / 2))
      = ∫ x, F (a ^ 2 + Real.sqrt 2 * a * x) ∂(gaussianReal 0 1) := by
  have hcomp : (fun x : ℝ => a ^ 2 + Real.sqrt 2 * a * x)
      = (fun y : ℝ => y + a ^ 2) ∘ (fun x : ℝ => Real.sqrt 2 * a * x) := by
    funext x
    simp only [Function.comp_apply]
    ring
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => a ^ 2 + Real.sqrt 2 * a * x)
      = gaussianReal (a ^ 2) (rvsValV a / 2) := by
    rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun y : ℝ => y + a ^ 2)
      (by fun_prop : Measurable fun x : ℝ => Real.sqrt 2 * a * x),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mk, NNReal.coe_div, rvsValV_coe, NNReal.coe_ofNat, mul_one]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
  rw [← hmap, integral_map
    (by fun_prop : Measurable fun x : ℝ => a ^ 2 + Real.sqrt 2 * a * x).aemeasurable
    hF.aestronglyMeasurable]

/-- **Theorem 1 (`rvs_val_fin`).** Under the Repl hypothesis the truncated integral `I j`
converges to `2 Φ(a/√2) − 1`. -/
theorem rvs_val_fin (m k : ℕ → ℕ) (P : (j : ℕ) → Measure (RvsV (m j)))
    [∀ j, IsProbabilityMeasure (P j)] (hk : ∀ j, 1 ≤ k j)
    (hp : (j : ℕ) → RvsV (m j) →L[ℝ] RvsV (m j)) (hps : ∀ j, (hp j).toLinearMap.IsSymmetric)
    (A : ℕ → ℝ) (hA : ∀ j, 1 ≤ A j) (hAinf : Tendsto A atTop atTop)
    (a : ℝ) (ha : 0 ≤ a)
    (hop : Tendsto (fun j => ‖hp j‖) atTop (𝓝 0))
    (hHS : Tendsto (fun j => rvsHS (hp j)) atTop (𝓝 (4 * a ^ 2)))
    (hRepl : ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ →
      (∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ, ‖iteratedFDeriv ℝ i ψ x‖ ≤ K) →
      Tendsto (fun j => ∫ x, ψ (rvsForm (hp j) Finset.univ x)
          ∂(Measure.pi fun _ : Fin (k j) => P j)
        - ∫ y, ψ (rvsQuad (hp j) y) ∂(rvsGamma (m j))) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, max (1 - rvsTruncGA (A j)
        (-rvsM (hp j) - rvsForm (hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (k j) => P j)) atTop
      (𝓝 (2 * standardNormalCDF (a / Real.sqrt 2) - 1)) := by
  have hv : Tendsto (fun j => rvsHS (hp j)) atTop (𝓝 ((rvsValV a : ℝ≥0) : ℝ)) := by
    rw [rvsValV_coe]; exact hHS
  have hQ := rvs_gauss_law_quad hp hps (rvsValV a) hop hv
  have hQchar : ∀ t : ℝ, Tendsto (fun j => charFun ((rvsGamma (m j)).map (rvsQuad (hp j))) t)
      atTop (𝓝 (charFun (gaussianReal 0 (rvsValV a / 2)) t)) := by
    intro t
    have h1 := hQ.tendsto_charFun t
    rw [Measure.map_id] at h1
    exact h1
  have hlim : ∀ t : ℝ, Tendsto (fun j => charFun
      ((Measure.pi fun _ : Fin (k j) => P j).map (fun x => rvsForm (hp j) Finset.univ x)) t)
      atTop (𝓝 (charFun (gaussianReal 0 (rvsValV a / 2)) t)) := by
    intro t
    have hd := rvsVal_charFun_sub (fun j => Measure.pi fun _ : Fin (k j) => P j)
      (fun j => rvsGamma (m j)) (fun j x => rvsForm (hp j) Finset.univ x)
      (fun j => rvsQuad (hp j)) (fun j => rvsVal_form_meas (hp j))
      (fun j => rvsVal_quad_meas (hp j)) (fun ψ hψ hK => hRepl ψ hψ hK) t
    have h2 := hd.add (hQchar t)
    simpa using h2
  have hM := rvs_gauss_law_M hp hps (rvsValV a) hop hv
  have hc : ((rvsValV a : ℝ≥0) : ℝ) / 4 = a ^ 2 := by rw [rvsValV_coe]; ring
  rw [hc] at hM
  have hweak : ∀ h : ℝ → ℝ, Continuous h → (∃ C, ∀ y, |h y| ≤ C) →
      Tendsto (fun j => ∫ ω, h (Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω))
        ∂(Measure.pi fun _ : Fin (k j) => P j)) atTop
        (𝓝 (∫ x, h (Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) ∂(gaussianReal 0 1))) := by
    rintro h hcont ⟨C, hC⟩
    have hF : Continuous fun y : ℝ => h (Real.exp (-y)) :=
      hcont.comp (Real.continuous_exp.comp continuous_neg)
    have hG := rvsVal_weak_conv (fun j => Measure.pi fun _ : Fin (k j) => P j)
      (fun j x => rvsForm (hp j) Finset.univ x) (fun j => rvsVal_form_meas (hp j))
      (fun j => rvsM (hp j)) (a ^ 2) (rvsValV a / 2) hM hlim
      (fun y => h (Real.exp (-y))) hF C (fun y => by rw [Real.norm_eq_abs]; exact hC _)
    have hfun : ∀ j, ∫ ω, h (Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω))
        ∂(Measure.pi fun _ : Fin (k j) => P j)
        = ∫ ω, (fun y => h (Real.exp (-y))) (rvsForm (hp j) Finset.univ ω + rvsM (hp j))
          ∂(Measure.pi fun _ : Fin (k j) => P j) := by
      intro j
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      congr 2
      ring
    have hlimEq : ∫ x, (fun y => h (Real.exp (-y))) x ∂(gaussianReal (a ^ 2) (rvsValV a / 2))
        = ∫ x, h (Real.exp (-a ^ 2 - Real.sqrt 2 * a * x)) ∂(gaussianReal 0 1) := by
      rw [rvsVal_gauss_target a ha (fun y => h (Real.exp (-y))) hF]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      congr 2
      ring
    rw [← hlimEq]
    exact Tendsto.congr (fun j => (hfun j).symm) hG
  have hfin := rvs_normal_limit (fun j => Measure.pi fun _ : Fin (k j) => P j)
    (fun j ω => Real.exp (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω))
    (fun j ω => (Real.exp_pos _).le) a ha hweak
  refine Tendsto.congr (fun j => ?_) hfin
  exact integral_congr_ae (ae_of_all _ fun ω =>
    (rvsVal_trunc_max_eq (hA j) (-rvsM (hp j) - rvsForm (hp j) Finset.univ ω)).symm)

end RieszChaos.ProofsB
