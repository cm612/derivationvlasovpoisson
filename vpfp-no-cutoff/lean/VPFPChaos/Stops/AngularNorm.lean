module

public import VPFPChaos.Stops.AngularBounds
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The `L^{p'}` norm of the incoming test function (`VPFP-rev1.tex` L692-708, item 23)

For `N ≥ 3`, `0 < r_* ≤ ‖z‖ ≤ r0 < 1/4`, `0 < λ ≤ λ₀`, `2cλ₀ ≤ 1`, the weighted integral `starInt`
of a function bounded by `K (1+|s|) r^{-7/8} G` (with `G = angGbd`) is at most `(C d²)^{256/255}` with
`C` depending only on `K, c, σ, λ₀, r₀`.

Proof outline. The integrand is bounded by `angWf`, the `u`-integral is done on the line
`u = -s e + w` (a rotation `T` of `ℝ³` with `T e₀ = z/|z|`), the transverse Gaussian gives
`Θ/r²`, the `s`-integral is finite uniformly in `λ ∈ [λ₀/2, λ₀]`, and the radial integral is
`∫_{B_{2r0}} |z|^{-738/255} dz < ∞` (Part A, `integrableOn_rpow_norm_ball`).
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory Real CoulombCutoff
open scoped ENNReal



/-- Splitting of `exp(λ a/(255 r))` for `r ∈ [r_*, 1]`: at most `e · r^{-1/255}`. -/
lemma exp_split_le {c lam lam0 : ℝ} {N : ℕ} {r : ℝ} (hc : 0 < c) (hl0 : lam ≤ lam0)
    (hcl : 2 * c * lam0 ≤ 1) (hN : 3 ≤ N) (hr : rStar N ≤ r) (hr1 : r ≤ 1) (hr0 : 0 < r) :
    Real.exp (lam * (2 * c / N) / (255 * r)) ≤ Real.exp 1 * r ^ (-(1 / 255 : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 1 < logN N := by
    unfold logN
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlogpos : 0 < logN N := by linarith
  have hcl' : lam * (2 * c) ≤ 1 := by nlinarith
  have hrs : 1 ≤ r * ((N : ℝ) * logN N) := by
    have h1 : rStar N = ((N : ℝ) * logN N)⁻¹ := rfl
    rw [h1] at hr
    have hpos : 0 < (N : ℝ) * logN N := by positivity
    rw [inv_le_iff_one_le_mul₀' hpos] at hr
    linarith [hr]
  -- the exponent is at most `y/255` with `y = 1/(N r)`
  have hx : lam * (2 * c / N) / (255 * r) = (lam * (2 * c)) * (1 / ((N : ℝ) * r)) / 255 := by
    field_simp
  have hy0 : 0 ≤ 1 / ((N : ℝ) * r) := by positivity
  have hxle : lam * (2 * c / N) / (255 * r) ≤ (1 / ((N : ℝ) * r)) / 255 := by
    rw [hx]
    have := mul_le_mul_of_nonneg_right hcl' hy0
    linarith
  have hr_rpow : 0 ≤ r ^ (-(1 / 255 : ℝ)) := Real.rpow_nonneg hr0.le _
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  rcases le_total 1 ((N : ℝ) * r) with h | h
  · -- case `N r ≥ 1`: exponent ≤ 1/255 ≤ 1 and `r^{-1/255} ≥ 1`
    have hy : 1 / ((N : ℝ) * r) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h
    have hex : Real.exp (lam * (2 * c / N) / (255 * r)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      linarith
    have h1 : 1 ≤ r ^ (-(1 / 255 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by norm_num)
    nlinarith
  · -- case `N r < 1`: exponent ≤ (log N)/255 and `N^{1/255} ≤ r^{-1/255}`
    have hyle : 1 / ((N : ℝ) * r) ≤ logN N := by
      rw [div_le_iff₀ (by positivity)]
      unfold logN at *
      nlinarith
    have hex1 : lam * (2 * c / N) / (255 * r) ≤ logN N * (1 / 255) := by
      have : (1 / ((N : ℝ) * r)) / 255 ≤ logN N / 255 := by
        apply div_le_div_of_nonneg_right hyle (by norm_num)
      have e2 : logN N / 255 = logN N * (1 / 255) := by ring
      linarith
    have hNpow : (N : ℝ) ^ (1 / 255 : ℝ) ≤ r ^ (-(1 / 255 : ℝ)) := by
      have h1 : (N : ℝ) ≤ r⁻¹ := by
        rw [← one_div]; exact (le_div_iff₀ hr0).mpr h
      calc (N : ℝ) ^ (1 / 255 : ℝ) ≤ (r⁻¹) ^ (1 / 255 : ℝ) :=
            Real.rpow_le_rpow hNpos.le h1 (by norm_num)
        _ = r ^ (-(1 / 255 : ℝ)) := by rw [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
    have hexp_eq : Real.exp (logN N * (1 / 255)) = (N : ℝ) ^ (1 / 255 : ℝ) := by
      rw [Real.rpow_def_of_pos hNpos]; rfl
    have hex : Real.exp (lam * (2 * c / N) / (255 * r)) ≤ (N : ℝ) ^ (1 / 255 : ℝ) := by
      rw [← hexp_eq]; exact Real.exp_le_exp.mpr hex1
    have : (N : ℝ) ^ (1 / 255 : ℝ) ≤ r ^ (-(1 / 255 : ℝ)) := hNpow
    nlinarith



lemma angH0_le_two_add (t : ℝ) : angH0 t ≤ 2 + |t| := by
  unfold angH0
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  have h2 : Real.smoothTransition (t - 1) * (t - 1) ≤ |t - 1| := by
    rcases le_total 0 (t - 1) with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have h3 : |t - 1| ≤ 1 + |t| := by
    have := abs_sub (t) (1 : ℝ)
    simp only [abs_one] at this
    linarith
  linarith

/-- `S(r,s) ≤ 2 + |s|` for `0 < r ≤ 1`. -/
lemma angS_le_two_add {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (s : ℝ) : angS r s ≤ 2 + |s| := by
  unfold angS
  have hg : 0 < r ^ angGamma := Real.rpow_pos_of_pos hr _
  have hg1 : r ^ angGamma ≤ 1 := Real.rpow_le_one hr.le hr1 (by unfold angGamma; norm_num)
  calc r ^ angGamma * angH0 (s / r ^ angGamma) ≤ r ^ angGamma * (2 + |s / r ^ angGamma|) :=
        mul_le_mul_of_nonneg_left (angH0_le_two_add _) hg.le
    _ = 2 * r ^ angGamma + |s| := by
        rw [abs_div, abs_of_pos hg]; field_simp
    _ ≤ 2 + |s| := by linarith

/-- Lower bound `Θ ≥ (8σ/3) r³/(2+|s|)`. -/
lemma angTheta_ge_lin {d σ r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hσ : 0 ≤ σ) :
    8 * σ / 3 * r ^ 3 / (2 + |s|) ≤ angTheta d σ r s := by
  unfold angTheta
  have hS := angS_pos hr s
  have hS2 := angS_le_two_add hr hr1 s
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  have h1 : 8 * σ / 3 * r ^ 3 / (2 + |s|) ≤ 8 * σ * r ^ 3 / (3 * angS r s) := by
    have h3 : 0 < 2 + |s| := by positivity
    rw [div_le_div_iff₀ h3 (by positivity)]
    have : 0 ≤ σ * r ^ 3 := by positivity
    nlinarith
  linarith

/-- The power bound `Θ^{-1/255} ≤ (8σ/3)^{-1/255} r^{-3/255} (2+|s|)^{1/255}`. -/
lemma angTheta_rpow_le {d σ r s : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hσ : 0 < σ) :
    angTheta d σ r s ^ (-(1 / 255 : ℝ)) ≤
      (8 * σ / 3) ^ (-(1 / 255 : ℝ)) * r ^ (-(3 / 255 : ℝ)) * (2 + |s|) ^ (1 / 255 : ℝ) := by
  have hY : 0 < 8 * σ / 3 * r ^ 3 / (2 + |s|) := by positivity
  have hle := angTheta_ge_lin (d := d) (s := s) hr hr1 hσ.le
  have h1 : angTheta d σ r s ^ (-(1 / 255 : ℝ)) ≤
      (8 * σ / 3 * r ^ 3 / (2 + |s|)) ^ (-(1 / 255 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hY hle (by norm_num)
  have h2 : (8 * σ / 3 * r ^ 3 / (2 + |s|)) ^ (-(1 / 255 : ℝ)) =
      (8 * σ / 3) ^ (-(1 / 255 : ℝ)) * (r ^ 3) ^ (-(1 / 255 : ℝ)) *
        (2 + |s|) ^ (1 / 255 : ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 + |s|)]
    rw [div_inv_eq_mul]
  have h3 : (r ^ 3) ^ (-(1 / 255 : ℝ)) = r ^ (-(3 / 255 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [h2, h3] at h1
  exact h1



/-- The planar Gaussian: `∫⁻ exp(-κ(x²+y²)) = π/κ`. -/
lemma lintegral_gauss2 {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-κ * (p.1 ^ 2 + p.2 ^ 2))) =
      ENNReal.ofReal (Real.pi / κ) := by
  have key : ∀ p : ℝ × ℝ, Real.exp (-κ * (p.1 ^ 2 + p.2 ^ 2)) =
      Real.exp (-κ * p.1 ^ 2) * Real.exp (-κ * p.2 ^ 2) := by
    intro p; rw [← Real.exp_add]; ring_nf
  simp_rw [key, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [Measure.volume_eq_prod]
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-κ * x ^ 2))) := by fun_prop
  rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable]
  have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-κ * x ^ 2)) = ENNReal.ofReal (Real.sqrt (Real.pi / κ)) := by
    rw [← integral_gaussian κ, ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hκ)]
    exact Filter.Eventually.of_forall fun x => (Real.exp_pos _).le
  rw [h1, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (div_nonneg Real.pi_pos.le hκ.le)]

/-- The `s`-integral: uniform finiteness of `∫ (1+|t|)^{257/255} exp(-λt²/510) dt` for `λ ≥ λ₀/2`. -/
lemma lintegral_s_finite {lam0 : ℝ} (hl0 : 0 < lam0) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ lam : ℝ, lam0 / 2 ≤ lam →
      ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510))
        ≤ ENNReal.ofReal Cs := by
  set β : ℝ := lam0 / 1020 with hβ
  have hβpos : 0 < β := by rw [hβ]; positivity
  set α : ℝ := 257 / 255 with hα
  have hαpos : 0 ≤ α := by rw [hα]; norm_num
  set g : ℝ → ℝ := fun t => Real.exp (α ^ 2 / (2 * β)) * Real.exp (-(β / 2) * t ^ 2) with hg
  have hgint : Integrable g := by
    apply Integrable.const_mul
    exact integrable_exp_neg_mul_sq (half_pos hβpos)
  refine ⟨∫ t, g t, integral_nonneg (fun t => by positivity), fun lam hlam => ?_⟩
  have hpt : ∀ t : ℝ, (1 + |t|) ^ α * Real.exp (-(lam * t ^ 2) / 510) ≤ g t := by
    intro t
    have h1 : (1 + |t|) ^ α ≤ Real.exp (α * |t|) := by
      calc (1 + |t|) ^ α ≤ (Real.exp |t|) ^ α :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |t|]) hαpos
        _ = Real.exp (α * |t|) := by rw [← Real.exp_mul]; ring_nf
    have h2 : Real.exp (-(lam * t ^ 2) / 510) ≤ Real.exp (-(β * t ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have : β * t ^ 2 ≤ lam * t ^ 2 / 510 := by
        rw [hβ]; nlinarith [sq_nonneg t]
      have e : -(lam * t ^ 2) / 510 = -(lam * t ^ 2 / 510) := by ring
      linarith
    have h3 : α * |t| ≤ β / 2 * t ^ 2 + α ^ 2 / (2 * β) := by
      have key : β / 2 * t ^ 2 + α ^ 2 / (2 * β) - α * |t| = (β * |t| - α) ^ 2 / (2 * β) := by
        rw [← sq_abs t]; field_simp; ring
      have : 0 ≤ (β * |t| - α) ^ 2 / (2 * β) := by positivity
      linarith
    have h4 : (1 + |t|) ^ α * Real.exp (-(lam * t ^ 2) / 510) ≤ Real.exp (α * |t|) * Real.exp (-(β * t ^ 2)) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    refine h4.trans ?_
    simp only [hg]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [h3]
  calc ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ α * Real.exp (-(lam * t ^ 2) / 510))
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal (g t) :=
        lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (hpt t))
    _ = ENNReal.ofReal (∫ t, g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgint
          (Filter.Eventually.of_forall fun t => by simp only [hg]; positivity)).symm




/-- Coordinates `(t, a, b) ↦ (t, a, b)` in `ℝ³` as a measure-preserving map from `ℝ × (ℝ × ℝ)`. -/
lemma measurePreserving_coords :
    MeasurePreserving
      (fun x : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![x.1, x.2.1, x.2.2] : Pos))
      (volume.prod (volume.prod volume)) volume := by
  set A : ℝ × (ℝ × ℝ) → (Fin 3 → ℝ) := fun x => ![x.1, x.2.1, x.2.2] with hA
  have hAeq : A = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ∘
      (Prod.map id (MeasurableEquiv.finTwoArrow).symm) := by
    funext x
    simp [hA, MeasurableEquiv.piFinSuccAbove]
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      (volume.prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (volume.prod volume)
      (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) :=
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).symm
  have h3 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      (volume.prod (volume.prod volume))
      (volume.prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod h2
  have h4 : MeasurePreserving A (volume.prod (volume.prod volume))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) := by
    rw [hAeq]
    exact h1.comp h3
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp h4

/-- Splitting of the Lebesgue integral over `ℝ³` into `t = first coordinate` and `(a, b)`. -/
lemma lintegral_coords (G : Pos → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ v, G v = ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, G (WithLp.toLp 2 ![t, p.1, p.2]) := by
  have hm := measurePreserving_coords
  have hΨ : Measurable (fun x : ℝ × (ℝ × ℝ) => (WithLp.toLp 2 ![x.1, x.2.1, x.2.2] : Pos)) :=
    hm.measurable
  calc ∫⁻ v, G v = ∫⁻ x, G (WithLp.toLp 2 ![x.1, x.2.1, x.2.2] : Pos)
        ∂(volume.prod (volume.prod volume)) := (hm.lintegral_comp hG).symm
    _ = ∫⁻ t, ∫⁻ p : ℝ × ℝ, G (WithLp.toLp 2 ![t, p.1, p.2]) ∂(volume.prod volume) := by
        rw [lintegral_prod]
        exact (hG.comp hΨ).aemeasurable

/-- For a unit vector `e` there is a linear isometry `T` with `T e₀ = e`. -/
lemma exists_isometry_single (e : Pos) (he : ‖e‖ = 1) :
    ∃ T : Pos ≃ₗᵢ[ℝ] Pos, T (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = e := by
  have h0 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos)‖ = ‖e‖ := by
    simp [he]
  exact ⟨Submodule.reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - e))ᗮ,
    Submodule.reflection_sub h0⟩

/-- Inner product and norm of the coordinate vector. -/
lemma inner_single_coords (t a b : ℝ) :
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (WithLp.toLp 2 ![t, a, b] : Pos) = t := by
  rw [EuclideanSpace.inner_single_left]
  simp

lemma norm_sq_coords (t a b : ℝ) :
    ‖(WithLp.toLp 2 ![t, a, b] : Pos)‖ ^ 2 = t ^ 2 + a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]



/-- The bound of the integrand: the pointwise majorant `|h|^{p'} e^{...}` in the variables `(r, s, q, ‖u‖)`
after dropping the nonnegative part of `‖u‖²`. -/
noncomputable def angWf (K lam a d σ r s q : ℝ) : ℝ :=
  K ^ (256 / 255 : ℝ) * (1 + |s|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
    * (d ^ 2 / angTheta d σ r s) ^ (256 / 255 : ℝ)
    * Real.exp (-q / (2 * angTheta d σ r s) * (256 / 255 : ℝ))
    * Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * s ^ 2) / 510)

/-- Pointwise bound of the integrand by `angWf`. -/
lemma pw_bound {x K lam a d σ r s q nu : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hd : d ≠ 0) (hσ : 0 ≤ σ)
    (hr : 0 < r) (hlam : 0 ≤ lam) (hsu : s ^ 2 ≤ nu)
    (hxb : x ≤ K * (1 + |s|) * ((r ^ (7 / 8 : ℝ))⁻¹) * angGbd d σ r s q) :
    x ^ (256 / 255 : ℝ) * Real.exp ((lam * a / r - lam * nu / 2) / 255) ≤
      angWf K lam a d σ r s q := by
  have hΘ : 0 < angTheta d σ r s := angTheta_pos hr hσ hd
  have hD : 0 ≤ d ^ 2 / angTheta d σ r s := div_nonneg (sq_nonneg d) hΘ.le
  have hA : 0 ≤ 1 + |s| := by positivity
  have hB : 0 ≤ (r ^ (7 / 8 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have hG : angGbd d σ r s q = d ^ 2 / angTheta d σ r s * Real.exp (-q / (2 * angTheta d σ r s)) := rfl
  have hEx : 0 ≤ Real.exp (-q / (2 * angTheta d σ r s)) := (Real.exp_pos _).le
  have hbn : 0 ≤ K * (1 + |s|) * ((r ^ (7 / 8 : ℝ))⁻¹) * angGbd d σ r s q := by
    rw [hG]; exact mul_nonneg (mul_nonneg (mul_nonneg hK hA) hB) (mul_nonneg hD hEx)
  have h1 : x ^ (256 / 255 : ℝ) ≤
      (K * (1 + |s|) * ((r ^ (7 / 8 : ℝ))⁻¹) * angGbd d σ r s q) ^ (256 / 255 : ℝ) :=
    Real.rpow_le_rpow hx hxb (by norm_num)
  have h2 : (K * (1 + |s|) * ((r ^ (7 / 8 : ℝ))⁻¹) * angGbd d σ r s q) ^ (256 / 255 : ℝ) =
      K ^ (256 / 255 : ℝ) * (1 + |s|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
        * (d ^ 2 / angTheta d σ r s) ^ (256 / 255 : ℝ)
        * Real.exp (-q / (2 * angTheta d σ r s) * (256 / 255 : ℝ)) := by
    rw [hG, Real.mul_rpow (mul_nonneg (mul_nonneg hK hA) hB) (mul_nonneg hD hEx),
      Real.mul_rpow (mul_nonneg hK hA) hB, Real.mul_rpow hK hA,
      Real.mul_rpow hD hEx, ← Real.exp_mul]
    ring
  have hWK : 0 ≤ K ^ (256 / 255 : ℝ) := Real.rpow_nonneg hK _
  have hW0 : 0 ≤ K ^ (256 / 255 : ℝ) * (1 + |s|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
        * (d ^ 2 / angTheta d σ r s) ^ (256 / 255 : ℝ)
        * Real.exp (-q / (2 * angTheta d σ r s) * (256 / 255 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hWK (Real.rpow_nonneg hA _))
      (Real.rpow_nonneg hB _)) (Real.rpow_nonneg hD _)) (Real.exp_pos _).le
  have hEr : 0 ≤ Real.exp (lam * a / (255 * r)) := (Real.exp_pos _).le
  have hE_split : Real.exp ((lam * a / r - lam * nu / 2) / 255) =
      Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * nu) / 510) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnu : Real.exp (-(lam * nu) / 510) ≤ Real.exp (-(lam * s ^ 2) / 510) := by
    apply Real.exp_le_exp.mpr
    have : lam * s ^ 2 ≤ lam * nu := mul_le_mul_of_nonneg_left hsu hlam
    linarith
  calc x ^ (256 / 255 : ℝ) * Real.exp ((lam * a / r - lam * nu / 2) / 255)
      = x ^ (256 / 255 : ℝ) * (Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * nu) / 510)) := by
        rw [hE_split]
    _ ≤ (K * (1 + |s|) * ((r ^ (7 / 8 : ℝ))⁻¹) * angGbd d σ r s q) ^ (256 / 255 : ℝ) *
          (Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * nu) / 510)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hEr (Real.exp_pos _).le)
    _ = (K ^ (256 / 255 : ℝ) * (1 + |s|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
        * (d ^ 2 / angTheta d σ r s) ^ (256 / 255 : ℝ)
        * Real.exp (-q / (2 * angTheta d σ r s) * (256 / 255 : ℝ))) *
          (Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * nu) / 510)) := by rw [h2]
    _ ≤ (K ^ (256 / 255 : ℝ) * (1 + |s|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
        * (d ^ 2 / angTheta d σ r s) ^ (256 / 255 : ℝ)
        * Real.exp (-q / (2 * angTheta d σ r s) * (256 / 255 : ℝ))) *
          (Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * s ^ 2) / 510)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnu hEr) hW0
    _ = angWf K lam a d σ r s q := by unfold angWf; ring


/-- The `t`-density after the transverse Gaussian has been integrated in the bound `angWf`. -/
noncomputable def angQt (K lam a d σ r t : ℝ) : ℝ :=
  K ^ (256 / 255 : ℝ) * (1 + |t|) ^ (256 / 255 : ℝ) * ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ)
    * (d ^ 2 / angTheta d σ r (-t)) ^ (256 / 255 : ℝ)
    * Real.exp (lam * a / (255 * r)) * Real.exp (-(lam * t ^ 2) / 510)

lemma angQt_nonneg {K lam a d σ r t : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hσ : 0 ≤ σ) (hd : d ≠ 0) :
    0 ≤ angQt K lam a d σ r t := by
  have hΘ : 0 < angTheta d σ r (-t) := angTheta_pos hr hσ hd
  have hB : 0 ≤ (r ^ (7 / 8 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have hD : 0 ≤ d ^ 2 / angTheta d σ r (-t) := div_nonneg (sq_nonneg d) hΘ.le
  unfold angQt
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK _)
    (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hB _)) (Real.rpow_nonneg hD _))
    (Real.exp_pos _).le) (Real.exp_pos _).le

/-- The fibre identity: on the line `s = -t`, `q = r²(a²+b²)`. -/
lemma angWf_fiber (K lam a d σ r t x y : ℝ) :
    angWf K lam a d σ r (-t) (r ^ 2 * (x ^ 2 + y ^ 2)) =
      angQt K lam a d σ r t *
        Real.exp (-(r ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ r (-t))) * (x ^ 2 + y ^ 2)) := by
  have he : Real.exp (-(r ^ 2 * (x ^ 2 + y ^ 2)) / (2 * angTheta d σ r (-t)) * (256 / 255 : ℝ)) =
      Real.exp (-(r ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ r (-t))) * (x ^ 2 + y ^ 2)) := by
    congr 1; ring
  unfold angWf angQt
  rw [abs_neg, neg_sq, he]
  ring

/-- The `t`-density times the transverse Gaussian constant, with the algebra of the exponents. -/
lemma angQt_mul_gauss {K lam a d σ r t : ℝ} (hK : 0 ≤ K) (hd : d ≠ 0) (hσ : 0 < σ) (hr : 0 < r)
    (hr1 : r ≤ 1) (hE : Real.exp (lam * a / (255 * r)) ≤ Real.exp 1 * r ^ (-(1 / 255 : ℝ))) :
    angQt K lam a d σ r t * (Real.pi / (r ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ r (-t)))) ≤
      K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) *
        r ^ (-(738 / 255 : ℝ)) * ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510)) := by
  set Θ := angTheta d σ r (-t) with hΘdef
  have hΘ : 0 < Θ := angTheta_pos hr hσ.le hd
  have hθb := angTheta_rpow_le (d := d) (σ := σ) (s := -t) hr hr1 hσ
  rw [abs_neg] at hθb
  have h2t : (2 + |t|) ^ (1 / 255 : ℝ) ≤ 2 ^ (1 / 255 : ℝ) * (1 + |t|) ^ (1 / 255 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by norm_num)
  have hθ' : Θ ^ (-(1 / 255 : ℝ)) ≤
      (8 * σ / 3) ^ (-(1 / 255 : ℝ)) * r ^ (-(3 / 255 : ℝ)) * (2 ^ (1 / 255 : ℝ) * (1 + |t|) ^ (1 / 255 : ℝ)) :=
    hθb.trans (mul_le_mul_of_nonneg_left h2t (by
      apply mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr.le _)))
  have hRpow : ((r ^ (7 / 8 : ℝ))⁻¹) ^ (256 / 255 : ℝ) = r ^ (-(224 / 255 : ℝ)) := by
    rw [Real.inv_rpow (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
      show (7 / 8 : ℝ) * (256 / 255) = 224 / 255 by norm_num, Real.rpow_neg hr.le]
  have hdpow : (d ^ 2 / Θ) ^ (256 / 255 : ℝ) * Θ = (d ^ 2) ^ (256 / 255 : ℝ) * Θ ^ (-(1 / 255 : ℝ)) := by
    rw [Real.div_rpow (sq_nonneg d) hΘ.le]
    have : Θ ^ (-(1 / 255 : ℝ)) = Θ / Θ ^ (256 / 255 : ℝ) := by
      rw [show (-(1 / 255) : ℝ) = 1 - 256 / 255 by norm_num, Real.rpow_sub hΘ, Real.rpow_one]
    rw [this]
    field_simp
  have hκ : Real.pi / (r ^ 2 * (256 / 255 : ℝ) / (2 * Θ)) =
      (2 * Real.pi / (256 / 255 : ℝ)) * Θ * (r ^ 2)⁻¹ := by
    field_simp
  have hrα : r ^ (-(738 / 255 : ℝ)) = r ^ (-(224 / 255 : ℝ)) * r ^ (-(1 / 255 : ℝ)) *
      r ^ (-(3 / 255 : ℝ)) * (r ^ 2)⁻¹ := by
    rw [show (r ^ 2)⁻¹ = r ^ (-(2 : ℝ)) by rw [Real.rpow_neg hr.le, Real.rpow_two],
      ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    · norm_num
  have hPsum : (1 + |t|) ^ (256 / 255 : ℝ) * (1 + |t|) ^ (1 / 255 : ℝ) = (1 + |t|) ^ (257 / 255 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hK1 : 0 ≤ K ^ (256 / 255 : ℝ) := Real.rpow_nonneg hK _
  have hLHS : angQt K lam a d σ r t * (Real.pi / (r ^ 2 * (256 / 255 : ℝ) / (2 * Θ))) =
      K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * r ^ (-(224 / 255 : ℝ)) *
        Real.exp (lam * a / (255 * r)) * (r ^ 2)⁻¹ * (1 + |t|) ^ (256 / 255 : ℝ) *
        ((d ^ 2) ^ (256 / 255 : ℝ) * Θ ^ (-(1 / 255 : ℝ))) * Real.exp (-(lam * t ^ 2) / 510) := by
    unfold angQt
    rw [hκ, ← hRpow, ← hdpow]
    ring
  rw [hLHS]
  have hA : 0 ≤ (d ^ 2) ^ (256 / 255 : ℝ) := Real.rpow_nonneg (sq_nonneg d) _
  have hmid : K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * r ^ (-(224 / 255 : ℝ)) *
        Real.exp (lam * a / (255 * r)) * (r ^ 2)⁻¹ * (1 + |t|) ^ (256 / 255 : ℝ) *
        ((d ^ 2) ^ (256 / 255 : ℝ) * Θ ^ (-(1 / 255 : ℝ))) * Real.exp (-(lam * t ^ 2) / 510) ≤
      K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * r ^ (-(224 / 255 : ℝ)) *
        (Real.exp 1 * r ^ (-(1 / 255 : ℝ))) * (r ^ 2)⁻¹ * (1 + |t|) ^ (256 / 255 : ℝ) *
        ((d ^ 2) ^ (256 / 255 : ℝ) * ((8 * σ / 3) ^ (-(1 / 255 : ℝ)) * r ^ (-(3 / 255 : ℝ)) *
          (2 ^ (1 / 255 : ℝ) * (1 + |t|) ^ (1 / 255 : ℝ)))) * Real.exp (-(lam * t ^ 2) / 510) := by
    gcongr
  calc _ ≤ _ := hmid
    _ = K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) *
        r ^ (-(738 / 255 : ℝ)) * ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510)) := by
      rw [hrα, ← hPsum]; ring



lemma measurable_angH0 : Measurable angH0 :=
  (contDiff_angH0 (n := (1 : ℕ∞))).continuous.measurable

lemma measurable_angWf (K lam a d σ : ℝ) :
    Measurable (fun x : ℝ × ℝ × ℝ => angWf K lam a d σ x.1 x.2.1 x.2.2) := by
  have hH := measurable_angH0
  unfold angWf angTheta angS angGamma
  fun_prop


/-- The transverse decomposition: `⟪z, T v⟫ = ‖z‖ t` and `‖Tv‖² = t² + a² + b²` for `v = (t,a,b)`. -/
lemma inner_T_coords {z : Pos} (hz : z ≠ 0) (T : Pos ≃ₗᵢ[ℝ] Pos)
    (hT : T (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = ‖z‖⁻¹ • z) (t a b : ℝ) :
    inner ℝ z (T (WithLp.toLp 2 ![t, a, b] : Pos)) = ‖z‖ * t := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzr : z = ‖z‖ • (‖z‖⁻¹ • z) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  conv_lhs => rw [hzr]
  rw [real_inner_smul_left]
  congr 1
  rw [← hT, LinearIsometryEquiv.inner_map_map, inner_single_coords]

lemma norm_T_coords (T : Pos ≃ₗᵢ[ℝ] Pos) (t a b : ℝ) :
    ‖T (WithLp.toLp 2 ![t, a, b] : Pos)‖ ^ 2 = t ^ 2 + a ^ 2 + b ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, norm_sq_coords]

/-- The planar Gaussian integral over a fibre, with a constant prefactor. -/
lemma lintegral_fiber_gauss {Q κ : ℝ} (hQ : 0 ≤ Q) (hκ : 0 < κ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Q * Real.exp (-κ * (p.1 ^ 2 + p.2 ^ 2))) =
      ENNReal.ofReal Q * ENNReal.ofReal (Real.pi / κ) := by
  simp_rw [ENNReal.ofReal_mul hQ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gauss2 hκ]

/-- Pulling a nonnegative constant out of the `ofReal` integral. -/
lemma lintegral_ofReal_const_mul {c : ℝ} (hc : 0 ≤ c) (X : ℝ → ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (c * X t) = ENNReal.ofReal c * ∫⁻ t : ℝ, ENNReal.ofReal (X t) := by
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The fibre identity after the change of variables `u = T v`, `v = (t, a, b)`. -/
lemma angWf_T_fiber {z : Pos} (hz : z ≠ 0) (T : Pos ≃ₗᵢ[ℝ] Pos)
    (hT : T (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = ‖z‖⁻¹ • z) (K lam a d σ t p1 p2 : ℝ) :
    angWf K lam a d σ ‖z‖ (-inner ℝ z (T (WithLp.toLp 2 ![t, p1, p2] : Pos)) / ‖z‖)
      (‖z‖ ^ 2 * ‖T (WithLp.toLp 2 ![t, p1, p2] : Pos)‖ ^ 2 - (inner ℝ z (T (WithLp.toLp 2 ![t, p1, p2] : Pos))) ^ 2)
        = angQt K lam a d σ ‖z‖ t *
          Real.exp (-(‖z‖ ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ ‖z‖ (-t))) * (p1 ^ 2 + p2 ^ 2)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hin := inner_T_coords hz T hT t p1 p2
  have hn := norm_T_coords T t p1 p2
  have e1 : -(‖z‖ * t) / ‖z‖ = -t := by field_simp
  have e2 : ‖z‖ ^ 2 * (t ^ 2 + p1 ^ 2 + p2 ^ 2) - (‖z‖ * t) ^ 2 = ‖z‖ ^ 2 * (p1 ^ 2 + p2 ^ 2) := by ring
  rw [hin, hn, e1, e2, angWf_fiber]

lemma measurable_angWf_u (K lam a d σ : ℝ) (z : Pos) : Measurable (fun u : Pos => angWf K lam a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
      (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) := by
  have h3 : Measurable (fun u : Pos => ((‖z‖, -inner ℝ z u / ‖z‖,
        ‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2) : ℝ × ℝ × ℝ)) := by fun_prop
  have h4 := (measurable_angWf K lam a d σ).comp h3
  exact h4

/-- The inner `u`-integral of the weight, at a fixed `z ≠ 0` with `‖z‖ ≤ 1`. -/
lemma inner_u_bound {K lam a d σ Cs : ℝ} (hK : 0 ≤ K) (hd : d ≠ 0) (hσ : 0 < σ)
    (hCs : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510))
      ≤ ENNReal.ofReal Cs)
    {z : Pos} (hz : z ≠ 0) (hr1 : ‖z‖ ≤ 1)
    (hE : Real.exp (lam * a / (255 * ‖z‖)) ≤ Real.exp 1 * ‖z‖ ^ (-(1 / 255 : ℝ))) :
    ∫⁻ u : Pos, ENNReal.ofReal (angWf K lam a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
        (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
      ≤ ENNReal.ofReal (K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  obtain ⟨T, hT⟩ := exists_isometry_single (‖z‖⁻¹ • z) he
  have hmeasF := measurable_angWf_u K lam a d σ z
  have hQ : ∀ t : ℝ, 0 ≤ angQt K lam a d σ ‖z‖ t := fun t => angQt_nonneg hK hr hσ.le hd
  have hκ : ∀ t : ℝ, 0 < ‖z‖ ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ ‖z‖ (-t)) := by
    intro t
    have := angTheta_pos (d := d) (σ := σ) (s := -t) hr hσ.le hd
    positivity
  have hc0 : 0 ≤ K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hK _) (by positivity)) (Real.rpow_nonneg (by linarith) _))
      (by positivity)) (Real.exp_pos _).le) (Real.rpow_nonneg (sq_nonneg d) _)) (Real.rpow_nonneg hr.le _)
  calc ∫⁻ u : Pos, ENNReal.ofReal (angWf K lam a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
        (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
      = ∫⁻ v : Pos, ENNReal.ofReal (angWf K lam a d σ ‖z‖ (-inner ℝ z (T v) / ‖z‖)
        (‖z‖ ^ 2 * ‖T v‖ ^ 2 - (inner ℝ z (T v)) ^ 2)) := by
        exact ((T.measurePreserving).lintegral_comp (hmeasF.ennreal_ofReal)).symm
    _ = ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (angQt K lam a d σ ‖z‖ t *
          Real.exp (-(‖z‖ ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ ‖z‖ (-t))) * (p.1 ^ 2 + p.2 ^ 2))) := by
        have hG : Measurable (fun v : Pos => ENNReal.ofReal (angWf K lam a d σ ‖z‖
            (-inner ℝ z (T v) / ‖z‖) (‖z‖ ^ 2 * ‖T v‖ ^ 2 - (inner ℝ z (T v)) ^ 2))) :=
          (hmeasF.comp T.continuous.measurable).ennreal_ofReal
        rw [lintegral_coords _ hG]
        apply lintegral_congr
        intro t
        apply lintegral_congr
        intro p
        rw [angWf_T_fiber hz T hT K lam a d σ t p.1 p.2]
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (angQt K lam a d σ ‖z‖ t * (Real.pi /
          (‖z‖ ^ 2 * (256 / 255 : ℝ) / (2 * angTheta d σ ‖z‖ (-t))))) := by
        apply lintegral_congr
        intro t
        rw [lintegral_fiber_gauss (hQ t) (hκ t), ENNReal.ofReal_mul (hQ t)]
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) *
          ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510))) := by
        apply lintegral_mono
        intro t
        exact ENNReal.ofReal_le_ofReal (angQt_mul_gauss hK hd hσ hr hr1 hE)
    _ = ENNReal.ofReal (K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ))) *
          ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510)) :=
        lintegral_ofReal_const_mul hc0 _
    _ ≤ ENNReal.ofReal (K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
        * 2 ^ (1 / 255 : ℝ) * Real.exp 1 * (d ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ))) *
          ENNReal.ofReal Cs := by gcongr
    _ = _ := (ENNReal.ofReal_mul hc0).symm


lemma logN_pos {N : ℕ} (hN : 3 ≤ N) : 0 < logN N := by
  unfold logN
  apply Real.log_pos
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma rStar_pos {N : ℕ} (hN : 3 ≤ N) : 0 < rStar N := by
  unfold rStar
  have h1 := logN_pos hN
  have h2 : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact inv_pos.mpr (mul_pos h2 h1)

lemma dStar_pos {N : ℕ} (hN : 3 ≤ N) : 0 < dStar N := by
  unfold dStar
  exact mul_pos (rStar_pos hN) (Real.sqrt_pos.mpr (logN_pos hN))

/-- The radial coordinate of the first approach bounds `s² ≤ ‖u‖²`. -/
lemma s_sq_le_nu {z u : Pos} (hz : z ≠ 0) : (-inner ℝ z u / ‖z‖) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [div_pow, neg_sq, div_le_iff₀ (by positivity)]
  nlinarith [angQ_nonneg z u]

/-- The integrand bound used in the Tonelli argument: the weight `angWf` on the shell `[rlow, r0]`. -/
noncomputable def angBq (K lam a d σ rlow r0 : ℝ) (z u : Pos) : ENNReal :=
  if rlow ≤ ‖z‖ ∧ ‖z‖ ≤ r0 then
    ENNReal.ofReal (angWf K lam a d σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
  else 0

lemma measurable_angBq (K lam a d σ rlow r0 : ℝ) :
    Measurable (fun q : Pos × Pos => angBq K lam a d σ rlow r0 q.1 q.2) := by
  have h3 : Measurable (fun q : Pos × Pos => ((‖q.1‖, -inner ℝ q.1 q.2 / ‖q.1‖,
        ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - (inner ℝ q.1 q.2) ^ 2) : ℝ × ℝ × ℝ)) := by fun_prop
  have h4 := (measurable_angWf K lam a d σ).comp h3
  have h5 : Measurable (fun q : Pos × Pos => ENNReal.ofReal (angWf K lam a d σ ‖q.1‖
      (-inner ℝ q.1 q.2 / ‖q.1‖) (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - (inner ℝ q.1 q.2) ^ 2))) := h4.ennreal_ofReal
  have hA : MeasurableSet {q : Pos × Pos | rlow ≤ ‖q.1‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hB : MeasurableSet {q : Pos × Pos | ‖q.1‖ ≤ r0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hset : MeasurableSet {q : Pos × Pos | rlow ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ r0} := hA.inter hB
  unfold angBq
  exact Measurable.ite hset h5 measurable_const


/-- The constant of the radial bound: `K^{p'} (2π/p') (8σ/3)^{-1/255} 2^{1/255} e`. -/
noncomputable def angKc (K σ : ℝ) : ℝ :=
  K ^ (256 / 255 : ℝ) * (2 * Real.pi / (256 / 255 : ℝ)) * (8 * σ / 3) ^ (-(1 / 255 : ℝ))
    * 2 ^ (1 / 255 : ℝ) * Real.exp 1

lemma angKc_nonneg {K σ : ℝ} (hK : 0 ≤ K) (hσ : 0 < σ) : 0 ≤ angKc K σ := by
  unfold angKc
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hK _) (by positivity))
    (Real.rpow_nonneg (by linarith) _)) (by positivity)) (Real.exp_pos _).le

/-- Pointwise comparison of `starInt`'s integrand with `angBq` on the shell. -/
lemma angBq_pointwise {K σ c r0 lam : ℝ} {N : ℕ} (hN : 3 ≤ N) (hK : 0 ≤ K) (hσ : 0 < σ)
    (hlam0 : 0 ≤ lam) (h : Pos → Pos → ℝ)
    (hh : ∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r0 →
        |h z u| ≤ K * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
    (hzero : ∀ z u : Pos, r0 < ‖z‖ → h z u = 0) :
    ∀ q ∈ {q : Pos × Pos | rStar N ≤ ‖q.1‖},
      ENNReal.ofReal (|h q.1 q.2| ^ (256 / 255 : ℝ) *
        Real.exp ((lam * (2 * c / N) / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255))
        ≤ angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 := by
  have hd : dStar N ≠ 0 := (dStar_pos hN).ne'
  intro q hq
  have hq' : rStar N ≤ ‖q.1‖ := hq
  by_cases hr : ‖q.1‖ ≤ r0
  · have hz : q.1 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hq'
      linarith [rStar_pos hN]
    have hpw := pw_bound (x := |h q.1 q.2|) (a := 2 * c / (N : ℝ)) (abs_nonneg _) hK hd hσ.le
      (norm_pos_iff.mpr hz) hlam0 (s_sq_le_nu hz) (hh q.1 q.2 hq' hr)
    have hb : angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 =
        ENNReal.ofReal (angWf K lam (2 * c / N) (dStar N) σ ‖q.1‖ (-inner ℝ q.1 q.2 / ‖q.1‖)
          (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 - (inner ℝ q.1 q.2) ^ 2)) := by
      unfold angBq
      rw [if_pos ⟨hq', hr⟩]
    rw [hb]
    exact ENNReal.ofReal_le_ofReal hpw
  · have hr' : r0 < ‖q.1‖ := not_le.mp hr
    rw [hzero q.1 q.2 hr']
    simp

/-- Reduction of `starInt` to the iterated integral of `angBq`. -/
lemma starInt_le_angBq {K σ c r0 lam : ℝ} {N : ℕ} (hN : 3 ≤ N) (hK : 0 ≤ K) (hσ : 0 < σ)
    (hlam0 : 0 ≤ lam) (h : Pos → Pos → ℝ)
    (hh : ∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r0 →
        |h z u| ≤ K * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2))
    (hzero : ∀ z u : Pos, r0 < ‖z‖ → h z u = 0) :
    starInt N (2 * c / N) lam h ≤
      ∫⁻ z, ∫⁻ u, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u := by
  have hS : MeasurableSet {q : Pos × Pos | rStar N ≤ ‖q.1‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have hmeasB := measurable_angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0
  have hpt := angBq_pointwise (c := c) hN hK hσ hlam0 h hh hzero
  have step1 : starInt N (2 * c / N) lam h ≤
      ∫⁻ q in {q : Pos × Pos | rStar N ≤ ‖q.1‖}, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 :=
    setLIntegral_mono' hS hpt
  have step2 : ∫⁻ q in {q : Pos × Pos | rStar N ≤ ‖q.1‖},
      angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 ≤
      ∫⁻ q : Pos × Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 :=
    setLIntegral_le_lintegral _ _
  have step3 : ∫⁻ q : Pos × Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 q.1 q.2 =
      ∫⁻ z : Pos, ∫⁻ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ hmeasB.aemeasurable
  exact step1.trans (step2.trans step3.le)

/-- The radial bound for the inner integral of `angBq` at a single `z`. -/
lemma angBq_zbound {K σ c r0 lam lam0 Cs : ℝ} {N : ℕ} (hc : 0 < c) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hcl : 2 * c * lam0 ≤ 1) (hr0 : 0 < r0) (hr0' : r0 < 1 / 4) (hN : 3 ≤ N)
    (hlam : lam0 / 2 ≤ lam ∧ lam ≤ lam0)
    (hCs : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ (257 / 255 : ℝ) * Real.exp (-(lam * t ^ 2) / 510))
      ≤ ENNReal.ofReal Cs)
    (z : Pos) :
    ∫⁻ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u ≤
      (Metric.ball (0 : Pos) (2 * r0)).indicator
        (fun z : Pos => ENNReal.ofReal (angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs)) z := by
  have hrS : 0 < rStar N := rStar_pos hN
  have hd : dStar N ≠ 0 := (dStar_pos hN).ne'
  by_cases hz : rStar N ≤ ‖z‖ ∧ ‖z‖ ≤ r0
  · have hzne : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz
      linarith [hz.1, hrS]
    have hmem : z ∈ Metric.ball (0 : Pos) (2 * r0) := by
      rw [mem_ball_zero_iff]; linarith [hz.2]
    rw [Set.indicator_of_mem hmem]
    have hcongr : ∫⁻ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u =
        ∫⁻ u : Pos, ENNReal.ofReal (angWf K lam (2 * c / N) (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖)
          (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) := by
      apply lintegral_congr
      intro u
      unfold angBq
      rw [if_pos hz]
    have hr1 : ‖z‖ ≤ 1 := by linarith [hz.2, hr0']
    have hE := exp_split_le hc hlam.2 hcl hN hz.1 hr1 (norm_pos_iff.mpr hzne)
    rw [hcongr]
    exact inner_u_bound hK hd hσ hCs hzne hr1 hE
  · have h0 : ∀ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u = 0 := by
      intro u
      unfold angBq
      rw [if_neg hz]
    simp only [h0, lintegral_zero]
    exact bot_le

/-- The Part A radial integral over the ball. -/
lemma radial_ball_integral {c0 r0 : ℝ} (hc0 : 0 ≤ c0) (hr0 : 0 < r0) :
    ∫⁻ z in Metric.ball (0 : Pos) (2 * r0), ENNReal.ofReal (c0 * ‖z‖ ^ (-(738 / 255 : ℝ))) =
      ENNReal.ofReal (c0 * ∫ z in Metric.ball (0 : Pos) (2 * r0), ‖z‖ ^ (-(738 / 255 : ℝ))) := by
  have hfin : IntegrableOn (fun z : Pos => c0 * ‖z‖ ^ (-(738 / 255 : ℝ))) (Metric.ball (0 : Pos) (2 * r0)) :=
    (integrableOn_rpow_norm_ball (s := 738 / 255) (by norm_num) (by linarith)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hfin
    (Filter.Eventually.of_forall (fun z => mul_nonneg hc0 (Real.rpow_nonneg (norm_nonneg _) _)))]
  congr 1
  rw [integral_const_mul]

/-- The final constant comparison. -/
lemma final_const_le {Kf d2 : ℝ} (hd2 : 0 ≤ d2) :
    ENNReal.ofReal (Kf * d2 ^ (256 / 255 : ℝ)) ≤
      ENNReal.ofReal ((max 1 Kf * d2) ^ (256 / 255 : ℝ)) := by
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (le_trans zero_le_one (le_max_left _ _)) hd2]
  have hpow : max 1 Kf ≤ (max 1 Kf) ^ (256 / 255 : ℝ) :=
    Real.self_le_rpow_of_one_le (le_max_left _ _) (by norm_num)
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hpow) (Real.rpow_nonneg hd2 _)


/-- **Norm bound (item 23).** Pointwise bounds of the form `|h| ≤ K(1+|s|) r^{-7/8} G` on the shell
`[r_*, r0]`, with `h = 0` beyond `r0`, give a uniform bound on `starInt`. -/
theorem starInt_le_of_bound {c σ lam0 r0 K : ℝ} (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hcl : 2 * c * lam0 ≤ 1) (hr0 : 0 < r0) (hr0' : r0 < 1 / 4) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N → ∀ h : Pos → Pos → ℝ,
      (∀ z u : Pos, rStar N ≤ ‖z‖ → ‖z‖ ≤ r0 →
        |h z u| ≤ K * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7 / 8 : ℝ))⁻¹) *
          angGbd (dStar N) σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖ ^ 2 * ‖u‖ ^ 2 - (inner ℝ z u) ^ 2)) →
      (∀ z u : Pos, r0 < ‖z‖ → h z u = 0) →
      ∀ lam ∈ Set.Icc (lam0 / 2) lam0,
        starInt N (2 * c / N) lam h ≤ ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := lintegral_s_finite hl0
  have hIball0 : 0 ≤ ∫ z in Metric.ball (0 : Pos) (2 * r0), ‖z‖ ^ (-(738 / 255 : ℝ)) :=
    setIntegral_nonneg measurableSet_ball (fun z _ => Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨max 1 (angKc K σ * Cs * ∫ z in Metric.ball (0 : Pos) (2 * r0), ‖z‖ ^ (-(738 / 255 : ℝ))),
    lt_of_lt_of_le one_pos (le_max_left _ _), fun N hN h hh hzero lam hlam => ?_⟩
  have hlam0 : 0 ≤ lam := le_trans (by linarith) hlam.1
  have hA := starInt_le_angBq (c := c) (σ := σ) hN hK hσ hlam0 h hh hzero
  have hB : ∫⁻ z : Pos, ∫⁻ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u ≤
      ∫⁻ z : Pos, (Metric.ball (0 : Pos) (2 * r0)).indicator
        (fun z : Pos => ENNReal.ofReal (angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs)) z :=
    lintegral_mono (fun z => angBq_zbound hc hσ hK hcl hr0 hr0' hN hlam (hCs lam hlam.1) z)
  have hC := lintegral_indicator (μ := volume) (measurableSet_ball (x := (0 : Pos)) (ε := 2 * r0))
    (fun z : Pos => ENNReal.ofReal (angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs))
  have hD : ∫⁻ z in Metric.ball (0 : Pos) (2 * r0),
      ENNReal.ofReal (angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs) =
      ENNReal.ofReal (angKc K σ * Cs * (∫ z in Metric.ball (0 : Pos) (2 * r0), ‖z‖ ^ (-(738 / 255 : ℝ))) *
        (dStar N ^ 2) ^ (256 / 255 : ℝ)) := by
    have e1 : ∫⁻ z in Metric.ball (0 : Pos) (2 * r0),
        ENNReal.ofReal (angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * ‖z‖ ^ (-(738 / 255 : ℝ)) * Cs) =
        ∫⁻ z in Metric.ball (0 : Pos) (2 * r0),
        ENNReal.ofReal ((angKc K σ * (dStar N ^ 2) ^ (256 / 255 : ℝ) * Cs) * ‖z‖ ^ (-(738 / 255 : ℝ))) :=
      lintegral_congr (fun z => by ring_nf)
    rw [e1, radial_ball_integral (mul_nonneg (mul_nonneg (angKc_nonneg hK hσ)
      (Real.rpow_nonneg (sq_nonneg _) _)) hCs0) hr0]
    congr 1
    ring
  have hfin := final_const_le (Kf := angKc K σ * Cs * ∫ z in Metric.ball (0 : Pos) (2 * r0), ‖z‖ ^ (-(738 / 255 : ℝ)))
    (d2 := dStar N ^ 2) (sq_nonneg _)
  calc starInt N (2 * c / N) lam h
      ≤ ∫⁻ z : Pos, ∫⁻ u : Pos, angBq K lam (2 * c / N) (dStar N) σ (rStar N) r0 z u := hA
    _ ≤ _ := hB
    _ = _ := by rw [hC, hD]
    _ ≤ _ := hfin


end VPFPChaos
