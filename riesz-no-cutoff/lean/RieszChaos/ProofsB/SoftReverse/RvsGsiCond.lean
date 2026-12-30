module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiMean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- `‖h_p‖²_HS ≤ 2 ‖h‖²_HS` in an eigenbasis of `h`. -/
lemma rvs_hp_HS_le {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) :
    rvsHS hp ≤ 2 * rvsHS h := by
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam i)).1]
  have hpeig := rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp
  rw [rvs_HS_eq hp b (fun i => p * lam i / (1 + (1 - p) * lam i)) hpeig,
    rvs_HS_eq h b lam hb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlo : -(1 / 8) ≤ lam i := (abs_le.mp (hlam i)).1
  have hhi : lam i ≤ 1 / 8 := (abs_le.mp (hlam i)).2
  have hq : (0 : ℝ) ≤ 1 - p := by linarith
  have hD : 7 / 8 ≤ 1 + (1 - p) * lam i := by nlinarith
  have hD2 : 49 / 64 ≤ (1 + (1 - p) * lam i) ^ 2 := by nlinarith
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  rw [div_pow, div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hD2 (sq_nonneg (lam i)),
    mul_le_mul_of_nonneg_right hp2 (sq_nonneg (lam i))]

/-- Bound for the quadratic integrand `x y − 2 x z + z²` on `[0, M]³`. -/
lemma rvs_abs_quad_le {x y z M : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ M) (hy0 : 0 ≤ y) (hy : y ≤ M)
    (hz0 : 0 ≤ z) (hz : z ≤ M) : |x * y - 2 * x * z + z ^ 2| ≤ 2 * M ^ 2 := by
  have hM : 0 ≤ M := le_trans hx0 hx
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hz0 hz0,
      mul_le_mul hx hz hz0 hM]
  · nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hz0 hz0,
      mul_le_mul hx hy hy0 hM, mul_le_mul hz hz hz0 hM]

/-- The inner (second-coordinate) integral of the conditional integrand. -/
lemma rvs_inner_split {m : ℕ} (μ : Measure (RvsV m)) [IsProbabilityMeasure μ]
    (f : RvsV m → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) (V : ℝ) :
    ∫ z, (f z.1 * f z.2 - 2 * f z.1 * V + V ^ 2) ∂(μ.prod μ)
      = ((∫ x, f x ∂μ) - V) ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have c1 : Continuous fun z : RvsV m × RvsV m => f z.1 * f z.2 :=
    (hf.comp continuous_fst).mul (hf.comp continuous_snd)
  have i1 : Integrable (fun z : RvsV m × RvsV m => f z.1 * f z.2) (μ.prod μ) := by
    refine rvs_integrable_of_cont_bdd _ c1 (M * M) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0
  have i2 : Integrable (fun z : RvsV m × RvsV m => 2 * V * f z.1) (μ.prod μ) := by
    refine (rvs_integrable_of_cont_bdd _ (continuous_const.mul (hf.comp continuous_fst))
      (|2 * V| * M) fun z => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  have i3 : Integrable (fun z : RvsV m × RvsV m => f z.1 * f z.2 - 2 * V * f z.1) (μ.prod μ) :=
    i1.sub i2
  have e : (fun z : RvsV m × RvsV m => f z.1 * f z.2 - 2 * f z.1 * V + V ^ 2)
      = fun z : RvsV m × RvsV m => (f z.1 * f z.2 - 2 * V * f z.1) + V ^ 2 := by
    funext z; ring
  have e2 : ∫ z : RvsV m × RvsV m, 2 * V * f z.1 ∂(μ.prod μ) = 2 * V * ∫ x, f x ∂μ := by
    rw [integral_const_mul, integral_fun_fst]
    simp
  rw [e, integral_add i3 (integrable_const _), integral_sub i1 i2, e2, integral_const,
    integral_prod_mul f f]
  simp
  ring

/-- Integrability of `φ ∘ U` on `γ ⊗ γ` from integrability of `φ` on `γ`. -/
lemma rvs_integrable_comp_U {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : RvsV m → ℝ) (hφ : Integrable φ (stdGaussian (RvsV m))) (hφm : Measurable φ) :
    Integrable (fun q : RvsV m × RvsV m => φ (rvsU p q.1 q.2))
      ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))) := by
  have hmap : Integrable φ (((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))).map
      (fun q : RvsV m × RvsV m => rvsU p q.1 q.2)) := by
    rw [rvs_gsi_law hp0 hp1]; exact hφ
  exact (integrable_map_measure hφm.aestronglyMeasurable (rvsU_continuous p).measurable.aemeasurable).mp
    hmap

/-- Remainder of the fiber integral: `R_w = ∫ (H(U w y) − V_A(U w y)) dγ(y)`. -/
noncomputable def rvsRem {m : ℕ} (h : RvsV m →L[ℝ] RvsV m) (A p : ℝ) (w : RvsV m) : ℝ :=
  ∫ y, (rexp (-rvsM h - rvsQuad h (rvsU p w y)) - rvsVh h A (rvsU p w y))
    ∂(stdGaussian (RvsV m))

/-- Conditional second-moment bound: `|E[(V_1 V_2 − 2 V_1 V + V²)] | ≤ 50 A⁻² exp(50 B)`. -/
theorem rvs_gsi_cond {m : ℕ} (h hp : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric) (hhp_s : hp.toLinearMap.IsSymmetric)
    (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h)
    (B : ℝ) (hB : rvsHS h ≤ B) (A : ℝ) (hA : 1 ≤ A) :
    |∫ q : RvsV m × RvsV m × RvsV m,
        (rvsVh h A (rvsU p q.1 q.2.1) * rvsVh h A (rvsU p q.1 q.2.2)
          - 2 * rvsVh h A (rvsU p q.1 q.2.1) * rvsVh hp A q.1 + rvsVh hp A q.1 ^ 2)
        ∂((stdGaussian (RvsV m)).prod ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))))|
      ≤ 50 * (A⁻¹ ^ 2) * rexp (50 * B) := by
  obtain ⟨b, lam, hb, -⟩ := rvs_spec h hh
  have hlam8 : ∀ i, |lam i| ≤ 1 / 8 := by
    intro i
    have h1 := hop (b i)
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    simp only [hb i, norm_smul, hbi, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have hlam5 : ∀ i, |lam i| ≤ 1 / 5 := fun i => (hlam8 i).trans (by norm_num)
  have hl : ∀ i, -1 < lam i := fun i => by linarith [(abs_le.mp (hlam8 i)).1]
  have hpeig : ∀ i, hp (b i) = (p * lam i / (1 + (1 - p) * lam i)) • b i :=
    fun i => rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp i
  have hDlo : ∀ i, 7 / 8 ≤ 1 + (1 - p) * lam i := fun i => by
    have hlo : -(1 / 8) ≤ lam i := (abs_le.mp (hlam8 i)).1
    have hq : (0 : ℝ) ≤ 1 - p := by linarith
    nlinarith
  have hpb : ∀ i, |p * lam i / (1 + (1 - p) * lam i)| ≤ 1 / 5 := fun i => by
    have hD := hDlo i
    have hpl : |p * lam i| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hp0]
      nlinarith [abs_nonneg (lam i), hlam8 i]
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + (1 - p) * lam i),
      div_le_iff₀ (by linarith)]
    linarith
  have hB0 : 0 ≤ B := (rvsHS_nonneg h).trans hB
  have hB2 : rvsHS hp ≤ 2 * B :=
    (rvs_hp_HS_le h hp b lam hb hlam8 p hp0 hp1 hhp).trans (by linarith)
  have hHp4int : Integrable (fun w : RvsV m => rexp (-rvsM hp - rvsQuad hp w) ^ 4)
      (stdGaussian (RvsV m)) :=
    rvs_integrable_H hp hhp_s b (fun i => p * lam i / (1 + (1 - p) * lam i)) hpeig hpb 4
      (by norm_num) le_rfl
  have hHp4le : ∫ w, rexp (-rvsM hp - rvsQuad hp w) ^ 4 ∂(stdGaussian (RvsV m))
      ≤ rexp (50 * B) :=
    (rvs_gauss_four_cond h b lam hb hlam8 hl p hp0 hp1 hp hhp).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hH4int : Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y) ^ 4)
      (stdGaussian (RvsV m)) := rvs_integrable_H h hh b lam hb hlam5 4 (by norm_num) le_rfl
  have hH4meas : Measurable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h y) ^ 4) :=
    ((Real.continuous_exp.comp (continuous_const.sub (rvsQuad_continuous h))).pow 4).measurable
  have hH4le : ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 4 ∂(stdGaussian (RvsV m)) ≤ rexp (50 * B) :=
    (rvs_gauss_four h hh hop).trans (Real.exp_le_exp.mpr (by linarith [hB0]))
  -- fibre integrability
  have hbb : ∀ w : RvsV m, True := fun _ => trivial
  have hsq1 : (√(1 - p)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt (by linarith)]; linarith
  have hfi1 : ∀ w : RvsV m, Integrable (fun y : RvsV m => rexp (-rvsM h - rvsQuad h (rvsU p w y)))
      (stdGaussian (RvsV m)) := fun w => by
    have := rvs_gsi_integrable_pow h hh b lam hb hlam5 1 le_rfl (by norm_num) (√p) (√(1 - p)) hsq1 w
    simp only [pow_one] at this
    exact this
  have hfi2 : ∀ w : RvsV m, Integrable
      (fun y : RvsV m => rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2) (stdGaussian (RvsV m)) :=
    fun w => rvs_gsi_integrable_pow h hh b lam hb hlam5 2 (by norm_num) (by norm_num) (√p) (√(1 - p))
      hsq1 w
  have hfi4 : ∀ w : RvsV m, Integrable
      (fun y : RvsV m => rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4) (stdGaussian (RvsV m)) :=
    fun w => rvs_gsi_integrable_pow h hh b lam hb hlam5 4 (by norm_num) le_rfl (√p) (√(1 - p))
      hsq1 w
  have hcontf : ∀ w : RvsV m, Continuous (fun y : RvsV m => rvsVh h A (rvsU p w y)) :=
    fun w => (rvsVh_continuous h hA).comp
      (show Continuous (fun y : RvsV m => rvsU p w y) by unfold rvsU; fun_prop)
  have hfV : ∀ w : RvsV m, Integrable (fun y : RvsV m => rvsVh h A (rvsU p w y))
      (stdGaussian (RvsV m)) := fun w =>
    rvs_integrable_of_cont_bdd _ (hcontf w) (2 * A) (fun y => rvsVh_bound h hA _)
  -- fibre identity: E_y V_A(U w y) = H_p(w) − R_w
  have hfib : ∀ w : RvsV m, ∫ y, rvsVh h A (rvsU p w y) ∂(stdGaussian (RvsV m))
      = rexp (-rvsM hp - rvsQuad hp w) - rvsRem h A p w := by
    intro w
    have hc' : ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ∂(stdGaussian (RvsV m))
        = rexp (-rvsM hp - rvsQuad hp w) :=
      rvs_gauss_cond h hh b lam hb hl p hp0 hp1 hp hhp w
    unfold rvsRem
    rw [integral_sub (hfi1 w) (hfV w), hc']
    ring
  have hR0 : ∀ w : RvsV m, 0 ≤ rvsRem h A p w := fun w =>
    integral_nonneg fun y => (rvs_remainder_sq hA _).1
  have hRle : ∀ w : RvsV m, rvsRem h A p w
      ≤ A⁻¹ * ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2 ∂(stdGaussian (RvsV m)) := by
    intro w
    unfold rvsRem
    calc _ ≤ ∫ y, A⁻¹ * rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2 ∂(stdGaussian (RvsV m)) :=
          integral_mono ((hfi1 w).sub (hfV w)) ((hfi2 w).const_mul _)
            fun y => (rvs_remainder_sq hA _).2
      _ = _ := integral_const_mul _ _
  have hJK : ∀ w : RvsV m, (∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2
        ∂(stdGaussian (RvsV m))) ^ 2
      ≤ ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4 ∂(stdGaussian (RvsV m)) := fun w => by
    have := rvs_jensen_sq (stdGaussian (RvsV m)) (hfi2 w)
      ((hfi4 w).congr (ae_of_all _ fun y => by ring))
    exact this.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => by ring)))
  have hRsq : ∀ w : RvsV m, rvsRem h A p w ^ 2
      ≤ A⁻¹ ^ 2 * ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4 ∂(stdGaussian (RvsV m)) := by
    intro w
    have hJ0 : 0 ≤ ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2 ∂(stdGaussian (RvsV m)) :=
      integral_nonneg fun y => sq_nonneg _
    calc rvsRem h A p w ^ 2
        ≤ (A⁻¹ * ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2
            ∂(stdGaussian (RvsV m))) ^ 2 := pow_le_pow_left₀ (hR0 w) (hRle w) 2
      _ = A⁻¹ ^ 2 * (∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 2
            ∂(stdGaussian (RvsV m))) ^ 2 := by ring
      _ ≤ A⁻¹ ^ 2 * ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4
            ∂(stdGaussian (RvsV m)) := mul_le_mul_of_nonneg_left (hJK w) (sq_nonneg _)
  -- remainder of the p-side
  have hrp : ∀ w : RvsV m, (rexp (-rvsM hp - rvsQuad hp w) - rvsVh hp A w) ^ 2
      ≤ A⁻¹ ^ 2 * rexp (-rvsM hp - rvsQuad hp w) ^ 4 := fun w => by
    have h0 : 0 ≤ rexp (-rvsM hp - rvsQuad hp w) - rvsVh hp A w :=
      (rvs_remainder_sq hA _).1
    have h1 : rexp (-rvsM hp - rvsQuad hp w) - rvsVh hp A w
        ≤ A⁻¹ * rexp (-rvsM hp - rvsQuad hp w) ^ 2 := (rvs_remainder_sq hA _).2
    calc _ ≤ (A⁻¹ * rexp (-rvsM hp - rvsQuad hp w) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = _ := by ring
  -- the integrand, bounded and continuous on the triple product
  have c1 : Continuous fun q : RvsV m × RvsV m × RvsV m => rvsVh h A (rvsU p q.1 q.2.1) :=
    (rvsVh_continuous h hA).comp
      (show Continuous fun q : RvsV m × RvsV m × RvsV m => rvsU p q.1 q.2.1 by
        unfold rvsU; fun_prop)
  have c2 : Continuous fun q : RvsV m × RvsV m × RvsV m => rvsVh h A (rvsU p q.1 q.2.2) :=
    (rvsVh_continuous h hA).comp
      (show Continuous fun q : RvsV m × RvsV m × RvsV m => rvsU p q.1 q.2.2 by
        unfold rvsU; fun_prop)
  have c3 : Continuous fun q : RvsV m × RvsV m × RvsV m => rvsVh hp A q.1 :=
    (rvsVh_continuous hp hA).comp continuous_fst
  have hFc : Continuous (fun q : RvsV m × RvsV m × RvsV m =>
      rvsVh h A (rvsU p q.1 q.2.1) * rvsVh h A (rvsU p q.1 q.2.2)
        - 2 * rvsVh h A (rvsU p q.1 q.2.1) * rvsVh hp A q.1 + rvsVh hp A q.1 ^ 2) :=
    ((c1.mul c2).sub ((continuous_const.mul c1).mul c3)).add (c3.pow 2)
  have hFint : Integrable (fun q : RvsV m × RvsV m × RvsV m =>
      rvsVh h A (rvsU p q.1 q.2.1) * rvsVh h A (rvsU p q.1 q.2.2)
        - 2 * rvsVh h A (rvsU p q.1 q.2.1) * rvsVh hp A q.1 + rvsVh hp A q.1 ^ 2)
      ((stdGaussian (RvsV m)).prod ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))) :=
    rvs_integrable_of_cont_bdd _ hFc (2 * (2 * A) ^ 2) fun q =>
      rvs_abs_quad_le (rvsVh_nonneg h hA _) ((abs_le.mp (rvsVh_bound h hA _)).2)
        (rvsVh_nonneg h hA _) ((abs_le.mp (rvsVh_bound h hA _)).2)
        (rvsVh_nonneg hp hA _) ((abs_le.mp (rvsVh_bound hp hA _)).2)
  -- the w-integrand bound
  have hKw : Integrable (fun w : RvsV m => ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4
      ∂(stdGaussian (RvsV m))) (stdGaussian (RvsV m)) :=
    (rvs_integrable_comp_U hp0 hp1 (fun y => rexp (-rvsM h - rvsQuad h y) ^ 4) hH4int
      hH4meas).integral_prod_left
  have hKint : ∫ w, (∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4
      ∂(stdGaussian (RvsV m))) ∂(stdGaussian (RvsV m))
      = ∫ y, rexp (-rvsM h - rvsQuad h y) ^ 4 ∂(stdGaussian (RvsV m)) := by
    calc _ = ∫ q, rexp (-rvsM h - rvsQuad h (rvsU p q.1 q.2)) ^ 4
          ∂((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))) :=
          (integral_prod _ (rvs_integrable_comp_U hp0 hp1 (fun y => rexp (-rvsM h - rvsQuad h y) ^ 4)
            hH4int hH4meas)).symm
      _ = _ := rvs_gsi_integral hp0 hp1 (fun y => rexp (-rvsM h - rvsQuad h y) ^ 4) hH4meas
  have hKle : ∫ w, (∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4
      ∂(stdGaussian (RvsV m))) ∂(stdGaussian (RvsV m)) ≤ rexp (50 * B) := by
    rw [hKint]; exact hH4le
  have hGint : Integrable (fun w : RvsV m => 2 * A⁻¹ ^ 2 * rexp (-rvsM hp - rvsQuad hp w) ^ 4
      + 2 * A⁻¹ ^ 2 * ∫ y, rexp (-rvsM h - rvsQuad h (rvsU p w y)) ^ 4
        ∂(stdGaussian (RvsV m))) (stdGaussian (RvsV m)) :=
    (hHp4int.const_mul _).add (hKw.const_mul _)
  -- Fubini and the pointwise bound in w
  have hinner : ∀ w : RvsV m, ∫ z, (rvsVh h A (rvsU p w z.1) * rvsVh h A (rvsU p w z.2)
        - 2 * rvsVh h A (rvsU p w z.1) * rvsVh hp A w + rvsVh hp A w ^ 2)
        ∂((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))
      = ((rexp (-rvsM hp - rvsQuad hp w) - rvsVh hp A w) - rvsRem h A p w) ^ 2 := by
    intro w
    rw [rvs_inner_split (stdGaussian (RvsV m)) (fun y => rvsVh h A (rvsU p w y)) (hcontf w)
      (2 * A) (fun y => rvsVh_bound h hA _) (rvsVh hp A w), hfib w]
    ring
  have hnonneg : 0 ≤ ∫ q : RvsV m × RvsV m × RvsV m,
      (rvsVh h A (rvsU p q.1 q.2.1) * rvsVh h A (rvsU p q.1 q.2.2)
        - 2 * rvsVh h A (rvsU p q.1 q.2.1) * rvsVh hp A q.1 + rvsVh hp A q.1 ^ 2)
        ∂((stdGaussian (RvsV m)).prod ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))) := by
    rw [integral_prod _ hFint]
    exact integral_nonneg fun w => by
      rw [hinner w]; exact sq_nonneg _
  rw [abs_of_nonneg hnonneg, integral_prod _ hFint]
  refine (le_of_eq (integral_congr_ae (ae_of_all _ hinner))).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hGint
    (ae_of_all _ fun w => ?_)).trans ?_
  · have hpt := hrp w
    have hR := hRsq w
    nlinarith [sq_nonneg ((rexp (-rvsM hp - rvsQuad hp w) - rvsVh hp A w) + rvsRem h A p w)]
  · rw [integral_add (hHp4int.const_mul _) (hKw.const_mul _), integral_const_mul, integral_const_mul]
    have hA2 : 0 ≤ A⁻¹ ^ 2 := sq_nonneg _
    have hE : 0 ≤ A⁻¹ ^ 2 * rexp (50 * B) := mul_nonneg hA2 (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hHp4le (by positivity : (0 : ℝ) ≤ 2 * A⁻¹ ^ 2),
      mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ 2 * A⁻¹ ^ 2)]

end RieszChaos.ProofsB
