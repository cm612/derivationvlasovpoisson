module

public import RieszChaos.ProofsB.MixtureCoupling
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Static transfer of Gaussian quadratic-form bounds and CLT limits to the mixture

This file proves M3 and M4 of the 2026-12-25 08:12 orders on top of the
coupling of `MixtureCoupling`.  No dynamics is redone: the Gaussian
quadratic-loss bound and the Gaussian quadratic CLT are taken as inputs.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-! ## CDF preliminaries -/

lemma standardNormalCDF_eq_Iic_real (x : ℝ) :
    standardNormalCDF x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) := by
  unfold standardNormalCDF
  exact ProbabilityTheory.cdf_eq_real (ProbabilityTheory.gaussianReal 0 1) x

lemma one_sub_standardNormalCDF_eq_Ioi' (x : ℝ) :
    1 - standardNormalCDF x = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi x) := by
  rw [standardNormalCDF_eq_Iic_real]
  have hset : Set.Ioi x = (Set.Iic x)ᶜ := by ext y; simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic]

lemma continuous_standardNormalCDF' : Continuous standardNormalCDF := by
  have h_eq : ∀ x : ℝ, standardNormalCDF x =
      ∫ y in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 y := by
    intro x
    rw [standardNormalCDF_eq_Iic_real, Measure.real_def,
      ProbabilityTheory.gaussianReal_apply_eq_integral 0 (by norm_num : (1 : NNReal) ≠ 0)
        (Set.Iic x),
      ENNReal.toReal_ofReal (integral_nonneg fun y =>
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)]
  rw [show standardNormalCDF = fun x : ℝ =>
      ∫ y in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 y from funext h_eq]
  rw [continuous_iff_continuousAt]
  intro x
  have hcont : ContinuousOn (fun b : ℝ =>
      ∫ y in Set.Iic b, ProbabilityTheory.gaussianPDFReal 0 1 y) (Set.Iic (x + 1)) :=
    MeasureTheory.IntegrableOn.continuousOn_Iic_primitive_Iic
      (f := fun y : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 y)
      (μ := (volume : Measure ℝ)) (a₀ := x + 1)
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
  exact hcont.continuousAt (Iic_mem_nhds (lt_add_one x))

lemma standardNormalCDF_neg' (x : ℝ) : standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  haveI : IsProbabilityMeasure μ := inferInstance
  have hmap : μ.map (fun y : ℝ => -y) = μ := by
    simpa [μ] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hmeas : μ (Set.Iic (-x)) = μ (Set.Ici x) := by
    have h := congrArg (fun ν : Measure ℝ => ν (Set.Iic (-x))) hmap
    rw [Measure.map_apply measurable_neg measurableSet_Iic] at h
    have hpre : (fun y : ℝ => -y) ⁻¹' Set.Iic (-x) = Set.Ici x := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro hy <;> linarith
    rw [hpre] at h
    exact h.symm
  have hno : μ {x} = 0 := by
    have hns : NullSingletonClass μ :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
    exact @measure_singleton ℝ _ μ hns x
  have hIci : μ (Set.Ici x) = μ (Set.Ioi x) := by
    have hset : Set.Ici x = Set.Ioi x ∪ {x} := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro hy
        rcases lt_or_eq_of_le hy with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq.symm
      · intro hy
        rcases hy with hlt | heq
        · exact le_of_lt hlt
        · exact le_of_eq heq.symm
    have hdisj : Disjoint (Set.Ioi x) ({x} : Set ℝ) := by
      rw [Set.disjoint_singleton_right]
      exact not_lt.mpr le_rfl
    rw [hset, measure_union hdisj (measurableSet_singleton x), hno, add_zero]
  rw [standardNormalCDF_eq_Iic_real, standardNormalCDF_eq_Iic_real]
  change μ.real (Set.Iic (-x)) = 1 - μ.real (Set.Iic x)
  have h1 : μ.real (Set.Ioi x) = 1 - μ.real (Set.Iic x) := by
    have hset : Set.Ioi x = (Set.Iic x)ᶜ := by ext y; simp
    rw [hset, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [Measure.real_def, Measure.real_def, hmeas, hIci]
  exact h1

/-! ## Arithmetic preliminaries -/

lemma sqrt_le_sqrt_mul_pow_three {l : ℕ} {C6 mN : ℝ} (hC6 : 0 ≤ C6) (hm0 : 0 ≤ mN)
    (hl : (l : ℝ) ≤ C6 * mN ^ 6) :
    Real.sqrt (l : ℝ) ≤ Real.sqrt C6 * mN ^ 3 := by
  calc Real.sqrt (l : ℝ) ≤ Real.sqrt (C6 * mN ^ 6) := Real.sqrt_le_sqrt hl
    _ = Real.sqrt C6 * Real.sqrt (mN ^ 6) := Real.sqrt_mul hC6 _
    _ = Real.sqrt C6 * mN ^ 3 := by
        congr 1
        have h : mN ^ 6 = (mN ^ 3) ^ 2 := by ring
        rw [h, Real.sqrt_sq (by positivity)]

lemma eventually_quad_transfer_small (MB γ : ℝ) (_hMB0 : 0 ≤ MB) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤ γ := by
  have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(23 / 100 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(23 / 100 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 23 / 100)
    exact h.comp tendsto_natCast_atTop_atTop
  have hpow2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact h.comp tendsto_natCast_atTop_atTop
  have heq : ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) =
        2 * MB * (N : ℝ) ^ (-(23 / 100 : ℝ)) + MB * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ) =
        (N : ℝ) ^ (-(23 / 100 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    have h2 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) =
        (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    calc MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ)))
        = MB * (2 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ)) +
            ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)))) := by ring
      _ = MB * (2 * (N : ℝ) ^ (-(23 / 100 : ℝ)) + (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [h1, h2]
      _ = 2 * MB * (N : ℝ) ^ (-(23 / 100 : ℝ)) + MB * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have htend : Tendsto (fun N : ℕ =>
      MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ =>
        2 * MB * (N : ℝ) ^ (-(23 / 100 : ℝ)) + MB * (N : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have h1 := hpow1.const_mul (2 * MB)
      have h2 := hpow2.const_mul MB
      simpa using h1.add h2
    exact hlim.congr' (heq.mono fun N h => h.symm)
  exact (htend.eventually (Iio_mem_nhds hγ)).mono fun N hN => le_of_lt hN

/-- Deterministic bound on the quadratic forms of two `ρ`-close vectors. -/
lemma quadForm_abs_sub_le_of_close {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    {MB ρ Y : ℝ} (hMB0 : 0 ≤ MB) (hB : ‖B‖ ≤ MB)
    {x y : Fin l → ℝ}
    (hclose : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ ρ)
    (hx : ‖WithLp.toLp 2 x‖ ≤ Y) :
    |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| ≤
      MB * ρ * (2 * Y + ρ) := by
  have hbound := abs_gaussPLQuadraticForm_sub_le B x y
  have hy' : ‖WithLp.toLp 2 y‖ ≤ Y + ρ := by
    have htri : WithLp.toLp 2 y =
        (WithLp.toLp 2 y - WithLp.toLp 2 x) + WithLp.toLp 2 x := by abel
    rw [htri]
    have hn := norm_add_le (WithLp.toLp 2 y - WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rw [norm_sub_rev] at hn
    linarith
  have hsum : ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ ≤ 2 * Y + ρ := by linarith
  have h1 : ‖B‖ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ MB * ρ :=
    mul_le_mul hB hclose (norm_nonneg _) hMB0
  have hMBρ : 0 ≤ MB * ρ :=
    le_trans (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1
  exact hbound.trans (mul_le_mul h1 hsum (by positivity) hMBρ)

/-- Deterministic quadratic-form transfer with two thresholds `θx, θy`. -/
lemma quadForm_transfer_pointwise {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    {MB ρ Y S δ θx θy : ℝ} (hMB0 : 0 ≤ MB) (hB : ‖B‖ ≤ MB)
    (hsmall : MB * ρ * (2 * Y + ρ) ≤ δ)
    (hgap : δ < (θy - θx) * S)
    {x y : Fin l → ℝ}
    (hclose : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤ ρ)
    (hx : ‖WithLp.toLp 2 x‖ ≤ Y)
    (hy : θy * S ≤ gaussPLQuadraticForm B y) :
    θx * S < gaussPLQuadraticForm B x := by
  have habs := quadForm_abs_sub_le_of_close B hMB0 hB hclose hx
  have hlt : |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| ≤ δ :=
    le_trans habs hsmall
  have hgap' : |gaussPLQuadraticForm B x - gaussPLQuadraticForm B y| < (θy - θx) * S :=
    lt_of_le_of_lt hlt hgap
  have := (abs_lt.mp hgap').1
  linarith

lemma pow_le_two_pow_mul_rpow {mN : ℝ} {N : ℕ} (hm1 : 1 ≤ mN)
    (hmN : mN ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ)) (k : ℕ) :
    mN ^ k ≤ (2 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 500) := by
  have hm0 : 0 ≤ mN := by linarith
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc mN ^ k ≤ (2 * (N : ℝ) ^ (1 / 500 : ℝ)) ^ k := pow_le_pow_left₀ hm0 hmN k
    _ = (2 : ℝ) ^ k * ((N : ℝ) ^ (1 / 500 : ℝ)) ^ k := mul_pow _ _ _
    _ = (2 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 500) := by
        congr 1
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 500 : ℝ)) k]
        rw [← Real.rpow_mul hNpos]
        congr 1
        ring

/-- **(M2) Tail bound for the bad coupling event.** -/
lemma mixture_bad_prob_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 mN : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hmN : mN ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ))
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (hl : (l : ℝ) ≤ C6 * mN ^ 6) :
    (mixtureCoupling f W N τ).real
        ({p : Config N × Config N |
            (N : ℝ) ^ (-(1 / 4 : ℝ)) <
              ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
                WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖} ∪
          {p : Config N × Config N |
            (N : ℝ) ^ (1 / 50 : ℝ) <
              ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖}) ≤
      (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
  classical
  let κ := mixtureCoupling f W N τ
  let G := referenceLaw f (fun _ => 0) N .gaussian τ
  let ρ : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ))
  let Y : ℝ := (N : ℝ) ^ (1 / 50 : ℝ)
  let X : Config N → PathLossMixture.Euc l :=
    fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  let B₁ : Set (Config N × Config N) := {p | ρ < ‖X p.1 - X p.2‖}
  let B₂ : Set (Config N × Config N) := {p | Y < ‖X p.1‖}
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hNpos _
  have hY : 0 < Y := Real.rpow_pos_of_pos hNpos _
  have hm0 : 0 ≤ mN := by linarith
  -- coupling Markov bound on `B₁`
  have hB1_raw : κ.real B₁ ≤
      (2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 2 : ℝ))) / ρ :=
    measureReal_coupling_norm_diff_gt_le (hbase := hbase) D hW hτ φ hφ
      hC3 hC6 hm1 hCb hl hρ
  have hdiv : (2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 2 : ℝ))) / ρ =
      2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp [ρ]
    have hsplit : (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      norm_num
    rw [hsplit]
    field_simp
  have hB1' : κ.real B₁ ≤
      2 ^ 10 * Real.sqrt C6 * C3 * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    rw [hdiv] at hB1_raw
    have hsqrt := sqrt_le_sqrt_mul_pow_three hC6 hm0 hl
    have hm9 := pow_le_two_pow_mul_rpow hm1 hmN 9
    have hstep1 : 2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * ((Real.sqrt C6 * mN ^ 3) * (C3 * mN ^ 6)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h1 : Real.sqrt (l : ℝ) * (C3 * mN ^ 6) ≤
          (Real.sqrt C6 * mN ^ 3) * (C3 * mN ^ 6) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg hC3 (pow_nonneg hm0 6))
      have h2 : 2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) ≤
          2 * ((Real.sqrt C6 * mN ^ 3) * (C3 * mN ^ 6)) := by
        calc 2 * Real.sqrt (l : ℝ) * (C3 * mN ^ 6) =
              2 * (Real.sqrt (l : ℝ) * (C3 * mN ^ 6)) := by ring
          _ ≤ 2 * ((Real.sqrt C6 * mN ^ 3) * (C3 * mN ^ 6)) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
    have hstep2 : 2 * ((Real.sqrt C6 * mN ^ 3) * (C3 * mN ^ 6)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) =
        2 * Real.sqrt C6 * C3 * mN ^ 9 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
    have hstep3 : 2 * Real.sqrt C6 * C3 * mN ^ 9 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 * Real.sqrt C6 * C3 * ((2 : ℝ) ^ 9 * (N : ℝ) ^ ((9 : ℝ) / 500)) *
          (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
      refine mul_le_mul_of_nonneg_left hm9 ?_
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hC3
    have hstep4 : 2 * Real.sqrt C6 * C3 * ((2 : ℝ) ^ 9 * (N : ℝ) ^ ((9 : ℝ) / 500)) *
          (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        2 ^ 10 * Real.sqrt C6 * C3 * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
      have hcomb : (N : ℝ) ^ ((9 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 4 : ℝ)) =
          (N : ℝ) ^ (-(29 / 125 : ℝ)) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        norm_num
      have hle : (N : ℝ) ^ (-(29 / 125 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      calc 2 * Real.sqrt C6 * C3 * ((2 : ℝ) ^ 9 * (N : ℝ) ^ ((9 : ℝ) / 500)) *
            (N : ℝ) ^ (-(1 / 4 : ℝ))
          = 2 ^ 10 * Real.sqrt C6 * C3 *
              ((N : ℝ) ^ ((9 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
        _ = 2 ^ 10 * Real.sqrt C6 * C3 * (N : ℝ) ^ (-(29 / 125 : ℝ)) := by rw [hcomb]
        _ ≤ 2 ^ 10 * Real.sqrt C6 * C3 * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hle ?_
            positivity
    exact hB1_raw.trans (le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3 hstep4)))
  -- Gaussian second-moment bound on `B₂`
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorX_any D hτ N φ hφ)
  have hB2_eq : κ.real B₂ = G.real {Z : Config N | Y < ‖X Z‖} := by
    have hset : MeasurableSet {Z : Config N | Y < ‖X Z‖} :=
      measurableSet_lt measurable_const hXmeas.norm
    have hpre : B₂ = Prod.fst ⁻¹' {Z : Config N | Y < ‖X Z‖} := rfl
    change κ.real B₂ = G.real {Z : Config N | Y < ‖X Z‖}
    rw [hpre, ← map_measureReal_apply measurable_fst hset]
    rw [show κ.map Prod.fst = G from mixtureCoupling_fst hbase hW hτ N]
  have hB2_raw : G.real {Z : Config N | Y < ‖X Z‖} ≤
      (PathLossMixture.gaussPLXPolyConst C3 C6 * mN ^ 18) / Y ^ 2 := by
    simpa [G, X, Y] using
      measureReal_norm_gaussPLVectorX_gt_le (T := T) (f := f) D hτ φ hφ horth
        hC3 hC6 hm1 hCb hl hY N
  have hB2' : κ.real B₂ ≤
      2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6 * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    rw [hB2_eq]
    refine hB2_raw.trans ?_
    have hYsq : Y ^ 2 = (N : ℝ) ^ (1 / 25 : ℝ) := by
      dsimp [Y]
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 50 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    have hm18 := pow_le_two_pow_mul_rpow hm1 hmN 18
    have hC0 := gaussPLXPolyConst_nonneg' (C3 := C3) (C6 := C6) hC6
    calc (PathLossMixture.gaussPLXPolyConst C3 C6 * mN ^ 18) / Y ^ 2
        = PathLossMixture.gaussPLXPolyConst C3 C6 *
            (mN ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by
          rw [hYsq, div_eq_mul_inv, ← Real.rpow_neg hNpos.le (1 / 25 : ℝ)]
          ring
      _ ≤ PathLossMixture.gaussPLXPolyConst C3 C6 *
            ((2 : ℝ) ^ 18 * (N : ℝ) ^ ((18 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact mul_le_mul_of_nonneg_right hm18 (Real.rpow_nonneg hNpos.le _)
      _ = 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6 * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
          have hcomb : (N : ℝ) ^ ((18 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 25 : ℝ)) =
              (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
            rw [← Real.rpow_add hNpos]
            congr 1
            norm_num
          rw [show PathLossMixture.gaussPLXPolyConst C3 C6 *
                ((2 : ℝ) ^ 18 * (N : ℝ) ^ ((18 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 25 : ℝ))) =
              PathLossMixture.gaussPLXPolyConst C3 C6 * (2 : ℝ) ^ 18 *
                ((N : ℝ) ^ ((18 : ℝ) / 500) * (N : ℝ) ^ (-(1 / 25 : ℝ))) by ring, hcomb]
          ring
  calc κ.real (B₁ ∪ B₂) ≤ κ.real B₁ + κ.real B₂ := measureReal_union_le B₁ B₂
    _ ≤ 2 ^ 10 * Real.sqrt C6 * C3 * (N : ℝ) ^ (-(1 / 250 : ℝ)) +
          2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6 * (N : ℝ) ^ (-(1 / 250 : ℝ)) :=
        add_le_add hB1' hB2'
    _ = (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ)) := by ring

/-- **(M2) Quadratic-form difference tail.** On the coupling, the
difference of the quadratic forms exceeds `MB ρ (2Y + ρ)` with probability at
most `Cbad N^{-1/250}`; since `ρ = N^{-1/4}`, `Y = N^{1/50}` and
`MB ρ (2Y + ρ) ≤ N^{-1/8}` eventually, the quadratic-form difference is
`≤ N^{-1/8}` outside a bad event of probability `O(N^{-1/250})`. -/
lemma mixture_quadForm_diff_tail_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) {N : ℕ} (hN : 1 ≤ N)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 mN MB : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hmN : mN ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ))
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (hl : (l : ℝ) ≤ C6 * mN ^ 6) (hMB0 : 0 ≤ MB)
    (hBnorm : ‖gaussPLTubeCovMatrix D τ φ hφ‖ ≤ MB) :
    (mixtureCoupling f W N τ).real
        {p : Config N × Config N |
          MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
              (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) <
            |gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                (gaussPLVectorX D.Φ τ φ p.1) -
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                (gaussPLVectorX D.Φ τ φ p.2)|} ≤
      (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
  classical
  let κ := mixtureCoupling f W N τ
  haveI hκprob : IsProbabilityMeasure κ :=
    mixtureCoupling_isProbabilityMeasure hbase hW hτ N
  let B := gaussPLTubeCovMatrix D τ φ hφ
  let X : Config N → PathLossMixture.Euc l :=
    fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  let bad : Set (Config N × Config N) :=
    {p : Config N × Config N |
        (N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖} ∪
      {p : Config N × Config N | (N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖}
  have hbad := mixture_bad_prob_bound (T := T) (f := f) hbase D hW hτ hN
    φ hφ horth hC3 hC6 hm1 hmN hCb hl
  have hsub : {p : Config N × Config N |
        MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) <
          |gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ p.1) -
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ p.2)|} ⊆ bad := by
    intro p hp
    by_contra hbp
    have hb1 : ¬ ((N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖) :=
      fun h => hbp (Or.inl h)
    have hb2 : ¬ ((N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖) :=
      fun h => hbp (Or.inr h)
    have hclose : ‖X p.1 - X p.2‖ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := le_of_not_gt hb1
    have hx : ‖X p.1‖ ≤ (N : ℝ) ^ (1 / 50 : ℝ) := le_of_not_gt hb2
    have h := quadForm_abs_sub_le_of_close B hMB0 hBnorm hclose hx
    exact not_lt_of_ge h hp
  calc κ.real {p : Config N × Config N |
        MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
            (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) <
          |gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ p.1) -
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ p.2)|}
      ≤ κ.real bad := measureReal_mono hsub
    _ ≤ (2 ^ 10 * Real.sqrt C6 * C3 +
          2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
        simpa [κ, bad, B] using hbad

/-- **(M3) Quadratic-loss transfer from the Gaussian to the mixture law.**
For large `N` and `S ≥ 1`, the mixture probability of the upper event at
threshold `5S/12` is bounded by the Gaussian probability at threshold `S/3`
plus `Cerr N^{-1/250}`. -/
theorem mixture_quadraticLoss_transfer {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {M : ℝ} (MB : ℝ) (hMB0 : 0 ≤ MB) {C3 C6 : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) :
    ∃ Cerr : ℝ, 0 ≤ Cerr ∧
      ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
      ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        ∀ (mN : ℝ), 1 ≤ mN → mN ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6)) →
        (l : ℝ) ≤ C6 * mN ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        1 ≤ S → ‖B‖ ≤ MB →
          (referenceLaw f W N .mixture τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} ≤
            (referenceLaw f (fun _ => 0) N .gaussian τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
            Cerr * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
  classical
  let Cbad : ℝ :=
    2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (eventually_quad_transfer_small MB (1 / 24) hMB0 (by norm_num))
  refine ⟨max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)), ?_, ?_⟩
  · have hsqrt0 : 0 ≤ Real.sqrt C6 := Real.sqrt_nonneg _
    have hC0 : 0 ≤ PathLossMixture.gaussPLXPolyConst C3 C6 :=
      gaussPLXPolyConst_nonneg' (C3 := C3) (C6 := C6) hC6
    have hbad0 : 0 ≤ Cbad := by
      dsimp [Cbad]
      positivity
    exact le_trans hbad0 (le_max_left _ _)
  · intro W hW N hN τ hτ0 hτT l φ hφ horth mN hm1 hmN hCb hl
    dsimp only
    intro hS1 hBnorm
    let B := gaussPLTubeCovMatrix D τ φ hφ
    let S := gaussPLMatrixEnergy B
    have hS1' : 1 ≤ S := hS1
    have hBnorm' : ‖B‖ ≤ MB := hBnorm
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hτprof : τ ∈ profileTimeInterval T := ⟨le_of_lt hτ0, by linarith [hτT, hbase.hT]⟩
    let κ := mixtureCoupling f W N τ
    haveI hκprob : IsProbabilityMeasure κ :=
      mixtureCoupling_isProbabilityMeasure hbase hW hτprof N
    let G := referenceLaw f (fun _ => 0) N .gaussian τ
    let Q := referenceLaw f W N .mixture τ
    let P : Config N → ℝ :=
      fun Z => gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)
    have hPmeas : Measurable P :=
      measurable_gaussPLQuadraticForm B (measurable_gaussPLVectorX_any D hτprof N φ hφ)
    have hAmeas : MeasurableSet {Z : Config N | 5 * S / 12 < P Z} :=
      measurableSet_lt measurable_const hPmeas
    have hBmeas : MeasurableSet {Z : Config N | S / 3 < P Z} :=
      measurableSet_lt measurable_const hPmeas
    let bad : Set (Config N × Config N) :=
      {p : Config N × Config N |
          (N : ℝ) ^ (-(1 / 4 : ℝ)) <
            ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
              WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖} ∪
        {p : Config N × Config N |
          (N : ℝ) ^ (1 / 50 : ℝ) <
            ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖}
    have hbad_bound : κ.real bad ≤ Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
      have h := mixture_bad_prob_bound (T := T) (f := f) hbase D hW hτprof
        (by omega : 1 ≤ N) φ hφ horth hC3 hC6 hm1 hmN hCb hl
      simpa [κ, bad, Cbad] using h
    by_cases hNlt : N < N0
    · -- small `N`: absorb the trivial bound
      have hQprob : IsProbabilityMeasure Q :=
        isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile hbase hτprof hW N
      have hle_one : Q.real {Z : Config N | 5 * S / 12 < P Z} ≤ 1 :=
        measureReal_le_one
      have hN0pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (show 0 < N0 by omega)
      have hNle : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_of_lt hNlt)
      have hpowle : (N : ℝ) ^ (1 / 250 : ℝ) ≤ (N0 : ℝ) ^ (1 / 250 : ℝ) :=
        Real.rpow_le_rpow hNpos.le hNle (by norm_num)
      have hNinv : (N0 : ℝ) ^ (-(1 / 250 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
        rw [Real.rpow_neg hN0pos.le, Real.rpow_neg hNpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) hpowle
      have hCbad0 : 0 ≤ Cbad := by
        dsimp [Cbad]
        have hC0 : 0 ≤ PathLossMixture.gaussPLXPolyConst C3 C6 :=
          gaussPLXPolyConst_nonneg' (C3 := C3) (C6 := C6) hC6
        positivity
      have hCerr0 : 0 ≤ max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) :=
        le_trans hCbad0 (le_max_left _ _)
      have hCerr_ge : (N0 : ℝ) ^ (1 / 250 : ℝ) ≤
          max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) := le_max_right _ _
      have hone : (N0 : ℝ) ^ (1 / 250 : ℝ) * (N0 : ℝ) ^ (-(1 / 250 : ℝ)) = 1 := by
        rw [← Real.rpow_add hN0pos]
        norm_num
      have hge1 : (1 : ℝ) ≤ max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) *
          (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
        calc (1 : ℝ) = (N0 : ℝ) ^ (1 / 250 : ℝ) * (N0 : ℝ) ^ (-(1 / 250 : ℝ)) := hone.symm
          _ ≤ max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
              exact mul_le_mul hCerr_ge hNinv (Real.rpow_nonneg hN0pos.le _) hCerr0
      calc Q.real {Z : Config N | 5 * S / 12 < P Z}
          ≤ 1 := hle_one
        _ ≤ max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) * (N : ℝ) ^ (-(1 / 250 : ℝ)) := hge1
        _ ≤ G.real {Z : Config N | S / 3 < P Z} +
              max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
            have hGnonneg : 0 ≤ G.real {Z : Config N | S / 3 < P Z} := measureReal_nonneg
            linarith
    · -- main case: `N ≥ N0`
      have hNgeN0 : N0 ≤ N := le_of_not_gt hNlt
      have hsmall0 := hN0 N hNgeN0
      let ρ : ℝ := (N : ℝ) ^ (-(1 / 4 : ℝ))
      let Y : ℝ := (N : ℝ) ^ (1 / 50 : ℝ)
      let δ : ℝ := MB * ρ * (2 * Y + ρ)
      have hδsmall : δ ≤ 1 / 24 := hsmall0
      have hδgap : δ < ((5 / 12 : ℝ) - 1 / 3) * S := by
        have : ((5 / 12 : ℝ) - 1 / 3) * S = S / 12 := by ring
        rw [this]
        have hSpos : 0 < S := by linarith
        have h12 : (1 / 24 : ℝ) < S / 12 := by nlinarith
        linarith
      have hsubset : {p : Config N × Config N | 5 * S / 12 < P p.2} ⊆
          Prod.fst ⁻¹' {Z : Config N | S / 3 < P Z} ∪ bad := by
        intro p hp
        by_cases hbadp : p ∈ bad
        · exact Or.inr hbadp
        · refine Or.inl ?_
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          have hb1 : ¬ ((N : ℝ) ^ (-(1 / 4 : ℝ)) <
              ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
                WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖) := by
            intro h; exact hbadp (Or.inl h)
          have hb2 : ¬ ((N : ℝ) ^ (1 / 50 : ℝ) <
              ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖) := by
            intro h; exact hbadp (Or.inr h)
          have hclose : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
              WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖ ≤ ρ :=
            le_of_not_gt hb1
          have hx : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖ ≤ Y :=
            le_of_not_gt hb2
          have hys : (5 / 12 : ℝ) * S ≤ P p.2 := by
            rw [show (5 / 12 : ℝ) * S = 5 * S / 12 by ring]
            exact le_of_lt hp
          have htrans := quadForm_transfer_pointwise (θx := (1 / 3 : ℝ)) (θy := (5 / 12 : ℝ))
            B hMB0 hBnorm' (le_refl δ) hδgap hclose hx hys
          have hEq : (1 / 3 : ℝ) * S = S / 3 := by ring
          rwa [hEq] at htrans
      calc Q.real {Z : Config N | 5 * S / 12 < P Z}
          = κ.real {p : Config N × Config N | 5 * S / 12 < P p.2} := by
            have hpre : {p : Config N × Config N | 5 * S / 12 < P p.2} =
                Prod.snd ⁻¹' {Z : Config N | 5 * S / 12 < P Z} := rfl
            rw [hpre]
            have := map_measureReal_apply (μ := κ) (f := Prod.snd) measurable_snd hAmeas
            rw [show κ.map Prod.snd = Q from mixtureCoupling_snd hbase hW hτprof N] at this
            exact this
        _ ≤ κ.real (Prod.fst ⁻¹' {Z : Config N | S / 3 < P Z}) + κ.real bad := by
            have hmono := measureReal_mono (μ := κ) (s₁ := {p | 5 * S / 12 < P p.2})
              (s₂ := Prod.fst ⁻¹' {Z | S / 3 < P Z} ∪ bad) hsubset
            have hunion := measureReal_union_le (μ := κ)
              (Prod.fst ⁻¹' {Z | S / 3 < P Z}) bad
            linarith
        _ = G.real {Z : Config N | S / 3 < P Z} + κ.real bad := by
            congr 1
            have hpre : Prod.fst ⁻¹' {Z : Config N | S / 3 < P Z} =
                {p : Config N × Config N | S / 3 < P p.1} := rfl
            rw [hpre]
            have := map_measureReal_apply (μ := κ) (f := Prod.fst) measurable_fst hBmeas
            rw [show κ.map Prod.fst = G from mixtureCoupling_fst hbase hW hτprof N] at this
            exact this.symm
        _ ≤ G.real {Z : Config N | S / 3 < P Z} +
              max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
            have hCbad_le : Cbad ≤ max Cbad ((N0 : ℝ) ^ (1 / 250 : ℝ)) := le_max_left _ _
            have hNpow_nn : 0 ≤ (N : ℝ) ^ (-(1 / 250 : ℝ)) := Real.rpow_nonneg hNpos.le _
            have := mul_le_mul_of_nonneg_right hCbad_le hNpow_nn
            linarith

/-- **(M4) One-step CDF sandwich** at a fixed `N` and threshold `x`:
if the coupling bad event has the Markov bound and the vector closeness is
below `δ` in normalized units, the mixture CDF at `x` is sandwiched between
Gaussian CDFs at `x + δ` and `x - δ` up to the bad-event probability. -/
lemma mixture_CDF_transfer_at {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    {N : ℕ} (hN : 2 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ T)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 mN MB S0 δ x : ℝ}
    (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ mN)
    (hmN : mN ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ))
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * mN ^ 6))
    (hl : (l : ℝ) ≤ C6 * mN ^ 6)
    (hMB0 : 0 ≤ MB)
    (hBnorm : ‖gaussPLTubeCovMatrix D τ φ hφ‖ ≤ MB)
    (hS0 : 0 < S0)
    (hS0le : S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ))
    (hδ0 : 0 < δ)
    (hδ : MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
        (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      δ * Real.sqrt (2 * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ))) :
    let B := gaussPLTubeCovMatrix D τ φ hφ
    let d := Real.sqrt (2 * gaussPLMatrixEnergy B)
    (referenceLaw f W N .mixture τ).real
        {Z : Config N | gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} ≤
      (referenceLaw f (fun _ => 0) N .gaussian τ).real
        {Z : Config N | gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x + δ} +
      (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ)) ∧
    (referenceLaw f (fun _ => 0) N .gaussian τ).real
        {Z : Config N | gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x - δ} ≤
      (referenceLaw f W N .mixture τ).real
        {Z : Config N | gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} +
      (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
  classical
  have _ : 0 < δ := hδ0
  dsimp only
  let B : Matrix (Fin l) (Fin l) ℝ := gaussPLTubeCovMatrix D τ φ hφ
  let S : ℝ := gaussPLMatrixEnergy B
  let Cbad : ℝ :=
    2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6
  have hSpos : 0 < S := lt_of_lt_of_le hS0 hS0le
  have hdpos : 0 < Real.sqrt (2 * S) := Real.sqrt_pos.mpr (by linarith)
  have hτprof : τ ∈ profileTimeInterval T := ⟨le_of_lt hτ0, by linarith [hτT, hbase.hT]⟩
  let κ := mixtureCoupling f W N τ
  haveI hκprob : IsProbabilityMeasure κ :=
    mixtureCoupling_isProbabilityMeasure hbase hW hτprof N
  let G := referenceLaw f (fun _ => 0) N .gaussian τ
  let Q := referenceLaw f W N .mixture τ
  let F : Config N → ℝ :=
    fun Z => gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)
  let X : Config N → PathLossMixture.Euc l :=
    fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  have hFmeas : Measurable F :=
    measurable_gaussPLQuadraticForm B (measurable_gaussPLVectorX_any D hτprof N φ hφ)
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorX_any D hτprof N φ hφ)
  have hAmeas : ∀ y : ℝ, MeasurableSet {Z : Config N | F Z / Real.sqrt (2 * S) ≤ y} := by
    intro y
    exact measurableSet_le (hFmeas.div measurable_const) measurable_const
  let bad : Set (Config N × Config N) :=
    {p : Config N × Config N |
        (N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖} ∪
      {p : Config N × Config N | (N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖}
  have hbad_bound : κ.real bad ≤ Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    have h := mixture_bad_prob_bound (T := T) (f := f) hbase D hW hτprof
      (by omega : 1 ≤ N) φ hφ horth hC3 hC6 hm1 hmN hCb hl
    simpa [κ, bad, Cbad, X] using h
  -- deterministic sandwich at the two thresholds
  have hstep_upper : ∀ p : Config N × Config N, p ∉ bad →
      F p.2 / Real.sqrt (2 * S) ≤ x → F p.1 / Real.sqrt (2 * S) ≤ x + δ := by
    intro p hbp hp
    have hb1 : ¬ ((N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖) := fun h => hbp (Or.inl h)
    have hb2 : ¬ ((N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖) := fun h => hbp (Or.inr h)
    have hclose : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      le_of_not_gt hb1
    have hx : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖ ≤ (N : ℝ) ^ (1 / 50 : ℝ) :=
      le_of_not_gt hb2
    have habs := quadForm_abs_sub_le_of_close B hMB0 hBnorm hclose hx
    have hle : |F p.1 - F p.2| ≤ δ * Real.sqrt (2 * S) := le_trans habs hδ
    have hp' : F p.2 ≤ x * Real.sqrt (2 * S) := (div_le_iff₀ hdpos).mp hp
    have hgt : F p.1 - F p.2 ≤ δ * Real.sqrt (2 * S) := (abs_le.mp hle).2
    have h2 : F p.1 ≤ (x + δ) * Real.sqrt (2 * S) := by
      have : F p.1 ≤ F p.2 + δ * Real.sqrt (2 * S) := by linarith
      nlinarith
    exact (div_le_iff₀ hdpos).mpr h2
  have hstep_lower : ∀ p : Config N × Config N, p ∉ bad →
      F p.1 / Real.sqrt (2 * S) ≤ x - δ → F p.2 / Real.sqrt (2 * S) ≤ x := by
    intro p hbp hp
    have hb1 : ¬ ((N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖) := fun h => hbp (Or.inl h)
    have hb2 : ¬ ((N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖) := fun h => hbp (Or.inr h)
    have hclose : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1) -
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.2)‖ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      le_of_not_gt hb1
    have hx : ‖WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ p.1)‖ ≤ (N : ℝ) ^ (1 / 50 : ℝ) :=
      le_of_not_gt hb2
    have habs := quadForm_abs_sub_le_of_close B hMB0 hBnorm hclose hx
    have hle : |F p.1 - F p.2| ≤ δ * Real.sqrt (2 * S) := le_trans habs hδ
    have hp' : F p.1 ≤ (x - δ) * Real.sqrt (2 * S) := (div_le_iff₀ hdpos).mp hp
    have hlt : F p.2 - F p.1 ≤ δ * Real.sqrt (2 * S) := by
      have := (abs_le.mp hle).1
      linarith
    have h2 : F p.2 ≤ x * Real.sqrt (2 * S) := by
      have : F p.2 ≤ F p.1 + δ * Real.sqrt (2 * S) := by linarith
      nlinarith
    exact (div_le_iff₀ hdpos).mpr h2
  have hsubset_upper : {p : Config N × Config N |
        F p.2 / Real.sqrt (2 * S) ≤ x} ⊆
      Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} ∪ bad := by
    intro p hp
    by_cases hbp : p ∈ bad
    · exact Or.inr hbp
    · exact Or.inl (hstep_upper p hbp hp)
  have hsubset_lower : {p : Config N × Config N |
        F p.2 / Real.sqrt (2 * S) ≤ x}ᶜ ∩
        {p : Config N × Config N | F p.1 / Real.sqrt (2 * S) ≤ x - δ} ⊆ bad := by
    intro p hp
    rcases hp with ⟨hnot2, hp1⟩
    by_contra hbp
    exact hnot2 (hstep_lower p hbp hp1)
  have hupper : Q.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} ≤
      G.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} +
        Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    calc Q.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x}
        = κ.real {p : Config N × Config N | F p.2 / Real.sqrt (2 * S) ≤ x} := by
          have hpre : {p : Config N × Config N | F p.2 / Real.sqrt (2 * S) ≤ x} =
              Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} := rfl
          rw [hpre]
          have hmap := map_measureReal_apply (μ := κ) (f := Prod.snd) measurable_snd (hAmeas x)
          rw [show κ.map Prod.snd = Q from mixtureCoupling_snd hbase hW hτprof N] at hmap
          exact hmap
      _ ≤ κ.real (Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ}) +
            κ.real bad := by
          have hmono := measureReal_mono (μ := κ)
            (s₁ := {p : Config N × Config N | F p.2 / Real.sqrt (2 * S) ≤ x})
            (s₂ := Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} ∪ bad)
            hsubset_upper
          have hunion := measureReal_union_le (μ := κ)
            (Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ}) bad
          linarith
      _ = G.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} + κ.real bad := by
          congr 1
          have hpre : Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} =
              {p : Config N × Config N | F p.1 / Real.sqrt (2 * S) ≤ x + δ} := rfl
          rw [hpre]
          have hmap := map_measureReal_apply (μ := κ) (f := Prod.fst) measurable_fst (hAmeas (x + δ))
          rw [show κ.map Prod.fst = G from mixtureCoupling_fst hbase hW hτprof N] at hmap
          exact hmap.symm
      _ ≤ G.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x + δ} +
            Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by linarith [hbad_bound]
  have hlower : G.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x - δ} ≤
      Q.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} +
        Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
    have hbad_meas : MeasurableSet bad := by
      have h1 : MeasurableSet {p : Config N × Config N |
          (N : ℝ) ^ (-(1 / 4 : ℝ)) < ‖X p.1 - X p.2‖} :=
        measurableSet_lt measurable_const ((hXmeas.comp measurable_fst).sub
          (hXmeas.comp measurable_snd)).norm
      have h2 : MeasurableSet {p : Config N × Config N |
          (N : ℝ) ^ (1 / 50 : ℝ) < ‖X p.1‖} :=
        measurableSet_lt measurable_const ((hXmeas.comp measurable_fst).norm)
      exact h1.union h2
    -- `G(D_{x-δ}) = κ(D_{x-δ} on fst) ≤ κ(D_x on snd) + κ bad`
    have hsubset_lower' : {p : Config N × Config N |
          F p.1 / Real.sqrt (2 * S) ≤ x - δ} ⊆
        Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} ∪ bad := by
      intro p hp
      by_cases hbp : p ∈ bad
      · exact Or.inr hbp
      · exact Or.inl (hstep_lower p hbp hp)
    calc G.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x - δ}
        = κ.real {p : Config N × Config N | F p.1 / Real.sqrt (2 * S) ≤ x - δ} := by
          have hpre : {p : Config N × Config N | F p.1 / Real.sqrt (2 * S) ≤ x - δ} =
              Prod.fst ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x - δ} := rfl
          rw [hpre]
          have hmap := map_measureReal_apply (μ := κ) (f := Prod.fst) measurable_fst
            (hAmeas (x - δ))
          rw [show κ.map Prod.fst = G from mixtureCoupling_fst hbase hW hτprof N] at hmap
          exact hmap
      _ ≤ κ.real (Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x}) + κ.real bad := by
          have hmono := measureReal_mono (μ := κ)
            (s₁ := {p : Config N × Config N | F p.1 / Real.sqrt (2 * S) ≤ x - δ})
            (s₂ := Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} ∪ bad)
            hsubset_lower'
          have hunion := measureReal_union_le (μ := κ)
            (Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x}) bad
          linarith
      _ = Q.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} + κ.real bad := by
          congr 1
          have hpre : Prod.snd ⁻¹' {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} =
              {p : Config N × Config N | F p.2 / Real.sqrt (2 * S) ≤ x} := rfl
          rw [hpre]
          have hmap := map_measureReal_apply (μ := κ) (f := Prod.snd) measurable_snd (hAmeas x)
          rw [show κ.map Prod.snd = Q from mixtureCoupling_snd hbase hW hτprof N] at hmap
          exact hmap.symm
      _ ≤ Q.real {Z : Config N | F Z / Real.sqrt (2 * S) ≤ x} +
            Cbad * (N : ℝ) ^ (-(1 / 250 : ℝ)) := by linarith [hbad_bound]
  exact ⟨hupper, hlower⟩

/-- **(M4) Slutsky transfer of the quadratic-form CDF limit.** If the
Gaussian CDF of the empirical quadratic form converges to the standard normal
CDF at every threshold, the same holds for the mixture CDF under the coupling
of `MixtureCoupling`. -/
theorem mixture_quadraticCDF_tendsto {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    (m : ℕ → ℕ) {C3 C6 : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ)
    (hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a))
    (horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)))
    (hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6))
    (hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6)
    (hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T)
    (hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ))
    (MB : ℝ) (hMB0 : 0 ≤ MB)
    (hMB : ∀ᶠ N : ℕ in atTop,
      ‖gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)‖ ≤ MB)
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)))
    (hG : ∀ y : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ y})
      atTop (𝓝 (standardNormalCDF y))) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x})
      atTop (𝓝 (standardNormalCDF x)) := by
  classical
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont := continuous_standardNormalCDF'.continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδcont⟩ := hcont (ε / 3) (by positivity)
  let dlt : ℝ := δ / 2
  have hdltpos : 0 < dlt := by dsimp [dlt]; linarith
  have hPhi_plus : |standardNormalCDF (x + dlt) - standardNormalCDF x| < ε / 3 := by
    have hdist : dist (x + dlt) x < δ := by
      rw [Real.dist_eq, show x + dlt - x = dlt by ring, abs_of_pos hdltpos]
      dsimp [dlt]
      linarith
    simpa [Real.dist_eq] using hδcont (x := x + dlt) hdist
  have hPhi_minus : |standardNormalCDF (x - dlt) - standardNormalCDF x| < ε / 3 := by
    have hdist : dist (x - dlt) x < δ := by
      rw [Real.dist_eq, show x - dlt - x = -dlt by ring, abs_neg, abs_of_pos hdltpos]
      dsimp [dlt]
      linarith
    simpa [Real.dist_eq] using hδcont (x := x - dlt) hdist
  -- eventual hypotheses
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp (hG (x + dlt)) (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (hG (x - dlt)) (ε / 3) (by positivity)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp
    (eventually_quad_transfer_small MB (dlt * Real.sqrt (2 * S0)) hMB0 (by positivity))
  have hCbad_tend : Tendsto (fun N : ℕ =>
      (2 ^ 10 * Real.sqrt C6 * C3 +
          2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) *
        (N : ℝ) ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
    have hbase_tend : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => x ^ (-(1 / 250 : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 250)
      exact h.comp tendsto_natCast_atTop_atTop
    have := hbase_tend.const_mul
      (2 ^ 10 * Real.sqrt C6 * C3 + 2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6)
    simpa [mul_comm] using this
  obtain ⟨N4, hN4⟩ := Metric.tendsto_atTop.mp hCbad_tend (ε / 3) (by positivity)
  obtain ⟨Nτ, hNτ⟩ := Filter.eventually_atTop.mp hτ
  obtain ⟨Nm, hNm⟩ := Filter.eventually_atTop.mp hm
  obtain ⟨Nl, hNl⟩ := Filter.eventually_atTop.mp hl
  obtain ⟨NMB, hNMB⟩ := Filter.eventually_atTop.mp hMB
  obtain ⟨NS, hNS⟩ := Filter.eventually_atTop.mp hS0le
  refine ⟨max N1 (max N2 (max N3 (max N4 (max Nτ (max Nm (max Nl (max NMB
      (max NS 2)))))))), ?_⟩
  intro N hN
  simp only [max_le_iff] at hN
  rcases hN with ⟨hN1', hN2', hN3', hN4', hNτ', hNm', hNl', hNMB', hNS', h2N'⟩
  -- instantiate the one-step sandwich
  have hδarg : MB * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
      (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      dlt * Real.sqrt (2 * gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) := by
    have hsmall := hN3 N hN3'
    have hsq : Real.sqrt (2 * S0) ≤ Real.sqrt
        (2 * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) :=
      Real.sqrt_le_sqrt (by linarith [hNS N hNS'])
    exact hsmall.trans (mul_le_mul_of_nonneg_left hsq hdltpos.le)
  have htr := mixture_CDF_transfer_at (T := T) (f := f) hbase D hW (x := x) (δ := dlt)
    (hN := h2N') (hτ0 := (hNτ N hNτ').1) (hτT := (hNτ N hNτ').2)
    (φ := φ N) (hφ := hφ N) (horth := horth N)
    (hC3 := hC3) (hC6 := hC6) (hm1 := (hNm N hNm').1) (hmN := (hNm N hNm').2)
    (hCb := hCb N) (hl := hNl N hNl') (hMB0 := hMB0) (hBnorm := hNMB N hNMB')
    (hS0 := hS0) (hS0le := hNS N hNS') (hδ0 := hdltpos) (hδ := hδarg)
  dsimp only at htr
  rcases htr with ⟨hup, hlow⟩
  -- convert the Gaussian `dist` bounds
  have hGp := hN1 N hN1'
  rw [Real.dist_eq] at hGp
  have hGp' : (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x + dlt} <
      standardNormalCDF (x + dlt) + ε / 3 := by
    have := (abs_lt.mp hGp).2
    linarith
  have hGm := hN2 N hN2'
  rw [Real.dist_eq] at hGm
  have hGm' : standardNormalCDF (x - dlt) - ε / 3 <
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x - dlt} := by
    have := (abs_lt.mp hGm).1
    linarith
  have hcbad := hN4 N hN4'
  rw [Real.dist_eq] at hcbad
  have hcbad' : (2 ^ 10 * Real.sqrt C6 * C3 +
        2 ^ 18 * PathLossMixture.gaussPLXPolyConst C3 C6) * (N : ℝ) ^ (-(1 / 250 : ℝ)) <
      ε / 3 := by
    have := (abs_lt.mp hcbad).2
    simpa using this
  have hPhiP : standardNormalCDF (x + dlt) < standardNormalCDF x + ε / 3 := by
    have := (abs_lt.mp hPhi_plus).2
    linarith
  have hPhiM : standardNormalCDF x - ε / 3 < standardNormalCDF (x - dlt) := by
    have := (abs_lt.mp hPhi_minus).1
    linarith
  -- combine the two sides
  have hupper : (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x} <
      standardNormalCDF x + ε := by
    linarith [hup, hGp', hcbad', hPhiP]
  have hlower : standardNormalCDF x - ε <
      (referenceLaw f W N .mixture (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ x} := by
    linarith [hGm', hlow, hcbad', hPhiM]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end

end RieszChaos
