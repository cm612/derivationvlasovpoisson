module
public import RepulsiveChaos.Likelihood.Outer.NearForce

/-! A07: truncation at the scattering-square radius. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

noncomputable def outerTruncatedForce (ε σ y : ℝ) (x : Pos) : Pos :=
  if y < ‖x‖ then coreForce ε σ x else 0

theorem outer_truncated_caps {ε σ y : ℝ} (hε : 0 < ε) (hσ : 0 < σ)
    (hσ' : σ < 1) (hy : 0 < y) :
    let K := outerTruncatedForce ε σ y
    Measurable K ∧ (∀ x, ‖K x‖ ≤ y⁻¹^2) ∧
    (∀ x, ‖K x‖^2 ≤ 16*(y+‖x‖)^(-(4:ℝ))) := by
  let K := outerTruncatedForce ε σ y
  have hK : Measurable K := Measurable.ite
    (measurableSet_lt measurable_const continuous_norm.measurable)
    (coreForce_bound hε hσ hσ').1.measurable measurable_const
  refine ⟨hK,?_,?_⟩
  · intro x
    unfold outerTruncatedForce
    split
    · rename_i hx
      have hx0 : 0 < ‖x‖ := hy.trans hx
      have hk := outer_core_le_coulomb hε hσ hσ' x
      rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two] at hk
      rw [← inv_pow] at hk
      exact hk.trans (pow_le_pow_left₀ (inv_nonneg.mpr hx0.le) (inv_anti₀ hy hx.le) 2)
    · rw [norm_zero]; positivity
  · intro x
    unfold outerTruncatedForce
    split
    · rename_i hx
      have hx0 : 0 < ‖x‖ := hy.trans hx
      have hk := outer_core_le_coulomb hε hσ hσ' x
      rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two] at hk
      have h1 : ‖coreForce ε σ x‖^2 ≤ (‖x‖^2)⁻¹^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hk 2
      refine h1.trans ?_
      rw [Real.rpow_neg (by positivity),show (4:ℝ) = (4:ℕ) by norm_num,
        Real.rpow_natCast,← inv_pow,← pow_mul]
      norm_num
      have hpow : (y+‖x‖)^4 ≤ 16*‖x‖^4 := by
        calc _ ≤ (2*‖x‖)^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
          _ = _ := by ring
      rw [← one_div,← div_eq_mul_inv]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hpow)
    · simp only [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]; positivity

theorem outer_truncated_square_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ y : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hy : 0 < y) (x : Pos) :
    (∫ z, ‖outerTruncatedForce ε σ y (x-z.1)‖^2 ∂markLaw f t) ≤
      16*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*
        (∫ w : Pos, (1+‖w‖)^(-(4:ℝ)))/y := by
  let K := outerTruncatedForce ε σ y
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let ρ := spatialDensity f t
  have hm : ∀ z, ‖ρ z‖ ≤ M := rho_bound' hf ht
  have hρ0 (z : Pos) : 0 ≤ ρ z := integral_nonneg (fun v => (hf.positive t ht (z,v)).le)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  obtain ⟨hKm,hKcap,hKsq⟩ := outer_truncated_caps hε hσ hσ' hy
  have hb2 (z : Pos) : ‖(‖K (x-z)‖^2 : ℝ)‖ ≤ (y⁻¹^2)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKcap _) 2
  change (∫ z, ‖K (x-z.1)‖^2 ∂markLaw f t) ≤ _
  rw [outer_mark_spatial hf ht (fun z => ‖K (x-z)‖^2)
      ((hKm.comp (measurable_const.sub measurable_id)).norm.pow_const 2) hb2]
  let w : Pos → ℝ := fun z => (y+‖z‖)^(-(4:ℝ))
  have hw : Integrable w := by
    simpa only [w,sub_zero] using CoulombCutoff.integrable_add_norm_rpow (α:=0) (δ:=y) (by norm_num) hy
  have hws : Integrable (fun z => w (x-z)) := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hw
  have hpt (z : Pos) : ρ z * ‖K (x-z)‖^2 ≤ (16*M)*w (x-z) := by
    calc _ ≤ ρ z * (16*w (x-z)) := mul_le_mul_of_nonneg_left (hKsq _) (hρ0 z)
      _ ≤ M * (16*w (x-z)) := mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_of_nonneg (hρ0 z)] using hm z) (by dsimp [w]; positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ z, (16*M)*w (x-z) := integral_mono_of_nonneg
      (ae_of_all _ fun z => mul_nonneg (hρ0 z) (sq_nonneg _)) (hws.const_mul _) (ae_of_all _ hpt)
    _ = _ := by
      rw [integral_const_mul,integral_sub_left_eq_self]
      have h := CoulombCutoff.integral_add_norm_rpow (α:=0) (δ:=y) hy
      simp only [sub_zero,zero_sub,Real.rpow_neg_one] at h
      rw [show (∫ z, w z) = y⁻¹*J from h]
      change 16*M*(y⁻¹*J) = 16*M*J/y
      ring

/-- Relative to the actual reference field, the truncation has only an O(y)
bias in one mark (when y is no smaller than the physical core squared). -/
theorem outer_truncated_bias {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ y : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hy : 0 < y)
    (hεy : ε^2 ≤ y) (x : Pos) :
    ‖forceMean (outerTruncatedForce ε σ y) f t x-E f t x‖ ≤
      16*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*y := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  let K := coreForce ε σ
  let K' := outerTruncatedForce ε σ y
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hK := coreForce_bound hε hσ hσ'
  have hK' := outer_truncated_caps hε hσ hσ' hy
  have hi : Integrable (fun z : Phase => K (x-z.1)) (markLaw f t) :=
    Integrable.of_bound (hK.1.measurable.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable _
      (ae_of_all _ fun z => hK.2 _)
  have hi' : Integrable (fun z : Phase => K' (x-z.1)) (markLaw f t) :=
    Integrable.of_bound (hK'.1.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable _
      (ae_of_all _ fun z => hK'.2.1 _)
  have he (z : Phase) : ‖K' (x-z.1)-K (x-z.1)‖ =
      if ‖x-z.1‖ ≤ y then ‖K (x-z.1)‖ else 0 := by
    unfold K'
    unfold outerTruncatedForce
    by_cases h : y < ‖x-z.1‖
    · simp [K,h,not_le.mpr h]
    · simp [K,h,le_of_not_gt h]
  have hdiff : ‖forceMean K' f t x-forceMean K f t x‖ ≤ 8*Real.pi*M*y := by
    unfold forceMean
    rw [← integral_sub hi' hi]
    exact (norm_integral_le_integral_norm _).trans (by simp_rw [he]; exact outer_core_near_row hf ht hε hσ hσ' hy x)
  calc
    _ ≤ ‖forceMean K' f t x-forceMean K f t x‖+‖forceMean K f t x-E f t x‖ := by
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 8*Real.pi*M*y+8*Real.pi*M*ε^2 := add_le_add hdiff (bias_bound hf ht hε hσ hσ' x)
    _ ≤ 16*Real.pi*M*y := by nlinarith [mul_le_mul_of_nonneg_left hεy (show 0 ≤ 8*Real.pi*M by positivity)]

end RepulsiveChaos
