module

public import RieszChaos.ProofsB.SoftReverse.RvsLindFourMain
public import RieszChaos.ProofsB.SoftReverse.RvsLindForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

namespace RieszChaos.ProofsB

/-- Hölder `3/4` on a probability space: `∫ g³ ≤ (∫ g⁴)^{3/4}` for `g ≥ 0`. -/
lemma rvs_holder34 {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (g : Ω → ℝ) (hgm : Measurable g) (hg0 : ∀ ω, 0 ≤ g ω)
    (hg4 : Integrable (fun ω => g ω ^ 4) ρ) :
    ∫ ω, g ω ^ 3 ∂ρ ≤ (∫ ω, g ω ^ 4 ∂ρ) ^ ((3 : ℝ) / 4) := by
  have hI0 : 0 ≤ ∫ ω, g ω ^ 4 ∂ρ := integral_nonneg fun ω => pow_nonneg (hg0 ω) 4
  have hg3 : Integrable (fun ω => g ω ^ 3) ρ := by
    refine ((integrable_const (1 : ℝ)).add hg4).mono' (hgm.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hg0 ω) 3)]
    simp only [Pi.add_apply]
    rcases le_total (g ω) 1 with h1 | h1
    · have : g ω ^ 3 ≤ 1 := pow_le_one₀ (hg0 ω) h1
      nlinarith [pow_nonneg (hg0 ω) 4]
    · have : g ω ^ 3 ≤ g ω ^ 4 := by
        have : g ω ^ 4 = g ω ^ 3 * g ω := by ring
        rw [this]
        nlinarith [pow_nonneg (hg0 ω) 3]
      nlinarith
  rcases hI0.eq_or_lt with hI | hI
  · -- the fourth moment vanishes, so `g = 0` a.e.
    have h0 : ∫ ω, g ω ^ 4 ∂ρ = 0 := hI.symm
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => pow_nonneg (hg0 ω) 4) hg4).1 h0
    have h3 : ∫ ω, g ω ^ 3 ∂ρ = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun ω => pow_nonneg (hg0 ω) 3) hg3]
      filter_upwards [hae] with ω hω
      have hg : g ω = 0 := pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0) |>.1 hω
      simp [hg]
    rw [h3, ← hI, Real.zero_rpow (by norm_num)]
  · set I := ∫ ω, g ω ^ 4 ∂ρ with hIdef
    set r := I ^ ((1 : ℝ) / 4) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hI _
    have hr4 : r ^ 4 = I := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hI.le]
      norm_num
    have hpt : ∀ ω, 4 * r * g ω ^ 3 ≤ 3 * g ω ^ 4 + r ^ 4 := fun ω => by
      have hnn : 0 ≤ 3 * g ω ^ 2 + 2 * g ω * r + r ^ 2 := by
        have := mul_nonneg (hg0 ω) hr0.le
        nlinarith [sq_nonneg (g ω), sq_nonneg r]
      nlinarith [mul_nonneg (sq_nonneg (g ω - r)) hnn]
    have hint : ∫ ω, 4 * r * g ω ^ 3 ∂ρ ≤ ∫ ω, (3 * g ω ^ 4 + r ^ 4) ∂ρ :=
      integral_mono (hg3.const_mul _) ((hg4.const_mul 3).add (integrable_const _)) hpt
    rw [integral_const_mul, integral_add (hg4.const_mul 3) (integrable_const _),
      integral_const_mul, integral_const] at hint
    simp only [probReal_univ, one_smul] at hint
    have hJ : r * ∫ ω, g ω ^ 3 ∂ρ ≤ r * r ^ 3 := by
      nlinarith [hint, hr4]
    have hJ2 : ∫ ω, g ω ^ 3 ∂ρ ≤ r ^ 3 := le_of_mul_le_mul_left hJ hr0
    calc ∫ ω, g ω ^ 3 ∂ρ ≤ r ^ 3 := hJ2
      _ = I ^ ((3 : ℝ) / 4) := by
        rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hI.le]
        norm_num

/-- Power mean: `(Σ a_i)⁴ ≤ #F³ Σ a_i⁴` for nonnegative `a_i`. -/
lemma rvs_powmean4 {ι : Type*} (F : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ F, a i) ^ 4 ≤ ((F.card : ℝ)) ^ 3 * ∑ i ∈ F, a i ^ 4 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : (0 : ℝ) < (F.card : ℝ) ^ 3 := by
      have : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
      positivity
    have h := pow_sum_div_card_le_sum_pow (s := F) (f := a) (fun i _ => ha i) 3
    norm_num at h
    rw [div_le_iff₀ hpos] at h
    linarith [h, mul_comm ((F.card : ℝ) ^ 3) (∑ i ∈ F, a i ^ 4)]

/-- Pointwise bound `|⟪c⁻¹ Σ_{j∈F} h x_j, y⟫|⁴ ≤ (c⁻¹‖h‖)⁴ #F³ Σ_j ‖x_j‖⁴ ‖y‖⁴`. -/
lemma rvs_inner4_bound {m N : ℕ} (h : RvsV m →L[ℝ] RvsV m) (F : Finset (Fin N)) {cc : ℝ}
    (hcc : 0 < cc) (x : Fin N → RvsV m) (y : RvsV m) :
    inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4
      ≤ (cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3 * (∑ j ∈ F, ‖x j‖ ^ 4) * ‖y‖ ^ 4 := by
  have hc0 : 0 ≤ cc⁻¹ := (inv_pos.2 hcc).le
  have hw : ‖∑ j ∈ F, h (x j)‖ ≤ ‖h‖ * ∑ j ∈ F, ‖x j‖ := by
    calc ‖∑ j ∈ F, h (x j)‖ ≤ ∑ j ∈ F, ‖h (x j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ F, ‖h‖ * ‖x j‖ := Finset.sum_le_sum fun j _ => h.le_opNorm (x j)
      _ = ‖h‖ * ∑ j ∈ F, ‖x j‖ := by rw [Finset.mul_sum]
  have hu : |inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y| ≤ (cc⁻¹ * ‖h‖) * (∑ j ∈ F, ‖x j‖) * ‖y‖ := by
    calc |inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y| ≤ ‖cc⁻¹ • ∑ j ∈ F, h (x j)‖ * ‖y‖ :=
          abs_real_inner_le_norm _ _
      _ = cc⁻¹ * ‖∑ j ∈ F, h (x j)‖ * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hc0]
      _ ≤ cc⁻¹ * (‖h‖ * ∑ j ∈ F, ‖x j‖) * ‖y‖ := by
          gcongr
      _ = (cc⁻¹ * ‖h‖) * (∑ j ∈ F, ‖x j‖) * ‖y‖ := by ring
  have hsum := rvs_powmean4 F (fun j => ‖x j‖) (fun j => norm_nonneg _)
  calc inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y ^ 4
      = |inner ℝ (cc⁻¹ • ∑ j ∈ F, h (x j)) y| ^ 4 := (Even.pow_abs ⟨2, rfl⟩ _).symm
    _ ≤ ((cc⁻¹ * ‖h‖) * (∑ j ∈ F, ‖x j‖) * ‖y‖) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) hu 4
    _ = (cc⁻¹ * ‖h‖) ^ 4 * (∑ j ∈ F, ‖x j‖) ^ 4 * ‖y‖ ^ 4 := by ring
    _ ≤ (cc⁻¹ * ‖h‖) ^ 4 * ((F.card : ℝ) ^ 3 * ∑ j ∈ F, ‖x j‖ ^ 4) * ‖y‖ ^ 4 := by
          gcongr
    _ = (cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3 * (∑ j ∈ F, ‖x j‖ ^ 4) * ‖y‖ ^ 4 := by ring

/-- Product integrability of the fourth power of the normalised form. -/
lemma rvs_inner4_int {m N : ℕ} {ρ : Fin N → Measure (RvsV m)} [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, RvsMom (ρ j)) {ν : Measure (RvsV m)} [IsProbabilityMeasure ν] (hν : RvsMom ν)
    (h : RvsV m →L[ℝ] RvsV m) (F : Finset (Fin N)) {cc : ℝ} (hcc : 0 < cc) :
    Integrable (fun z : (Fin N → RvsV m) × RvsV m => inner ℝ (cc⁻¹ • ∑ j ∈ F, h (z.1 j)) z.2 ^ 4)
      ((Measure.pi ρ).prod ν) := by
  have hA : Integrable (fun x : Fin N → RvsV m => ∑ j ∈ F, ‖x j‖ ^ 4) (Measure.pi ρ) :=
    integrable_finsetSum F fun j _ => rvs_pi_norm4_int hρ j
  have hB : Integrable (fun y : RvsV m => ‖y‖ ^ 4) ν := rvs_norm4_integrable ν hν.2.2
  have hK0 : 0 ≤ (cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3 := by positivity
  refine (((hA.mul_prod hB).const_mul ((cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3))).mono'
    (by fun_prop : Continuous fun z : (Fin N → RvsV m) × RvsV m =>
      inner ℝ (cc⁻¹ • ∑ j ∈ F, h (z.1 j)) z.2 ^ 4).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := rvs_inner4_bound h F hcc z.1 z.2
  calc inner ℝ (cc⁻¹ • ∑ j ∈ F, h (z.1 j)) z.2 ^ 4
      ≤ (cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3 * (∑ j ∈ F, ‖z.1 j‖ ^ 4) * ‖z.2‖ ^ 4 := this
    _ = (cc⁻¹ * ‖h‖) ^ 4 * (F.card : ℝ) ^ 3 * ((∑ j ∈ F, ‖z.1 j‖ ^ 4) * ‖z.2‖ ^ 4) := by ring

/-- The normalised form `rvsB` has fourth-power integrable product law. -/
lemma rvsB_int4 {m N : ℕ} {ρ : Fin N → Measure (RvsV m)} [∀ j, IsProbabilityMeasure (ρ j)]
    (hρ : ∀ j, RvsMom (ρ j)) {ν : Measure (RvsV m)} [IsProbabilityMeasure ν] (hν : RvsMom ν)
    (h : RvsV m →L[ℝ] RvsV m) (S : Finset (Fin N)) (k : Fin N) :
    Integrable (fun z : (Fin N → RvsV m) × RvsV m => inner ℝ (rvsB h S k z.1) z.2 ^ 4)
      ((Measure.pi ρ).prod ν) := by
  by_cases hk : k ∈ S
  · have hcc : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨k, hk⟩
    have e : (fun z : (Fin N → RvsV m) × RvsV m => inner ℝ (rvsB h S k z.1) z.2 ^ 4)
        = (fun z : (Fin N → RvsV m) × RvsV m =>
          inner ℝ ((S.card : ℝ)⁻¹ • ∑ j ∈ S.erase k, h (z.1 j)) z.2 ^ 4) := by
      funext z
      simp only [rvsB, if_pos hk]
    rw [e]
    exact rvs_inner4_int hρ hν h (S.erase k) hcc
  · have e : (fun z : (Fin N → RvsV m) × RvsV m => inner ℝ (rvsB h S k z.1) z.2 ^ 4) = fun _ => 0 := by
      funext z
      simp only [rvsB, if_neg hk, inner_zero_left]
      norm_num
    rw [e]
    exact integrable_const 0

end RieszChaos.ProofsB
