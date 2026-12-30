module

public import RieszChaos.ProofsB.SoftReverse.Sde6Dot

/-! # E5: the field kernel `⟨γ(x,y), e(x)⟩` (prefix `sde6_`)

Rows vanish because `∫ γ(x,y) dν(y) = 0`; columns and the second moment are bounded by
`c₀ Γ`. Then E1 gives `√(∫ (N⁻²∑_{i≠j} ⟨γ(z i,z j), e(z i)⟩)²) ≤ 18 √N⁻¹ c₀ Γ`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

/-- **E5.** Field kernel: `√(∫ (N⁻²∑_{i≠j} ⟨γ(z i,z j), e(z i)⟩)²) ≤ 18 √N⁻¹ c₀ Γ`. -/
theorem sde6_field {N : ℕ} (hN : 2 ≤ N) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (γ : Phase → Phase → Pos) (hγm : Measurable (Function.uncurry γ)) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) (hγmean : ∀ x, ∫ y, γ x y ∂ν = 0)
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν ≤ Γ ^ 2)
    (e : Phase → Pos) (he : Measurable e) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (he_b : ∀ x, ‖e x‖ ≤ c₀) :
    Real.sqrt (∫ W : Fin N → Phase,
        (sde6G N ν (fun x y => inner ℝ (γ x y) (e x)) W) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν)) ≤
      18 * (Real.sqrt ((N : ℝ)⁻¹) * c₀ * Γ) := by
  have hhm : Measurable (Function.uncurry (fun x y => inner ℝ (γ x y) (e x))) :=
    Measurable.inner hγm (he.comp measurable_fst)
  have hhb : ∀ x y, |inner ℝ (γ x y) (e x)| ≤ Mg * c₀ := fun x y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hγb x y) (he_b x) (norm_nonneg _) hMg0)
  have hγint : ∀ x, Integrable (fun y => γ x y) ν := fun x =>
    Integrable.of_bound (sde6_sec_left hγm x).aestronglyMeasurable Mg
      (ae_of_all _ fun y => hγb x y)
  have hrowz : ∀ x, ∫ y, inner ℝ (γ x y) (e x) ∂ν = 0 := fun x => by
    calc ∫ y, inner ℝ (γ x y) (e x) ∂ν = ∫ y, inner ℝ (e x) (γ x y) ∂ν :=
          integral_congr_ae (ae_of_all _ fun y => (real_inner_comm _ _).symm)
      _ = inner ℝ (e x) (∫ y, γ x y ∂ν) := integral_inner (hγint x) _
      _ = 0 := by rw [hγmean x, inner_zero_right]
  have hn2m : Measurable (Function.uncurry fun x y => ‖γ x y‖ ^ 2) := hγm.norm.pow_const 2
  have hn2b : ∀ x y, |‖γ x y‖ ^ 2| ≤ Mg ^ 2 := fun x y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hγb x y) 2
  have hprod_int : Integrable (fun p : Phase × Phase => ‖γ p.1 p.2‖ ^ 2) (ν.prod ν) :=
    integrable_bdd_prob hn2m (C := Mg ^ 2) (fun p => hn2b p.1 p.2)
  have he2 : ∫ x, ‖e x‖ ^ 2 ∂ν ≤ c₀ ^ 2 := by
    have h1 := sde6_abs_integral_le (ν := ν) (fun x => ‖e x‖ ^ 2) (C := c₀ ^ 2) (fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (he_b x) 2)
    rw [abs_of_nonneg (sq_nonneg c₀)] at h1
    exact (le_abs_self _).trans h1
  -- row projections vanish
  have hrow : ∫ x, (∫ y, inner ℝ (γ x y) (e x) ∂ν) ^ 2 ∂ν ≤ (c₀ * Γ) ^ 2 := by
    simp only [hrowz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  -- column estimate
  have hcol : ∫ y, (∫ x, inner ℝ (γ x y) (e x) ∂ν) ^ 2 ∂ν ≤ (c₀ * Γ) ^ 2 := by
    have hpt : ∀ y, (∫ x, inner ℝ (γ x y) (e x) ∂ν) ^ 2 ≤ (∫ x, ‖γ x y‖ ^ 2 ∂ν) * c₀ ^ 2 := by
      intro y
      have hc := sde6_cs_inner (ν := ν) (p := fun x => γ x y) (q := fun x => e x)
        (sde6_sec_right hγm y) he hMg0 hc₀ (fun x => hγb x y) he_b
      have hnn : 0 ≤ ∫ x, ‖γ x y‖ ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
      calc (∫ x, inner ℝ (γ x y) (e x) ∂ν) ^ 2
          ≤ (∫ x, ‖γ x y‖ ^ 2 ∂ν) * ∫ x, ‖e x‖ ^ 2 ∂ν := hc
        _ ≤ (∫ x, ‖γ x y‖ ^ 2 ∂ν) * c₀ ^ 2 := mul_le_mul_of_nonneg_left he2 hnn
    have hint1 : Integrable (fun y => (∫ x, inner ℝ (γ x y) (e x) ∂ν) ^ 2) ν :=
      sde6_sq_int (μ := ν) (g := fun y => ∫ x, inner ℝ (γ x y) (e x) ∂ν) (K := |Mg * c₀|)
        (sde6_colA_meas (ν := ν) hhm)
        (fun y => sde6_abs_integral_le (fun x => inner ℝ (γ x y) (e x)) (fun x => hhb x y))
    have hint2 : Integrable (fun y => (∫ x, ‖γ x y‖ ^ 2 ∂ν) * c₀ ^ 2) ν :=
      (integrable_bdd_prob (sde6_colA_meas (ν := ν) hn2m) (C := |Mg ^ 2|) (fun y =>
        sde6_abs_integral_le (fun x => ‖γ x y‖ ^ 2) (fun x => hn2b x y))).mul_const _
    calc ∫ y, (∫ x, inner ℝ (γ x y) (e x) ∂ν) ^ 2 ∂ν
        ≤ ∫ y, (∫ x, ‖γ x y‖ ^ 2 ∂ν) * c₀ ^ 2 ∂ν := integral_mono hint1 hint2 hpt
      _ = (∫ y, ∫ x, ‖γ x y‖ ^ 2 ∂ν ∂ν) * c₀ ^ 2 := integral_mul_const _ _
      _ = (∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν) * c₀ ^ 2 := by
          rw [integral_integral_swap (f := fun x y => ‖γ x y‖ ^ 2) hprod_int]
      _ ≤ Γ ^ 2 * c₀ ^ 2 := mul_le_mul_of_nonneg_right hΓ (sq_nonneg c₀)
      _ = (c₀ * Γ) ^ 2 := by ring
  -- second moment
  have hsqE : ∫ p : Phase × Phase, (inner ℝ (γ p.1 p.2) (e p.1)) ^ 2 ∂(ν.prod ν) ≤
      (c₀ * Γ) ^ 2 := by
    have hpt : ∀ p : Phase × Phase,
        (inner ℝ (γ p.1 p.2) (e p.1)) ^ 2 ≤ c₀ ^ 2 * ‖γ p.1 p.2‖ ^ 2 := by
      intro p
      have h1 := abs_real_inner_le_norm (γ p.1 p.2) (e p.1)
      calc (inner ℝ (γ p.1 p.2) (e p.1)) ^ 2 = |inner ℝ (γ p.1 p.2) (e p.1)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (‖γ p.1 p.2‖ * ‖e p.1‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖γ p.1 p.2‖ ^ 2 * ‖e p.1‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖γ p.1 p.2‖ ^ 2 * c₀ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he_b p.1) 2)
              (sq_nonneg _)
        _ = c₀ ^ 2 * ‖γ p.1 p.2‖ ^ 2 := by ring
    have hI1 : Integrable (fun p : Phase × Phase => (inner ℝ (γ p.1 p.2) (e p.1)) ^ 2)
        (ν.prod ν) :=
      sde6_sq_int (μ := ν.prod ν) hhm (K := Mg * c₀) (fun p => hhb p.1 p.2)
    have hI2 : Integrable (fun p : Phase × Phase => c₀ ^ 2 * ‖γ p.1 p.2‖ ^ 2) (ν.prod ν) :=
      hprod_int.const_mul _
    calc ∫ p : Phase × Phase, (inner ℝ (γ p.1 p.2) (e p.1)) ^ 2 ∂(ν.prod ν)
        ≤ ∫ p : Phase × Phase, c₀ ^ 2 * ‖γ p.1 p.2‖ ^ 2 ∂(ν.prod ν) := integral_mono hI1 hI2 hpt
      _ = c₀ ^ 2 * ∫ p : Phase × Phase, ‖γ p.1 p.2‖ ^ 2 ∂(ν.prod ν) := integral_const_mul _ _
      _ = c₀ ^ 2 * ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν := by
          rw [integral_prod (fun p : Phase × Phase => ‖γ p.1 p.2‖ ^ 2) hprod_int]
      _ ≤ c₀ ^ 2 * Γ ^ 2 := mul_le_mul_of_nonneg_left hΓ (sq_nonneg c₀)
      _ = (c₀ * Γ) ^ 2 := by ring
  have hE1 := sde6_pair hN ν (fun x y => inner ℝ (γ x y) (e x)) hhm hhb
    (α := c₀ * Γ) (β := c₀ * Γ) (mul_nonneg hc₀ hΓ0) (mul_nonneg hc₀ hΓ0) hrow hcol hsqE
  -- square-root step
  have hinv : ((N : ℝ)⁻¹) ^ 2 ≤ (N : ℝ)⁻¹ := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hle : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    nlinarith
  have e1 : (Real.sqrt ((N : ℝ)⁻¹) * c₀ * Γ) ^ 2 = (N : ℝ)⁻¹ * (c₀ * Γ) ^ 2 := by
    rw [show (Real.sqrt ((N : ℝ)⁻¹) * c₀ * Γ) ^ 2 = (Real.sqrt ((N : ℝ)⁻¹)) ^ 2 * (c₀ * Γ) ^ 2 by
      ring, Real.sq_sqrt (by positivity)]
  have hX : 0 ≤ (c₀ * Γ) ^ 2 := sq_nonneg _
  have hY : 0 ≤ (N : ℝ)⁻¹ * (c₀ * Γ) ^ 2 := mul_nonneg (by positivity) hX
  have hs : 0 ≤ Real.sqrt ((N : ℝ)⁻¹) * c₀ * Γ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc₀) hΓ0
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [hE1, e1, mul_nonneg (sub_nonneg.2 hinv) hX, hY]

/-- **E5 (as stated in the task, without the mean subtraction).** The total mean of the field
kernel vanishes, so the centred statistic coincides with `N⁻²∑_{i≠j} ⟨γ(z i,z j), e(z i)⟩`. -/
theorem sde6_field_nom {N : ℕ} (hN : 2 ≤ N) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (γ : Phase → Phase → Pos) (hγm : Measurable (Function.uncurry γ)) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) (hγmean : ∀ x, ∫ y, γ x y ∂ν = 0)
    {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν ≤ Γ ^ 2)
    (e : Phase → Pos) (he : Measurable e) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (he_b : ∀ x, ‖e x‖ ≤ c₀) :
    Real.sqrt (∫ W : Fin N → Phase,
        (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          inner ℝ (γ (W i) (W j)) (e (W i))) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν)) ≤
      18 * (Real.sqrt ((N : ℝ)⁻¹) * c₀ * Γ) := by
  have hhm : Measurable (Function.uncurry (fun x y => inner ℝ (γ x y) (e x))) :=
    Measurable.inner hγm (he.comp measurable_fst)
  have hhb : ∀ x y, |inner ℝ (γ x y) (e x)| ≤ Mg * c₀ := fun x y =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hγb x y) (he_b x) (norm_nonneg _) hMg0)
  have hγint : ∀ x, Integrable (fun y => γ x y) ν := fun x =>
    Integrable.of_bound (sde6_sec_left hγm x).aestronglyMeasurable Mg
      (ae_of_all _ fun y => hγb x y)
  have hrowz : ∀ x, ∫ y, inner ℝ (γ x y) (e x) ∂ν = 0 := fun x => by
    calc ∫ y, inner ℝ (γ x y) (e x) ∂ν = ∫ y, inner ℝ (e x) (γ x y) ∂ν :=
          integral_congr_ae (ae_of_all _ fun y => (real_inner_comm _ _).symm)
      _ = inner ℝ (e x) (∫ y, γ x y ∂ν) := integral_inner (hγint x) _
      _ = 0 := by rw [hγmean x, inner_zero_right]
  have hI : Integrable (Function.uncurry (fun x y => inner ℝ (γ x y) (e x))) (ν.prod ν) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  have hM : ∫ p : Phase × Phase, inner ℝ (γ p.1 p.2) (e p.1) ∂(ν.prod ν) = 0 := by
    rw [show (fun p : Phase × Phase => inner ℝ (γ p.1 p.2) (e p.1)) =
      Function.uncurry (fun x y => inner ℝ (γ x y) (e x)) from rfl,
      integral_prod (Function.uncurry (fun x y => inner ℝ (γ x y) (e x))) hI]
    simp [hrowz]
  have key := sde6_field hN ν γ hγm hMg0 hγb hγmean hΓ0 hΓ e he hc₀ he_b
  unfold sde6G at key
  simp only [hM, sub_zero] at key
  exact key

end RieszChaos.ProofsB
