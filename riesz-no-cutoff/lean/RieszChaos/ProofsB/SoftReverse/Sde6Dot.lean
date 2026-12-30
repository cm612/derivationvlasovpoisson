module

public import RieszChaos.ProofsB.SoftReverse.Sde6Pair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair

/-! # E4: the dot-product kernel `⟨γ(x,y), L(x,y)⟩` (prefix `sde6_`)

`sde6_cs_inner` is a Cauchy-Schwarz bound for the integral of an inner product of two
bounded measurable families; `sde6_dot` is E4. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

/-- Cauchy-Schwarz for the integral of an inner product: `(∫⟨p,q⟩)² ≤ (∫‖p‖²)(∫‖q‖²)`. -/
lemma sde6_cs_inner {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p q : Y → Pos} (hp : Measurable p) (hq : Measurable q) {Mp Mq : ℝ} (hMp0 : 0 ≤ Mp)
    (hMq0 : 0 ≤ Mq) (hp_b : ∀ y, ‖p y‖ ≤ Mp) (hq_b : ∀ y, ‖q y‖ ≤ Mq) :
    (∫ y, inner ℝ (p y) (q y) ∂ν) ^ 2 ≤ (∫ y, ‖p y‖ ^ 2 ∂ν) * (∫ y, ‖q y‖ ^ 2 ∂ν) := by
  have hpn : Measurable (fun y => ‖p y‖) := hp.norm
  have hqn : Measurable (fun y => ‖q y‖) := hq.norm
  have hpb : ∀ y, |‖p y‖| ≤ Mp := fun y => by rw [abs_norm]; exact hp_b y
  have hqb : ∀ y, |‖q y‖| ≤ Mq := fun y => by rw [abs_norm]; exact hq_b y
  have hf2 : Integrable (fun y => ‖p y‖ ^ 2) ν := sde6_sq_int hpn hpb
  have hg2 : Integrable (fun y => ‖q y‖ ^ 2) ν := sde6_sq_int hqn hqb
  have hCS : |∫ y, ‖p y‖ * ‖q y‖ ∂ν| ≤
      Real.sqrt (∫ y, ‖p y‖ ^ 2 ∂ν) * Real.sqrt (∫ y, ‖q y‖ ^ 2 ∂ν) :=
    real_abs_integral_mul_le_gen hpn.aemeasurable hqn.aemeasurable hf2 hg2
  have hinner_meas : Measurable (fun y => inner ℝ (p y) (q y)) := hp.inner hq
  have hprod_bd : ∀ y, ‖p y‖ * ‖q y‖ ≤ Mp * Mq := fun y =>
    mul_le_mul (hp_b y) (hq_b y) (norm_nonneg _) hMp0
  have hprod_int : Integrable (fun y => ‖p y‖ * ‖q y‖) ν :=
    integrable_bdd_prob (hpn.mul hqn) (C := Mp * Mq) (fun y => by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hprod_bd y)
  have hin_int : Integrable (fun y => |inner ℝ (p y) (q y)|) ν :=
    integrable_bdd_prob (continuous_abs.measurable.comp hinner_meas) (C := Mp * Mq) (fun y => by
      rw [abs_abs]
      exact (abs_real_inner_le_norm _ _).trans (hprod_bd y))
  have hle : |∫ y, inner ℝ (p y) (q y) ∂ν| ≤ ∫ y, ‖p y‖ * ‖q y‖ ∂ν :=
    calc |∫ y, inner ℝ (p y) (q y) ∂ν| ≤ ∫ y, |inner ℝ (p y) (q y)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖p y‖ * ‖q y‖ ∂ν := integral_mono hin_int hprod_int
          (fun y => abs_real_inner_le_norm _ _)
  have hnn : 0 ≤ ∫ y, ‖p y‖ * ‖q y‖ ∂ν :=
    integral_nonneg fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCS' : ∫ y, ‖p y‖ * ‖q y‖ ∂ν ≤
      Real.sqrt (∫ y, ‖p y‖ ^ 2 ∂ν) * Real.sqrt (∫ y, ‖q y‖ ^ 2 ∂ν) :=
    (le_abs_self _).trans hCS
  calc (∫ y, inner ℝ (p y) (q y) ∂ν) ^ 2 = |∫ y, inner ℝ (p y) (q y) ∂ν| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∫ y, ‖p y‖ * ‖q y‖ ∂ν) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ ≤ (Real.sqrt (∫ y, ‖p y‖ ^ 2 ∂ν) * Real.sqrt (∫ y, ‖q y‖ ^ 2 ∂ν)) ^ 2 :=
        pow_le_pow_left₀ hnn hCS' 2
    _ = (∫ y, ‖p y‖ ^ 2 ∂ν) * (∫ y, ‖q y‖ ^ 2 ∂ν) := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]

/-- Section of a jointly measurable map in its first variable. -/
lemma sde6_sec_left {γ : Phase → Phase → Pos} (hγm : Measurable (Function.uncurry γ))
    (x : Phase) : Measurable (fun y => γ x y) := by
  have hpair : Measurable (fun y : Phase => (x, y)) := measurable_const.prodMk measurable_id
  exact hγm.comp hpair

/-- Section of a jointly measurable map in its second variable. -/
lemma sde6_sec_right {γ : Phase → Phase → Pos} (hγm : Measurable (Function.uncurry γ))
    (y : Phase) : Measurable (fun x => γ x y) := by
  have hpair : Measurable (fun x : Phase => (x, y)) := measurable_id.prodMk measurable_const
  exact hγm.comp hpair

/-- **E4.** Dot-product kernel: `√(∫ (N⁻²∑_{i≠j}(h - m))²) ≤ 13 (√N⁻¹ aΓ + N⁻¹ bΓ)` for
`h(x,y) = ⟨γ(x,y), L(x,y)⟩`, `m = ∫∫h`. -/
theorem sde6_dot {N : ℕ} (hN : 2 ≤ N) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (γ L : Phase → Phase → Pos) (hγm : Measurable (Function.uncurry γ))
    (hLm : Measurable (Function.uncurry L)) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ x y, ‖L x y‖ ≤ b)
    {Γ a : ℝ} (hΓ0 : 0 ≤ Γ) (ha0 : 0 ≤ a)
    (hΓ : ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν ≤ Γ ^ 2)
    (hrow : ∀ x, ∫ y, ‖L x y‖ ^ 2 ∂ν ≤ a ^ 2)
    (hcol : ∀ y, ∫ x, ‖L x y‖ ^ 2 ∂ν ≤ a ^ 2) :
    Real.sqrt (∫ W : Fin N → Phase,
        (sde6G N ν (fun x y => inner ℝ (γ x y) (L x y)) W) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν)) ≤
      13 * (Real.sqrt ((N : ℝ)⁻¹) * (a * Γ) + ((N : ℝ)⁻¹) * (b * Γ)) := by
  have hhm : Measurable (Function.uncurry (fun x y => inner ℝ (γ x y) (L x y))) :=
    Measurable.inner hγm hLm
  have hhb : ∀ x y, |inner ℝ (γ x y) (L x y)| ≤ Mg * b := fun x y =>
    (abs_real_inner_le_norm _ _).trans (by
      calc ‖γ x y‖ * ‖L x y‖ ≤ Mg * ‖L x y‖ := mul_le_mul_of_nonneg_right (hγb x y) (norm_nonneg _)
        _ ≤ Mg * b := mul_le_mul_of_nonneg_left (hb x y) hMg0)
  -- integrability facts for the norm-squared kernel
  have hn2m : Measurable (Function.uncurry (fun x y => ‖γ x y‖ ^ 2)) :=
    hγm.norm.pow_const 2
  have hn2b : ∀ x y, |‖γ x y‖ ^ 2| ≤ Mg ^ 2 := fun x y => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hγb x y) 2
  have hsec_int : Integrable (fun x => ∫ y, ‖γ x y‖ ^ 2 ∂ν) ν :=
    integrable_bdd_prob (sde6_rowA_meas (ν := ν) hn2m) (C := |Mg ^ 2|) (fun x =>
      sde6_abs_integral_le (fun y => ‖γ x y‖ ^ 2) (fun y => hn2b x y))
  -- row estimate
  have hrowE : ∫ x, (∫ y, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ∂ν ≤ (a * Γ) ^ 2 := by
    have hpt : ∀ x, (∫ y, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ≤ a ^ 2 * ∫ y, ‖γ x y‖ ^ 2 ∂ν := by
      intro x
      have hc := sde6_cs_inner (ν := ν) (p := fun y => γ x y) (q := fun y => L x y)
        (sde6_sec_left hγm x) (sde6_sec_left hLm x) hMg0 hb0 (fun y => hγb x y) (fun y => hb x y)
      have hnn : 0 ≤ ∫ y, ‖γ x y‖ ^ 2 ∂ν := integral_nonneg fun y => sq_nonneg _
      calc (∫ y, inner ℝ (γ x y) (L x y) ∂ν) ^ 2
          ≤ (∫ y, ‖γ x y‖ ^ 2 ∂ν) * ∫ y, ‖L x y‖ ^ 2 ∂ν := hc
        _ ≤ (∫ y, ‖γ x y‖ ^ 2 ∂ν) * a ^ 2 := mul_le_mul_of_nonneg_left (hrow x) hnn
        _ = a ^ 2 * ∫ y, ‖γ x y‖ ^ 2 ∂ν := mul_comm _ _
    have hint1 : Integrable (fun x => (∫ y, inner ℝ (γ x y) (L x y) ∂ν) ^ 2) ν :=
      sde6_sq_int (sde6_rowA_meas (ν := ν) hhm)
        (fun x => sde6_abs_integral_le (fun y => inner ℝ (γ x y) (L x y)) (fun y => hhb x y))
    have hint2 : Integrable (fun x => a ^ 2 * ∫ y, ‖γ x y‖ ^ 2 ∂ν) ν :=
      hsec_int.const_mul _
    calc ∫ x, (∫ y, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ∂ν
        ≤ ∫ x, a ^ 2 * ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν := integral_mono hint1 hint2 hpt
      _ = a ^ 2 * ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν := integral_const_mul _ _
      _ ≤ a ^ 2 * Γ ^ 2 := mul_le_mul_of_nonneg_left hΓ (sq_nonneg a)
      _ = (a * Γ) ^ 2 := by ring
  -- column estimate
  have hcolE : ∫ y, (∫ x, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ∂ν ≤ (a * Γ) ^ 2 := by
    have hpt : ∀ y, (∫ x, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ≤ a ^ 2 * ∫ x, ‖γ x y‖ ^ 2 ∂ν := by
      intro y
      have hc := sde6_cs_inner (ν := ν) (p := fun x => γ x y) (q := fun x => L x y)
        (sde6_sec_right hγm y) (sde6_sec_right hLm y) hMg0 hb0 (fun x => hγb x y) (fun x => hb x y)
      have hnn : 0 ≤ ∫ x, ‖γ x y‖ ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
      calc (∫ x, inner ℝ (γ x y) (L x y) ∂ν) ^ 2
          ≤ (∫ x, ‖γ x y‖ ^ 2 ∂ν) * ∫ x, ‖L x y‖ ^ 2 ∂ν := hc
        _ ≤ (∫ x, ‖γ x y‖ ^ 2 ∂ν) * a ^ 2 := mul_le_mul_of_nonneg_left (hcol y) hnn
        _ = a ^ 2 * ∫ x, ‖γ x y‖ ^ 2 ∂ν := mul_comm _ _
    have hprod_int : Integrable (Function.uncurry (fun x y => ‖γ x y‖ ^ 2)) (ν.prod ν) :=
      integrable_bdd_prob hn2m (C := Mg ^ 2) (fun p => hn2b p.1 p.2)
    have hint1 : Integrable (fun y => (∫ x, inner ℝ (γ x y) (L x y) ∂ν) ^ 2) ν := by
      exact sde6_sq_int (μ := ν) (g := fun y => ∫ x, inner ℝ (γ x y) (L x y) ∂ν)
        (K := |Mg * b|) (sde6_colA_meas (ν := ν) hhm)
        (fun y => sde6_abs_integral_le (fun x => inner ℝ (γ x y) (L x y)) (fun x => hhb x y))
    have hint2 : Integrable (fun y => a ^ 2 * ∫ x, ‖γ x y‖ ^ 2 ∂ν) ν := by
      refine Integrable.const_mul ?_ _
      refine integrable_bdd_prob (sde6_colA_meas (ν := ν) hn2m) (C := |Mg ^ 2|) (fun y => ?_)
      exact sde6_abs_integral_le (fun x => ‖γ x y‖ ^ 2) (fun x => hn2b x y)
    calc ∫ y, (∫ x, inner ℝ (γ x y) (L x y) ∂ν) ^ 2 ∂ν
        ≤ ∫ y, a ^ 2 * ∫ x, ‖γ x y‖ ^ 2 ∂ν ∂ν := integral_mono hint1 hint2 hpt
      _ = a ^ 2 * ∫ y, ∫ x, ‖γ x y‖ ^ 2 ∂ν ∂ν := integral_const_mul _ _
      _ = a ^ 2 * ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν := by
          rw [integral_integral_swap (f := fun x y => ‖γ x y‖ ^ 2) hprod_int]
      _ ≤ a ^ 2 * Γ ^ 2 := mul_le_mul_of_nonneg_left hΓ (sq_nonneg a)
      _ = (a * Γ) ^ 2 := by ring
  -- total-square estimate
  have hsqE : ∫ p : Phase × Phase, (inner ℝ (γ p.1 p.2) (L p.1 p.2)) ^ 2 ∂(ν.prod ν) ≤
      (b * Γ) ^ 2 := by
    have hpt : ∀ p : Phase × Phase,
        (inner ℝ (γ p.1 p.2) (L p.1 p.2)) ^ 2 ≤ b ^ 2 * ‖γ p.1 p.2‖ ^ 2 := by
      intro p
      have h1 := abs_real_inner_le_norm (γ p.1 p.2) (L p.1 p.2)
      calc (inner ℝ (γ p.1 p.2) (L p.1 p.2)) ^ 2 = |inner ℝ (γ p.1 p.2) (L p.1 p.2)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (‖γ p.1 p.2‖ * ‖L p.1 p.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = ‖γ p.1 p.2‖ ^ 2 * ‖L p.1 p.2‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖γ p.1 p.2‖ ^ 2 * b ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb p.1 p.2) 2)
              (sq_nonneg _)
        _ = b ^ 2 * ‖γ p.1 p.2‖ ^ 2 := by ring
    have hI1 : Integrable (fun p : Phase × Phase => (inner ℝ (γ p.1 p.2) (L p.1 p.2)) ^ 2)
        (ν.prod ν) :=
      sde6_sq_int (μ := ν.prod ν) hhm (K := Mg * b) (fun p => hhb p.1 p.2)
    have hI2 : Integrable (fun p : Phase × Phase => b ^ 2 * ‖γ p.1 p.2‖ ^ 2) (ν.prod ν) :=
      Integrable.const_mul (integrable_bdd_prob hn2m (C := Mg ^ 2) (fun p => hn2b p.1 p.2)) _
    have hprod_int : Integrable (fun p : Phase × Phase => ‖γ p.1 p.2‖ ^ 2) (ν.prod ν) :=
      integrable_bdd_prob (hn2m) (C := Mg ^ 2) (fun p => hn2b p.1 p.2)
    calc ∫ p : Phase × Phase, (inner ℝ (γ p.1 p.2) (L p.1 p.2)) ^ 2 ∂(ν.prod ν)
        ≤ ∫ p : Phase × Phase, b ^ 2 * ‖γ p.1 p.2‖ ^ 2 ∂(ν.prod ν) := integral_mono hI1 hI2 hpt
      _ = b ^ 2 * ∫ p : Phase × Phase, ‖γ p.1 p.2‖ ^ 2 ∂(ν.prod ν) := integral_const_mul _ _
      _ = b ^ 2 * ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν := by
          rw [integral_prod (fun p : Phase × Phase => ‖γ p.1 p.2‖ ^ 2) hprod_int]
      _ ≤ b ^ 2 * Γ ^ 2 := mul_le_mul_of_nonneg_left hΓ (sq_nonneg b)
      _ = (b * Γ) ^ 2 := by ring
  have hE1 := sde6_pair hN ν (fun x y => inner ℝ (γ x y) (L x y)) hhm hhb
    (α := a * Γ) (β := b * Γ) (mul_nonneg ha0 hΓ0) (mul_nonneg hb0 hΓ0) hrowE hcolE hsqE
  -- square-root step
  have hs0 : 0 ≤ Real.sqrt ((N : ℝ)⁻¹) * (a * Γ) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg ha0 hΓ0)
  have ht0 : 0 ≤ ((N : ℝ)⁻¹) * (b * Γ) := mul_nonneg (by positivity) (mul_nonneg hb0 hΓ0)
  have e1 : (Real.sqrt ((N : ℝ)⁻¹) * (a * Γ)) ^ 2 = (N : ℝ)⁻¹ * (a * Γ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have e2 : (((N : ℝ)⁻¹) * (b * Γ)) ^ 2 = ((N : ℝ)⁻¹) ^ 2 * (b * Γ) ^ 2 := by ring
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [hE1, e1, e2, mul_nonneg hs0 ht0, sq_nonneg (Real.sqrt ((N : ℝ)⁻¹) * (a * Γ)),
    sq_nonneg (((N : ℝ)⁻¹) * (b * Γ))]

end RieszChaos.ProofsB
