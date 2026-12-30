module

public import RieszChaos.ProofsB.IndA2
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Linearised

@[expose] public section

/-!
# IND-A0: second moment of an ordered pair sum of a centred kernel

For `q : X → X → ℝ` centred in each variable and square integrable under `μ ⊗ μ`, the ordered pair
average `N⁻¹ Σ_{i<j} q(z_i,z_j)` under `μ^{⊗N}` satisfies `E[(N⁻¹ Σ_{i<j} q)²] ≤ ∫ q² d(μ⊗μ)`.
This is bound (0) of `eq:independent` (`‖B_N(b̄)‖_{L²} ≤ ‖b̄‖_{L²}`), once `b̄` is centred.

Also records the bridge `productLaw f s N = Measure.pi (vlasovMeasure f s)`.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

variable {X : Type*} [MeasurableSpace X]

/-- The product law of the configuration space is the product of the one-particle measures
`vlasovMeasure f s` (both are `volume.withDensity (ofReal (f s ·))`). -/
lemma inda_productLaw_eq (f : ℝ → Phase → ℝ) (s : ℝ) (N : ℕ) :
    productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) := rfl

/-- **IND-A0.** Second moment of the ordered pair average of a centred kernel. -/
theorem inda_A0 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcL : ∀ y : X, ∫ x, q x y ∂μ = 0) (hcR : ∀ x : X, ∫ y, q x y ∂μ = 0) :
    ∫ W : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  classical
  let D : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)
  let Q2 : ℝ := ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ)
  have hQ2 : 0 ≤ Q2 := integral_nonneg (fun p => sq_nonneg _)
  have hmemD : ∀ p : Fin N × Fin N, p ∈ D ↔ p.1 < p.2 := fun p => by simp [D]
  have hF_sq : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      ∫ W : Fin N → X, q (W p.1) (W p.2) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) = Q2 := fun p hp =>
    inda_two_marginal μ ![p.1, p.2] (inda_pair_inj hp) (fun x y => q x y ^ 2) (hqm.pow_const 2)
  have hprod_int : ∀ p p' : Fin N × Fin N, p.1 ≠ p.2 → p'.1 ≠ p'.2 →
      Integrable (fun W : Fin N → X => q (W p.1) (W p.2) * q (W p'.1) (W p'.2))
        (Measure.pi fun _ : Fin N => μ) := fun p p' hp hp' =>
    inda_pair_mul_integrable μ q hqm hI hp hp'
  have hexp : ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) =
      ∑ p ∈ D, ∑ p' ∈ D, ∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum D (fun p hp => integrable_finsetSum D (fun p' hp' =>
      hprod_int p p' (ne_of_lt ((hmemD p).1 hp)) (ne_of_lt ((hmemD p').1 hp'))))]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [integral_finsetSum D (fun p' hp' => hprod_int p p' (ne_of_lt ((hmemD p).1 hp))
      (ne_of_lt ((hmemD p').1 hp')))]
  -- only the diagonal survives: distinct ordered pairs `p ≠ p'` in `D` are not swaps
  have hrow : ∀ p ∈ D, ∑ p' ∈ D,
      |∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤ Q2 := by
    intro p hp
    have hp0 := (hmemD p).1 hp
    calc _ ≤ ∑ p' ∈ D, (if p' = p then Q2 else 0) := by
          refine Finset.sum_le_sum (fun p' hp' => ?_)
          have hp'0 := (hmemD p').1 hp'
          by_cases h : p' = p
          · subst h
            rw [if_pos rfl]
            have e : (fun W : Fin N → X => q (W p'.1) (W p'.2) * q (W p'.1) (W p'.2)) =
                (fun W => q (W p'.1) (W p'.2) ^ 2) := funext fun W => by ring
            rw [e, hF_sq p' (ne_of_lt hp0), abs_of_nonneg hQ2]
          · rw [if_neg h, inda_vanish_pairs μ q hqm hI hcL hcR p p' (ne_of_lt hp0)
              (ne_of_lt hp'0) h (fun e => by subst e; exact lt_asymm hp0 hp'0), abs_zero]
      _ = Q2 := by
          rw [Finset.sum_ite_eq' D p (fun _ => Q2), if_pos hp]
  have hS2 : ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 2 * Q2 := by
    rw [hexp]
    calc _ ≤ ∑ p ∈ D, ∑ p' ∈ D, |∫ W : Fin N → X,
          q (W p.1) (W p.2) * q (W p'.1) (W p'.2) ∂(Measure.pi fun _ : Fin N => μ)| :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun p' _ => le_abs_self _))
      _ ≤ ∑ p ∈ D, Q2 := Finset.sum_le_sum (fun p hp => hrow p hp)
      _ = D.card • Q2 := Finset.sum_const _
      _ ≤ (N : ℝ) ^ 2 * Q2 := by
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hQ2
          have hc : D.card ≤ N * N := by
            have := Finset.card_le_univ D
            simpa [Fintype.card_prod] using this
          have : (D.card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast hc
          nlinarith
  have hpoint : ∀ W : Fin N → X,
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then q (W i) (W j) else 0) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2 := by
    intro W
    rw [mul_pow]
    congr 2
    simp only [D, Finset.sum_filter, Fintype.sum_prod_type]
  rw [show (fun W : Fin N → X => ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
      if i < j then q (W i) (W j) else 0) ^ 2) =
      fun W => ((N : ℝ)⁻¹) ^ 2 * (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2 from funext hpoint]
  rw [integral_const_mul]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.cast_zero, inv_zero, zero_pow two_ne_zero, zero_mul]
    exact hQ2
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc ((N : ℝ)⁻¹) ^ 2 * ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 2 * Q2) :=
          mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
      _ = Q2 := by
          have : (N : ℝ) ≠ 0 := by positivity
          field_simp

end RieszChaos.ProofsB
