module

public import RieszChaos.ProofsB.Sign.G4Counting
public import Mathlib.Order.Filter.Finite

/-!
# Counting the components after integration by parts

A component with `v` blocks and `l` extra labels has `v + l - 1`
retained links. A single-block component also pays the scale `b' / h`
from its local derivative. Its extra labels may still be counted, since
summing each of those links costs at most `D * h ^ 2 ≤ 1`.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Scale from summing the extra labels and integrating the retained tree
of one component. A singleton carries its local derivative factor. -/
noncomputable def sgpComponentPrice (row : ScalesRow) (N v l : ℕ) : ℝ :=
  (if v = 1 then signBPrime row N / signH row N else 1) *
    ((N : ℝ) ^ l * (signD row N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1))

theorem sgpComponentPrice_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (v l : ℕ) :
    0 ≤ sgpComponentPrice row N v l := by
  have hlocal : 0 ≤ (if v = 1 then signBPrime row N / signH row N else 1) := by
    split_ifs
    · exact signBPrime_div_h_nonneg hN
    · exact zero_le_one
  have hedge : 0 ≤ signD row N * signH row N ^ 2 / (N : ℝ) :=
    div_nonneg (mul_nonneg (lengthScale_nonneg _ hN) (sq_nonneg _)) (Nat.cast_nonneg N)
  exact mul_nonneg hlocal (mul_nonneg (pow_nonneg (Nat.cast_nonneg N) _) (pow_nonneg hedge _))

#print axioms sgpComponentPrice_nonneg

/-- The cost after accounting for the physical derivative in each block. -/
theorem sgpComponent_after_ibp {row : ScalesRow} (hrow : IsSignScaleRow row)
    {v l : ℕ} (hv : 1 ≤ v) :
    ∀ᶠ N : ℕ in atTop,
      (signBPrime row N)⁻¹ ^ v * sgpComponentPrice row N v l ≤ (signH row N)⁻¹ ^ v := by
  by_cases hsingle : v = 1
  · subst v
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      signD_mul_h_sq_le_one hrow predictionKappa_pos le_rfl] with N hN hDh2
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hb : 0 < signBPrime row N := lengthScale_pos _ hN
    have hh : 0 < signH row N := lengthScale_pos _ hN
    let X := signD row N * signH row N ^ 2
    have hX : 0 ≤ X := mul_nonneg (lengthScale_nonneg _ hN) (sq_nonneg _)
    have hcancel : (N : ℝ) * (X / (N : ℝ)) = X := by field_simp [hNpos.ne']
    have hlocal : (signBPrime row N)⁻¹ * (signBPrime row N / signH row N) =
        (signH row N)⁻¹ := by field_simp [hb.ne', hh.ne']
    have hexponent : 1 + l - 1 = l := by omega
    simp only [sgpComponentPrice, if_pos rfl, hexponent, pow_one]
    change (signBPrime row N)⁻¹ *
        (signBPrime row N / signH row N * ((N : ℝ) ^ l * (X / (N : ℝ)) ^ l)) ≤
      (signH row N)⁻¹
    rw [← mul_pow, hcancel, ← mul_assoc, hlocal]
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hX hDh2 (n := l)) (inv_nonneg.mpr hh.le)
  · have htwo : 2 ≤ v := by omega
    simpa [sgpComponentPrice, hsingle] using signG4_after_ibp (l := l) hrow htwo

#print axioms sgpComponent_after_ibp

/-- A single threshold works for all admissible component sizes, so the
components may depend on the labels, the term, or `N`. -/
theorem sgpComponent_after_ibp_uniform {row : ScalesRow} (hrow : IsSignScaleRow row)
    (L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ v l : ℕ, 1 ≤ v → v ≤ L → l ≤ L →
      (signBPrime row N)⁻¹ ^ v * sgpComponentPrice row N v l ≤ (signH row N)⁻¹ ^ v := by
  have hfinite : ∀ᶠ N : ℕ in atTop, ∀ v l : Fin (L + 1), 1 ≤ (v : ℕ) →
      (signBPrime row N)⁻¹ ^ (v : ℕ) * sgpComponentPrice row N v l ≤
        (signH row N)⁻¹ ^ (v : ℕ) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun l => ?_
    by_cases hv : 1 ≤ (v : ℕ)
    · exact (sgpComponent_after_ibp (l := (l : ℕ)) hrow hv).mono (fun _ h _ => h)
    · exact Filter.Eventually.of_forall (fun _ hv' => False.elim (hv hv'))
  filter_upwards [hfinite] with N hN v l hv hvL hlL
  exact hN ⟨v, Nat.lt_succ_of_le hvL⟩ ⟨l, Nat.lt_succ_of_le hlL⟩ hv

#print axioms sgpComponent_after_ibp_uniform

/-- Multiply over any finite family of components with bounded sizes.
The sum of block counts is the number of integrations by parts. -/
theorem sgpFamily_after_ibp {row : ScalesRow} (hrow : IsSignScaleRow row)
    (L : ℕ) {ι : Type*} :
    ∀ᶠ N : ℕ in atTop, ∀ (components : Finset ι) (v l : ι → ℕ),
      (∀ c ∈ components, 1 ≤ v c ∧ v c ≤ L ∧ l c ≤ L) →
      (signBPrime row N)⁻¹ ^ (∑ c ∈ components, v c) *
        (∏ c ∈ components, sgpComponentPrice row N (v c) (l c)) ≤
        (signH row N)⁻¹ ^ (∑ c ∈ components, v c) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), sgpComponent_after_ibp_uniform hrow L] with
    N hN hbound components v l hsize
  rw [← Finset.prod_pow_eq_pow_sum components v ((signBPrime row N)⁻¹),
    ← Finset.prod_mul_distrib]
  calc
    (∏ c ∈ components,
        (signBPrime row N)⁻¹ ^ v c * sgpComponentPrice row N (v c) (l c)) ≤
        ∏ c ∈ components, (signH row N)⁻¹ ^ v c := by
      apply Finset.prod_le_prod₀
      · intro c _
        have hb : 0 ≤ signBPrime row N := lengthScale_nonneg _ hN
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hb) _) (sgpComponentPrice_nonneg row hN _ _)
      · intro c hc
        obtain ⟨hv, hvL, hlL⟩ := hsize c hc
        exact hbound (v c) (l c) hv hvL hlL
    _ = (signH row N)⁻¹ ^ (∑ c ∈ components, v c) := Finset.prod_pow_eq_pow_sum _ _ _

#print axioms sgpFamily_after_ibp

end RieszChaos.ProofsB
