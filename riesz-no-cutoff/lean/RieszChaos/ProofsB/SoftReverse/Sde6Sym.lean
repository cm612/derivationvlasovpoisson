module

public import RieszChaos.ProofsB.SoftReverse.Sde6Pair

/-! # E2: symmetric kernel with vanishing row integrals (prefix `sde6_`) -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

/-- Off-diagonal ordered pair average `N⁻¹ ∑_{i<j} R(z i, z j)`. -/
noncomputable def sde6PKA (N : ℕ) (R : X → X → ℝ) (z : Fin N → X) : ℝ :=
  ((N : ℝ)⁻¹) * ∑ i : Fin N, ∑ j : Fin N, (if i < j then R (z i) (z j) else 0)

/-- **E2.** Symmetric kernel with vanishing row integrals: second moment of the pair average. -/
theorem sde6_sym {N : ℕ} (hN : 2 ≤ N) (ν : Measure X) [IsProbabilityMeasure ν]
    (R : X → X → ℝ) (hhm : Measurable (Function.uncurry R)) {C : ℝ}
    (hhb : ∀ x y, |R x y| ≤ C) {β : ℝ} (hβ : 0 ≤ β)
    (hsym : ∀ x y, R x y = R y x) (hmean : ∀ x, ∫ y, R x y ∂ν = 0)
    (hsq : ∫ p : X × X, (R p.1 p.2) ^ 2 ∂(ν.prod ν) ≤ β ^ 2) :
    ∫ z : Fin N → X, (sde6PKA N R z) ^ 2 ∂(Measure.pi fun _ : Fin N => ν) ≤ 40 * β ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hI : Integrable (Function.uncurry R) (ν.prod ν) :=
    integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
  have hM0 : ∫ p : X × X, R p.1 p.2 ∂(ν.prod ν) = 0 := by
    rw [show (fun p : X × X => R p.1 p.2) = Function.uncurry R from rfl,
      integral_prod (Function.uncurry R) hI]
    simp [hmean]
  have hcolm : ∀ y, ∫ x, R x y ∂ν = 0 := fun y => by
    calc ∫ x, R x y ∂ν = ∫ x, R y x ∂ν := integral_congr_ae (ae_of_all _ fun x => hsym x y)
      _ = 0 := hmean y
  have hE1 := sde6_pair hN ν R hhm hhb (α := 0) (β := β) le_rfl hβ
    (by simp [hmean]) (by simp [hcolm]) hsq
  have hpt : ∀ z : Fin N → X,
      (sde6PKA N R z) ^ 2 = ((N : ℝ) / 2) ^ 2 * (sde6G N ν R z) ^ 2 := by
    intro z
    have hid : sde6G N ν R z = ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ univ.erase i, R (z i) (z j) := by
      unfold sde6G
      simp only [hM0, sub_zero]
    have hne : ∀ i j : Fin N, (if i ≠ j then R (z i) (z j) else 0) =
        (if i < j then R (z i) (z j) else 0) + (if j < i then R (z j) (z i) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · have h1 : i ≠ j := h.ne
        have h2 : ¬ j < i := not_lt.mpr h.le
        simp [h1, h, h2]
      · simp
      · have h1 : i ≠ j := h.ne'
        have h2 : ¬ i < j := not_lt.mpr h.le
        simp [h1, h, h2, hsym (z j) (z i)]
    have hcomm : ∑ i : Fin N, ∑ j : Fin N, (if j < i then R (z j) (z i) else 0) =
        ∑ i : Fin N, ∑ j : Fin N, (if i < j then R (z i) (z j) else 0) := Finset.sum_comm
    have hsplit2 : ∑ i : Fin N, ∑ j ∈ univ.erase i, R (z i) (z j) =
        2 * ∑ i : Fin N, ∑ j : Fin N, (if i < j then R (z i) (z j) else 0) := by
      simp_rw [sde6_erase_eq (fun a b => R (z a) (z b))]
      simp_rw [hne, Finset.sum_add_distrib]
      rw [hcomm]
      ring
    have hlin : sde6PKA N R z = ((N : ℝ) / 2) * sde6G N ν R z := by
      unfold sde6PKA
      rw [hid, hsplit2]
      field_simp
    rw [hlin, mul_pow]
  calc ∫ z : Fin N → X, (sde6PKA N R z) ^ 2 ∂(Measure.pi fun _ : Fin N => ν)
      = ∫ z : Fin N → X, ((N : ℝ) / 2) ^ 2 * (sde6G N ν R z) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν) := by
        congr 1
        funext z
        exact hpt z
    _ = ((N : ℝ) / 2) ^ 2 * ∫ z : Fin N → X, (sde6G N ν R z) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν) := integral_const_mul _ _
    _ ≤ ((N : ℝ) / 2) ^ 2 * (160 * (((N : ℝ)⁻¹) * 0 ^ 2 + ((N : ℝ)⁻¹) ^ 2 * β ^ 2)) :=
        mul_le_mul_of_nonneg_left hE1 (by positivity)
    _ = 40 * β ^ 2 := by
        field_simp
        ring

end RieszChaos.ProofsB
