module

public import RieszChaos.ProofsB.Lead.CltFourth

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- The pair sum `Y_k(Z) = ∑_{i<k} H(z_i, z_k)`. -/
noncomputable def cltY {n : ℕ} (H : X → X → ℝ) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin (n + 1), if (i : ℕ) < (k : ℕ) then H (Z i) (Z k) else 0

lemma cltY_abs_le {n : ℕ} {H : X → X → ℝ} {L : ℝ} (hb : ∀ x y, |H x y| ≤ L) (hL0 : 0 ≤ L)
    (k : Fin (n + 1)) (Z : Fin (n + 1) → X) : |cltY H k Z| ≤ ((n : ℝ) + 1) * L := by
  unfold cltY
  calc |∑ i : Fin (n + 1), if (i : ℕ) < (k : ℕ) then H (Z i) (Z k) else 0|
      ≤ ∑ i : Fin (n + 1), |if (i : ℕ) < (k : ℕ) then H (Z i) (Z k) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), L := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact hb _ _
        · simpa using hL0
    _ = ((n : ℝ) + 1) * L := by simp

lemma cltY_measurable {n : ℕ} {H : X → X → ℝ} (hm : Measurable (Function.uncurry H))
    (k : Fin (n + 1)) : Measurable (cltY H k) := by
  unfold cltY
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : (i : ℕ) < (k : ℕ)
  · simp only [h, if_true]
    have hpair : Measurable (fun Z : Fin (n + 1) → X => (Z i, Z k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact hm.comp hpair
  · simp only [h, if_false]
    exact measurable_const

/-- Joint measurability in the configuration and an extra point `x`. -/
lemma cltT_joint_measurable {n : ℕ} {H : X → X → ℝ} (hm : Measurable (Function.uncurry H))
    (m : ℕ) : Measurable (fun p : (Fin (n + 1) → X) × X =>
      ∑ i : Fin (n + 1), if (i : ℕ) < m then H (p.1 i) p.2 else 0) := by
  refine Finset.measurable_sum _ (fun i _ => ?_)
  by_cases h : (i : ℕ) < m
  · simp only [h, if_true]
    have hpair : Measurable (fun p : (Fin (n + 1) → X) × X => (p.1 i, p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hm.comp hpair
  · simp only [h, if_false]
    exact measurable_const

lemma cltY_update {n : ℕ} (H : X → X → ℝ) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) (x : X) :
    cltY H k (Function.update Z k x) = cltT (fun y => H y x) (k : ℕ) Z := by
  unfold cltY cltT
  apply Finset.sum_congr rfl
  intro i _
  by_cases hik : i = k
  · subst hik
    simp
  · rw [Function.update_of_ne hik, Function.update_self]

/-- The fourth moment of `Y_k`, bounded using the one-coordinate integration and the
fourth-moment formula of `cltT_moments`. -/
lemma clt_fourth_term {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}
    (hm : Measurable (Function.uncurry H)) (hs : ∀ x y, H x y = H y x)
    (hc2 : ∀ y, ∫ x, H x y ∂μ = 0) {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hb : ∀ x y, |H x y| ≤ L) (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) (k : Fin (n + 1)) :
    ∫ Z, cltY H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ((k : ℕ) : ℝ) * (L ^ 2 * R) + 3 * ((k : ℕ) : ℝ) ^ 2 * R ^ 2 := by
  have hYm : Measurable (cltY H k) := cltY_measurable hm k
  have hYb : ∀ Z, |cltY H k Z| ≤ ((n : ℝ) + 1) * L := fun Z => cltY_abs_le hb hL0 k Z
  have hY4b : ∀ Z, |cltY H k Z ^ 4| ≤ (((n : ℝ) + 1) * L) ^ 4 := fun Z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hYb Z) 4
  have hcoord : ∫ Z, cltY H k Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ Z, ∫ x, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂μ ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    rw [clt_coord_eq k (fun Z => cltY H k Z ^ 4) (hYm.pow_const 4) hY4b]
    simp only [cltY_update]
  -- joint measurability and integrability for the Fubini swap
  have hGm : Measurable (Function.uncurry
      (fun (Z : Fin (n + 1) → X) (x : X) => cltT (fun y => H y x) (k : ℕ) Z ^ 4)) := by
    have : Function.uncurry
        (fun (Z : Fin (n + 1) → X) (x : X) => cltT (fun y => H y x) (k : ℕ) Z ^ 4) =
        fun p : (Fin (n + 1) → X) × X =>
          (∑ i : Fin (n + 1), if (i : ℕ) < (k : ℕ) then H (p.1 i) p.2 else 0) ^ 4 := rfl
    rw [this]
    exact (cltT_joint_measurable hm (k : ℕ)).pow_const 4
  have hGb : ∀ p : (Fin (n + 1) → X) × X,
      |Function.uncurry (fun (Z : Fin (n + 1) → X) (x : X) =>
        cltT (fun y => H y x) (k : ℕ) Z ^ 4) p| ≤ (((n : ℝ) + 1) * L) ^ 4 := fun p => by
    show |cltT (fun y => H y p.2) (k : ℕ) p.1 ^ 4| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cltT_abs_le (fun y => hb y p.2) hL0 _ p.1) 4
  have hint : Integrable (Function.uncurry
      (fun (Z : Fin (n + 1) → X) (x : X) => cltT (fun y => H y x) (k : ℕ) Z ^ 4))
      ((Measure.pi fun _ : Fin (n + 1) => μ).prod μ) :=
    clt_integrable_bdd hGm hGb
  have hswap : ∫ Z, ∫ x, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂μ
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ x, ∫ Z, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) ∂μ :=
    integral_integral_swap hint
  -- the fibre bound, uniform in `x`
  set Bk : ℝ := ((k : ℕ) : ℝ) * (L ^ 2 * R) + 3 * ((k : ℕ) : ℝ) ^ 2 * R ^ 2 with hBkdef
  have hK : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx : ∀ x, ∫ Z, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤ Bk := by
    intro x
    have hfm : Measurable (fun y => H y x) := hm.comp (measurable_id.prodMk measurable_const)
    have hfb : ∀ y, |H y x| ≤ L := fun y => hb y x
    have hfc : ∫ y, H y x ∂μ = 0 := hc2 x
    obtain ⟨_, _, h4⟩ := cltT_moments (n := n) hfm hL0 hfb hfc (k : ℕ) (by omega)
    rw [h4]
    have hσ0 : 0 ≤ ∫ y, H y x ^ 2 ∂μ := integral_nonneg fun y => sq_nonneg _
    have hσR : ∫ y, H y x ^ 2 ∂μ ≤ R := by
      have heq : ∫ y, H y x ^ 2 ∂μ = ∫ y, H x y ^ 2 ∂μ := by
        congr 1
        funext y
        rw [hs y x]
      rw [heq]
      exact hrow x
    have hpt : ∀ y, H y x ^ 4 ≤ L ^ 2 * H y x ^ 2 := fun y => by
      have h2 : H y x ^ 2 ≤ L ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hb y x) 2
        rwa [sq_abs] at this
      have e : H y x ^ 4 = H y x ^ 2 * H y x ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hμ4 : ∫ y, H y x ^ 4 ∂μ ≤ L ^ 2 * R := by
      have hi1 : Integrable (fun y => H y x ^ 4) μ :=
        clt_integrable_bdd (hfm.pow_const 4) (C := L ^ 4) (fun y => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb y) 4)
      have hi2 : Integrable (fun y => L ^ 2 * H y x ^ 2) μ :=
        clt_integrable_bdd ((hfm.pow_const 2).const_mul (L ^ 2)) (C := L ^ 2 * L ^ 2)
          (fun y => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg L), abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfb y) 2)
              (sq_nonneg L))
      calc ∫ y, H y x ^ 4 ∂μ ≤ ∫ y, L ^ 2 * H y x ^ 2 ∂μ :=
            integral_mono hi1 hi2 hpt
        _ = L ^ 2 * ∫ y, H y x ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ L ^ 2 * R := mul_le_mul_of_nonneg_left hσR (sq_nonneg _)
    have t1 : ((k : ℕ) : ℝ) * ∫ y, H y x ^ 4 ∂μ ≤ ((k : ℕ) : ℝ) * (L ^ 2 * R) :=
      mul_le_mul_of_nonneg_left hμ4 hK
    have t2 : 3 * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (∫ y, H y x ^ 2 ∂μ) ^ 2 ≤
        3 * ((k : ℕ) : ℝ) ^ 2 * R ^ 2 := by
      have hsq : (∫ y, H y x ^ 2 ∂μ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hσ0 hσR 2
      have hsq0 : 0 ≤ (∫ y, H y x ^ 2 ∂μ) ^ 2 := sq_nonneg _
      calc 3 * ((k : ℕ) : ℝ) * (((k : ℕ) : ℝ) - 1) * (∫ y, H y x ^ 2 ∂μ) ^ 2
          ≤ 3 * ((k : ℕ) : ℝ) ^ 2 * (∫ y, H y x ^ 2 ∂μ) ^ 2 := by
            nlinarith [mul_nonneg hK hsq0]
        _ ≤ 3 * ((k : ℕ) : ℝ) ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    rw [hBkdef]
    linarith
  have hfin : ∫ x, ∫ Z, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) ∂μ
      ≤ Bk := by
    calc ∫ x, ∫ Z, cltT (fun y => H y x) (k : ℕ) Z ^ 4 ∂(Measure.pi fun _ : Fin (n + 1) => μ) ∂μ
        ≤ ∫ _x, Bk ∂μ := integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => integral_nonneg fun Z => by positivity)
            (integrable_const _) (Filter.Eventually.of_forall hx)
      _ = Bk := by simp
  rw [hcoord, hswap]
  exact hfin

end RieszChaos.ProofsB
