module

public import ChaosF.Section9.Proofs.OmiInnerCap
public import ChaosF.Gen.EnvVel

/-! # Restoring the full score on one old block -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set MeasureTheory

theorem omi_inner_integral {N : ℕ} (hN : 2 ≤ N) {pad Cf cf : ℝ} (E : Env)
    (hE : E.Good pad Cf cf) (Z : ℝ → Config N) (hz : E.Solution Z)
    (A : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ E.T) :
    |(∫ u in a..b, omi_inner_near E A u (Z u)) -
      (∫ u in a..b, charge N * pairSum A (pairS E.s (E.K N) u) (Z u))| ≤
      charge N * ((A.card:ℝ)^2 * (2 * Cf * (dm N ^ 2)⁻¹)) * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 E.T := Icc_subset_Icc ha hb
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hz.2 t).continuousAt
  have hp (k : Fin N) : Continuous (fun t => (Z t k).1) := ((continuous_apply k).comp hZ).fst
  have hfull : IntervalIntegrable (fun u => charge N *
      pairSum A (pairS E.s (E.K N) u) (Z u)) volume a b := by
    apply IntervalIntegrable.const_mul
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    unfold pairSum
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
    exact (omi_inner_cont hN E hE Z hz i j (Finset.mem_filter.mp hj).2.ne).mono hsub
  have hnear : IntervalIntegrable (fun u => omi_inner_near E A u (Z u)) volume a b := by
    unfold omi_inner_near
    apply IntervalIntegrable.const_mul
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    simp_rw [Finset.sum_filter]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i < j
    · have hc := (omi_inner_cont hN E hE Z hz i j hij.ne).mono hsub
      have hm : MeasurableSet {u | ‖(Z u i).1 - (Z u j).1‖ < dm N} :=
        (isOpen_lt ((hp i).sub (hp j)).norm continuous_const).measurableSet
      refine Integrable.congr (hc.integrableOn_Icc.indicator hm) ?_
      filter_upwards with u
      by_cases hd : ‖(Z u i).1 - (Z u j).1‖ < dm N <;> simp [Set.indicator,hij,hd]
    · simp [hij]
  rw [← intervalIntegral.integral_sub hnear hfull, ← Real.norm_eq_abs]
  have hcap := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (f := fun u => omi_inner_near E A u (Z u) -
      charge N * pairSum A (pairS E.s (E.K N) u) (Z u))
    (C := charge N * ((A.card:ℝ)^2 * (2 * Cf * (dm N ^ 2)⁻¹)))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hcap
  apply hcap
  intro u hu
  rw [uIoc_of_le hab] at hu
  exact omi_inner_cap hN E hE (hsub ⟨hu.1.le,hu.2⟩) A (Z u)

end ChaosF.Proofs
