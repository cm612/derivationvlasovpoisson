module
public import RepulsiveChaos.Stress.Rest.Removable.RemovalExchange

/-! # Removed-value budget in the frozen form (blueprint `R5`, `removed_value_budget`).

The nominal bound `removed_value_budget_nominal` with `Tn = p.T` gives the frozen statement when `p.T > 0`
(`nominalRemovableMajorant p.T = removableMajorant p` and `nominalRemovedValue p.T = removedValue`). When
`p.T = 0` every removal time is `0`, and the packing bound on the entry points gives the claim directly. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Packing bound for a removal sum at fixed points, one point per label. -/
theorem point_sum_le {n : ℕ} (k : ℕ) (hn : n ≤ k) (b : RemovableBumps) (Cpk : ℝ) (hCpk : 0 < Cpk)
    (hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk)
    (m : ℝ → Finset (Fin n)) (z : Fin n → Phase) (r : Fin b.m → ℝ) :
    ∑ α : Fin b.m, ∑ i ∈ m (r α), positiveBump (z i - b.center α) ≤ (k : ℝ) * Cpk := by
  calc ∑ α : Fin b.m, ∑ i ∈ m (r α), positiveBump (z i - b.center α)
      ≤ ∑ α : Fin b.m, ∑ i : Fin n, positiveBump (z i - b.center α) :=
        Finset.sum_le_sum (fun α _ => Finset.sum_le_univ_sum_of_nonneg (fun i => positiveBump_nonneg' _))
    _ = ∑ i : Fin n, ∑ α : Fin b.m, positiveBump (z i - b.center α) := Finset.sum_comm
    _ ≤ ∑ i : Fin n, Cpk := Finset.sum_le_sum (fun i _ => hpk _)
    _ = (n : ℝ) * Cpk := by simp
    _ ≤ (k : ℝ) * Cpk := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hCpk.le

/-- (R5) `Q₊ := ∑_α removedValue ≤ C (k + E_B + |Z_B(g₊)|)` in the frozen form, with the majorant `removableMajorant`. -/
theorem removed_value_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (m : ℝ → Finset (Fin n)), GrowingList p m → ∀ (b : RemovableBumps) (Cb : ℝ), b.Valid p Cb →
      ∑ α, removedValue p a m b α ≤
        C * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)|) := by
  obtain ⟨C0, hC0, hnom⟩ := removed_value_budget_nominal
  obtain ⟨Cpk, hCpk, hpk_all⟩ := bump_packing
  refine ⟨C0 + 2 * Cpk + 1, by linarith, ?_⟩
  intro n p a ha m hm b Cb hb
  have hsep := hb.2.2.1
  have hpk : ∀ z : Phase, ∑ α : Fin b.m, positiveBump (z - b.center α) ≤ Cpk :=
    fun z => hpk_all b.m b.center hsep z
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hext : 0 ≤ growingExterior p a m := by
    unfold growingExterior
    exact setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ => norm_nonneg _))
  have hk : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hW0 : (0 : ℝ) ≤ |signedGrowingWork p a m (removableMajorant p b)| := abs_nonneg _
  have hX : (0 : ℝ) ≤ (p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)| :=
    add_nonneg (add_nonneg hk hext) hW0
  have hCgeC0 : C0 ≤ C0 + 2 * Cpk + 1 := by linarith
  rcases hT0.lt_or_eq with hT | hT
  · -- `p.T > 0`: the nominal bound with `Tn = p.T` is the frozen statement.
    have h := hnom p a ha p.T hT le_rfl m hm b Cb hb
    have hmul : C0 * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)|) ≤
        (C0 + 2 * Cpk + 1) * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)|) :=
      mul_le_mul_of_nonneg_right hCgeC0 hX
    exact h.trans hmul
  · -- `p.T = 0`: all removal times vanish and the packing bound applies at the initial points.
    have hr0 : ∀ α : Fin b.m, b.removal α = 0 := by
      intro α
      have h1 := (hb.2.1 α).2
      have h0 := (hb.2.1 α).1
      linarith
    have hLHS : ∑ α, removedValue p a m b α =
        ∑ α : Fin b.m, ∑ i ∈ m 0, positiveBump (freeCoordinate p.T 0 (a.x 0 i, a.v 0 i) - b.center α) := by
      unfold removedValue
      simp only [hr0]
    have hpt : ∑ α : Fin b.m, ∑ i ∈ m 0, positiveBump (freeCoordinate p.T 0 (a.x 0 i, a.v 0 i) - b.center α)
        ≤ (p.k : ℝ) * Cpk :=
      point_sum_le p.k ha.count b Cpk hCpk hpk m (fun i => freeCoordinate p.T 0 (a.x 0 i, a.v 0 i)) (fun _ => 0)
    have hkC : (p.k : ℝ) * Cpk ≤ (C0 + 2 * Cpk + 1) * (p.k : ℝ) := by
      have : Cpk ≤ C0 + 2 * Cpk + 1 := by linarith
      nlinarith
    have hkX : (C0 + 2 * Cpk + 1) * (p.k : ℝ) ≤
        (C0 + 2 * Cpk + 1) * ((p.k : ℝ) + growingExterior p a m + |signedGrowingWork p a m (removableMajorant p b)|) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      linarith
    rw [hLHS]
    exact hpt.trans (hkC.trans hkX)

end RepulsiveChaos
end
