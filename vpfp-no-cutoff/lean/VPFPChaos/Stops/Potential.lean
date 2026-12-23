module

public import VPFPChaos.Stops.Defs
import VPFPChaos.Hierarchy.FluxGeom
import VPFPChaos.Setting.Oddness

/-! Lower bounds for the potential and the total contribution of separated pairs. -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos.Hierarchy

variable {I : Interaction}

/-- Off the singular set, the potential is bounded below by the attractive Coulomb pole
plus a constant. For the repulsive sign the constant alone suffices. -/
theorem g_lower_bound : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Pos, x ∉ I.geom.periods →
    -(I.c / Metric.infDist x I.geom.periods) - Cg ≤ I.g x ∧
      (I.ε = 1 → -Cg ≤ I.g x) := by
  obtain ⟨C, hC, hlow⟩ := Hierarchy.g_lower I
  have hd (x : Pos) (hx : x ∉ I.geom.periods) : 0 < Metric.infDist x I.geom.periods :=
    ((Oddness.periods_isClosed I).notMem_iff_infDist_pos ⟨0, Geometry.zero_mem_periods _⟩).mp hx
  by_cases he : I.ε = 1
  · obtain ⟨D, hD, hrep⟩ := Hierarchy.g_lower_rep I he
    refine ⟨max C D, hC.trans (le_max_left ..), fun x hx => ⟨?_, fun _ => ?_⟩⟩
    · linarith [hlow x (hd x hx), le_max_left C D]
    · linarith [hrep x (hd x hx), le_max_right C D]
  · exact ⟨C, hC, fun x hx => ⟨hlow x (hd x hx), fun h => (he h).elim⟩⟩

private theorem upper_pair_sum {k : ℕ} (f : Fin k → Fin k → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ i j, i < j → f i j ≤ B) :
    2 * (∑ i, ∑ j, if i < j then f i j else 0) ≤ (k : ℝ) ^ 2 * B := by
  classical
  let a (i j : Fin k) : ℝ := if i < j then f i j else 0
  have hsum : ∑ i, ∑ j, a i j = ∑ i, ∑ j, a j i := Finset.sum_comm
  change 2 * (∑ i, ∑ j, a i j) ≤ _
  -- The two orientations of a pair contribute at most one copy of B.
  calc
    _ = (∑ i, ∑ j, a j i) + (∑ i, ∑ j, a i j) := by
      rw [two_mul, ← hsum]
    _ = ∑ i : Fin k, ∑ j : Fin k, (a j i + a i j) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rcases lt_trichotomy i j with h | rfl | h
      · simpa [a, h, not_lt_of_ge h.le] using hf i j h
      · simpa [a] using hB
      · simpa [a, h, not_lt_of_ge h.le] using hf j i h
    _ = _ := by simp [pow_two, mul_assoc]

/-- The total negative potential on configurations separated at scale `Rr N`. -/
theorem potential_separated :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N] (k : ℕ) (z : Fin k → Phase),
      (∀ i j, i ≠ j → Rr N < rd I.geom (z i).1 (z j).1) →
        -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
          (k : ℝ) ^ 2 * (I.c / (N * Rr N) + Cg / N) := by
  obtain ⟨C, hC, hg⟩ := g_lower_bound (I := I)
  refine ⟨C, hC, fun N _ k z hz => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < Rr N := Real.rpow_pos_of_pos hN _
  have hc := I.c_pos
  let B := I.c / (N * Rr N) + C / N
  let f (i j : Fin k) := -I.g ((z i).1 - (z j).1) / (N : ℝ)
  have hf (i j : Fin k) (hij : i < j) : f i j ≤ B := by
    have hr := hz i j hij.ne
    have hp : (z i).1 - (z j).1 ∉ I.geom.periods := by
      intro hm
      rw [rd, Metric.infDist_zero_of_mem hm] at hr
      linarith
    have h := (hg _ hp).1
    change -(I.c / rd I.geom (z i).1 (z j).1) - C ≤ _ at h
    have hd := div_le_div_of_nonneg_left hc.le hR hr.le
    dsimp [B, f]
    calc
      _ ≤ (I.c / Rr N + C) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN.le
      _ = _ := by ring
  have hB : 0 ≤ B := by dsimp [B]; positivity
  convert upper_pair_sum f B hB hf using 1
  simp only [f, Finset.mul_sum]
  congr 1
  ext i
  congr 1
  ext j
  split_ifs <;> ring


/-- The negative potential on the dual-bound set. The lower bound `2 ≤ N`
ensures the attractive separation radius is strictly positive. -/
theorem potential_on_Aset :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (A : ℝ) (k : ℕ) (z : Fin k → Phase),
      z ∈ Aset I.ε I.geom N A k →
        -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
          (k : ℝ) ^ 2 * ((if I.ε = 1 then 0 else I.c * Lg N) + Cg / N) := by
  obtain ⟨C, hC, hg⟩ := g_lower_bound (I := I)
  refine ⟨C, hC, fun N _ hN A k z hz => ?_⟩
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hL : 0 < Lg N := Real.log_pos hN'
  have hc := I.c_pos
  let B := (if I.ε = 1 then 0 else I.c * Lg N) + C / N
  let f (i j : Fin k) := -I.g ((z i).1 - (z j).1) / (N : ℝ)
  have hf (i j : Fin k) (hij : i < j) : f i j ≤ B := by
    have hr := hz.1 i j hij.ne
    have hd := (rStarE_nonneg N I.ε).trans_lt hr
    have hp : (z i).1 - (z j).1 ∉ I.geom.periods := by
      intro hm
      rw [rd, Metric.infDist_zero_of_mem hm] at hd
      linarith
    have h := hg _ hp
    dsimp [f, B]
    by_cases he : I.ε = 1
    · rw [if_pos he, zero_add]
      exact div_le_div_of_nonneg_right (by linarith [h.2 he]) hNp.le
    · rw [if_neg he]
      have hr' : ((N : ℝ) * Lg N)⁻¹ < rd I.geom (z i).1 (z j).1 := by
        simpa [rStarE, he, rStar, Lg] using hr
      have hi : (rd I.geom (z i).1 (z j).1)⁻¹ ≤ (N : ℝ) * Lg N := by
        simpa using inv_anti₀ (inv_pos.mpr (mul_pos hNp hL)) hr'.le
      have hlow := h.1
      change -(I.c / rd I.geom (z i).1 (z j).1) - C ≤ _ at hlow
      rw [div_eq_mul_inv] at hlow
      rw [div_le_iff₀ hNp]
      have hcn : (I.c * Lg N + C / N) * N = I.c * ((N : ℝ) * Lg N) + C := by
        field_simp
      rw [hcn]
      linarith [mul_le_mul_of_nonneg_left hi hc.le]
  have hB : 0 ≤ B := by dsimp [B]; split_ifs <;> positivity
  convert upper_pair_sum f B hB hf using 1
  simp only [f, Finset.mul_sum]
  congr 1
  ext i
  congr 1
  ext j
  split_ifs <;> ring

end VPFPChaos.Stops
