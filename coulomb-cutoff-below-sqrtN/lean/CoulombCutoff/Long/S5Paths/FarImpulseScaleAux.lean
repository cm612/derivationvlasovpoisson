module

public import CoulombCutoff.Long.S5Paths.Exponents

@[expose] public section

namespace CoulombCutoff

/-- Uniform cutoff and speed comparisons for assembling the three far-impulse bands. -/
theorem farImpulse_scale_data {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    {N : ℕ} (hN : 2 ≤ N) :
    let L := lScale N
    let V := L ^ (-(rangeOf β).eSlow)
    let R := (rangeOf β).Rsc N
    let b := (rangeOf β).bsc N
    let ε := cutoffScale β N
    let η := etaScale β N
    (N : ℝ)⁻¹ ≤ ε ∧ ε ≤ b ∧ b ≤ η ∧ η ≤ L ^ (-(9 : ℝ)) ∧ L ^ (-(9 : ℝ)) ≤ 1 ∧
      (N : ℝ)⁻¹ ≤ L ^ (-(5 : ℝ)) ∧ L ^ (-(5 : ℝ)) ≤ V ∧ V ≤ R ∧ R ≤ 1 ∧
      (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ V ∧ (N : ℝ)⁻¹ ≤ L ^ (-(1 : ℝ)) := by
  dsimp only
  let L := lScale N
  have hL := one_lt_lScale hN
  have hL0 : 0 ≤ L := by linarith
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  have hp (x y : ℝ) (hh : x ≤ y) : L ^ x ≤ L ^ y := Real.rpow_le_rpow_of_exponent_le hL.le hh
  have hne (x : ℝ) : (N : ℝ) ^ x = L ^ (42 * x) := by
    unfold L lScale
    rw [← Real.rpow_mul hn.le, show (1 / 42 : ℝ) * (42 * x) = x by ring]
  have hb : (rangeOf β).eb = -12.5 := by rcases hr with h | h <;> rw [h] <;> rfl
  have hbη : (rangeOf β).bsc N ≤ etaScale β N := by
    rw [PathRange.bsc, hb, etaScale_eq β (show 0 < N by omega)]
    exact hp _ _ (by unfold QExp; linarith [hβ.1])
  have hεb : cutoffScale β N ≤ (rangeOf β).bsc N := by
    rw [cutoffScale, hne, PathRange.bsc, hb]
    exact hp _ _ (by linarith [hβ.1])
  have hη : etaScale β N ≤ L ^ (-(9 : ℝ)) := by
    rw [etaScale_eq β (show 0 < N by omega)]
    exact hp _ _ (by unfold QExp; linarith [hβ.2])
  have hInv : (N : ℝ)⁻¹ = L ^ (-(42 : ℝ)) := by
    rw [← Real.rpow_neg_one, hne]
    congr 1 <;> norm_num
  have hV : L ^ (-(5 : ℝ)) ≤ L ^ (-(rangeOf β).eSlow) := by
    exact hp _ _ (by rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange])
  refine ⟨?_, hεb, hbη, hη, Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num),
    ?_, hV, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg_one, cutoffScale]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.2])
  · rw [hInv]
    exact hp _ _ (by norm_num)
  · unfold PathRange.Rsc
    exact hp _ _ (by rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange])
  · unfold PathRange.Rsc
    exact Real.rpow_le_one_of_one_le_of_nonpos hL.le
      (by rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange])
  · rw [hne]
    exact (hp _ (-5) (by norm_num)).trans hV
  · rw [hInv]
    exact hp _ _ (by norm_num)

end CoulombCutoff
