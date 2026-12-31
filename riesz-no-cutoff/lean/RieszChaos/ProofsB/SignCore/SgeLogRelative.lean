module

public import RieszChaos.ProofsB.SignCore.SgeInitialLogDef
public import RieszChaos.ProofsB.VarSup.PicardAffine

/-! # Logarithmic derivatives of a triangular array at time zero -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set VarSupPicard
open scoped ContDiff

theorem sge_initial_log_of_relative (D : CutTrial)
    (H : ∀ n : ℕ, ∀ {a : ℝ}, 0 < a →
      (∀ N : ℕ, 1 ≤ N → (∀ z, 0 < D.F N 0 z) ∧ ContDiff ℝ ∞ (D.F N 0)) ∧
      ∃ B : ℝ, 1 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ z, ∀ i : ℕ, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (D.F N 0) z‖ ≤ B * (N : ℝ)^a * D.F N 0 z) :
    SgeInitialLog D := by
  intro n κ hκ
  let a := κ / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hs,B,hB,hb⟩ := H n ha
  have hp := RelativeLogConstantN_pos n
  have hB' : 0 < B := by linarith
  refine ⟨hs,RelativeLogConstantN n * B^n, by positivity, fun N hN z i hi hin => ?_⟩
  let R := B * (N : ℝ)^a
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hn ha.le)
  have hc : ContDiff ℝ n (D.F N 0) := (hs N hN).2.of_le (by simp)
  have hz := (hs N hN).1
  have hj : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ x ∈ (univ : Set Phase),
      ‖iteratedFDerivWithin ℝ j (D.F N 0) univ x‖ ≤ R^j * D.F N 0 x := by
    intro j hj hjn x _
    rw [iteratedFDerivWithin_univ]
    exact (hb N hN x j hj hjn).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by omega)) (hz x).le)
  have h := (relative_partition_log_N n univ _ R uniqueDiffOn_univ hc.contDiffOn
    (fun x _ => hz x) (zero_le_one.trans hr) hj).2 i hi hin z (mem_univ z)
  rw [iteratedFDerivWithin_univ] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hin) hp.le).trans ?_)
  unfold R
  rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hn
  unfold a
  field_simp
  linarith

#print axioms sge_initial_log_of_relative
end RieszChaos.ProofsB
