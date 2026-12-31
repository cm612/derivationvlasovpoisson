module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

/-! # Interpolation on a segment by separated mean value points -/
@[expose] public section

namespace RieszChaos.ProofsB

open Set

theorem sge_chain_point {R A : ℝ} (hA : 0 ≤ A)
    {u : ℕ → ℝ → ℝ} {M : ℕ}
    (h : ∀ k < M, ∀ x ∈ Icc (0:ℝ) R, HasDerivAt (u k) (u (k+1) x) x)
    (hb : ∀ x ∈ Icc (0:ℝ) R, |u 0 x| ≤ A)
    (k : ℕ) (hk : k ≤ M) (x : ℝ) (hx : 0 ≤ x) (hr : x + 3^k ≤ R) :
    ∃ y ∈ Icc x (x + 3^k), |u k y| ≤ 2^k * A := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hr ⊢
    exact ⟨x,⟨le_rfl,by linarith⟩,hb x ⟨hx,by linarith⟩⟩
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    have hp : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    obtain ⟨a,ha,hu⟩ := ih (by omega) x hx (by linarith)
    obtain ⟨b,hb',hv⟩ := ih (by omega) (x + 2*3^k) (by linarith) (by linarith)
    have hab : 1 ≤ b-a := by linarith [ha.2,hb'.1]
    have hsub : Icc a b ⊆ Icc (0:ℝ) R :=
      Icc_subset_Icc (hx.trans ha.1) (hb'.2.trans (by linarith))
    have hd z hz := h k hk z (hsub hz)
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (u k) (u (k+1))
      (show a < b by linarith) (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨hz.1.le,hz.2.le⟩)
    refine ⟨c, ⟨ha.1.trans hc.1.le, hc.2.le.trans (hb'.2.trans (by linarith))⟩, ?_⟩
    rw [he, abs_div, abs_of_pos (by linarith : 0 < b - a)]
    refine (div_le_self (abs_nonneg _) hab).trans ?_
    exact (abs_sub _ _).trans ((add_le_add hv hu).trans_eq (by ring))

#print axioms sge_chain_point

end RieszChaos.ProofsB
