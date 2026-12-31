module

public import RieszChaos.ProofsB.SignCore.SgeChainBound
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Data.List.Basic

/-! # Mixed partial interpolation on a small ball -/
@[expose] public section

namespace RieszChaos.ProofsB

open Set Metric

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem sge_chain_line {d : I → X} {F : List I → X → ℝ}
    {δ : ℝ} {x : X} {c : I} {ds : List I} {j : ℕ} {t : ℝ}
    (hd : ∀ l : List I, l.length = j + ds.length →
      DifferentiableAt ℝ (F l) (x + t • δ • d c))
    (he : ∀ l : List I, l.length = j + ds.length →
      fderiv ℝ (F l) (x + t • δ • d c) (d c) = F (c :: l) (x + t • δ • d c)) :
    HasDerivAt (fun s : ℝ => δ^j * F (List.replicate j c ++ ds) (x + s • δ • d c))
      (δ^(j+1) * F (List.replicate (j+1) c ++ ds) (x + t • δ • d c)) t := by
  let l := List.replicate j c ++ ds
  have hl : l.length = j + ds.length := by simp [l]
  have ha : HasDerivAt (fun s : ℝ => x + s • δ • d c) (δ • d c) t := by
    simpa using (hasDerivAt_id (x := t)).smul_const (δ • d c) |>.const_add x
  have h := ((hd l hl).hasFDerivAt.comp_hasDerivAt t ha).const_mul (δ^j)
  rw [map_smul, he l hl, smul_eq_mul, ← mul_assoc, ← pow_succ] at h
  rw [List.replicate_succ, List.cons_append]
  exact h

theorem sge_ball_segment {x v : X} {t δ R : ℝ} (hv : ‖v‖ ≤ 1)
    (ht : t ∈ Icc (0:ℝ) R) (hδ : 0 ≤ δ) :
    x + t • δ • v ∈ closedBall x (R * δ) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ, abs_of_nonneg ht.1]
  exact mul_le_mul ht.2 (by simpa using mul_le_mul_of_nonneg_left hv hδ)
    (by positivity) (ht.1.trans ht.2)

#print axioms sge_chain_line
#print axioms sge_ball_segment

end RieszChaos.ProofsB
