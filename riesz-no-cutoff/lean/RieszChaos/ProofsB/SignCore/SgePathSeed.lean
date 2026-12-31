module

public import RieszChaos.ProofsB.SignCore.SgePathBase
public import RieszChaos.ProofsB.SignCore.SgwDefs

@[expose] public section

namespace RieszChaos.ProofsB

/-- The vertices that receive differentiation directions, together with the path root. -/
def sgePathMarks {ι : Type*} [DecidableEq ι] {m : ℕ} {E : Type*}
    (p : ι) (a : Fin m → ι × E) : Finset ι :=
  insert p (Finset.univ.image fun i => (a i).1)

/-- Independent paths start the graph-bound induction with a zero edge budget. -/
theorem sge_path_base_graph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {P : Phase → Phase} (hP : ContDiff ℝ m P)
    (ω : Sym2 ι → ℝ) (hω : ∀ e, 0 ≤ ω e) (k : ℕ)
    (p : ι) (z : ι → Phase) (a : Fin m → ι × Phase) (ha : ∀ i, ‖(a i).2‖ ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hD : ‖iteratedFDeriv ℝ m P (z p)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun w : ι → Phase => P (w p)) z
      (fun i => Pi.single (a i).1 (a i).2)‖ ≤ C * sgwAn ω k (sgePathMarks p a) := by
  classical
  by_cases h : ∃ i, (a i).1 ≠ p
  · rw [sge_path_base_zero hP p z a h, norm_zero]
    refine mul_nonneg hC ?_
    unfold sgwAn
    split
    · exact zero_le_one
    · exact Finset.sum_nonneg fun G _ => by
        split
        · exact Finset.prod_nonneg fun e _ => hω e
        · exact le_rfl
  · have heq (i : Fin m) : (a i).1 = p := by
      by_contra hi
      exact h ⟨i, hi⟩
    have hmarks : sgePathMarks p a = {p} := by
      ext q
      simp only [sgePathMarks, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      aesop
    rw [hmarks, sgwAn]
    simpa using sge_path_base_bound hP p z a ha hC hD

/-- The scaled independent characteristic satisfies the initial graph bound,
with the constants of the one-particle characteristic regularity estimate. -/
theorem sge_path_independent_graph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b h l s : ℝ} {Φ : ℝ → ℝ → Phase → Phase} {M : ℕ}
    (D : ScaledPathDerivInput b h l (fun r z => independentPath Φ s r z) M)
    (ω : Sym2 ι → ℝ) (hω : ∀ e, 0 ≤ ω e) (k : ℕ)
    (p : ι) (z : ι → Phase) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) h)
    {m : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M) (a : Fin m → ι × Phase)
    (ha : ∀ i, ‖(a i).2‖ ≤ 1) (hratio : 0 ≤ b / l) :
    ‖iteratedFDeriv ℝ m (fun w : ι → Phase => scalePhase b h
        (independentPath Φ s u (unscalePhase b h (w p)))) z
      (fun i => Pi.single (a i).1 (a i).2)‖ ≤
      (D.D m * (b / l) ^ (m - 1)) * sgwAn ω k (sgePathMarks p a) := by
  exact sge_path_base_graph ((D.contDiff u hu).of_le (by exact_mod_cast hmM))
    ω hω k p z a ha (mul_nonneg (D.D_nonneg m) (pow_nonneg hratio _))
    (D.deriv u hu m hm hmM (z p))

#print axioms sge_path_base_graph
#print axioms sge_path_independent_graph

end RieszChaos.ProofsB
