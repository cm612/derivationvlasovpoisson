module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.S7

/-- Matching enumerations may reverse any pair: the sum over all retained
unordered pairs is unchanged, provided the weight is symmetric and all
omitted pairs have zero weight. -/
theorem signed_join_sum {I : Type*} [LinearOrder I] [DecidableEq I]
    {K : ℕ} {n : Fin K → ℕ} (S : Finset I) (Q : I → I → Prop)
    (f : I → I → ℝ) (M : (k : Fin K) → Fin (n k) → I × I)
    (hQ : ∀ i j, Q j i ↔ Q i j)
    (hf : ∀ i j, f j i = f i j)
    (hz : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬Q i j → f i j = 0)
    (hM : ∀ k e, (M k e).1 ∈ S ∧ (M k e).2 ∈ S ∧
      (M k e).1 ≠ (M k e).2 ∧ Q (M k e).1 (M k e).2)
    (hCov : ∀ i ∈ S, ∀ j ∈ S, i < j → Q i j →
      ∃! p : (k : Fin K) × Fin (n k), M p.1 p.2 = (i,j) ∨ M p.1 p.2 = (j,i)) :
    (∑ i ∈ S, ∑ j ∈ S.filter (i < ·), f i j) =
      ∑ k, ∑ e, f (M k e).1 (M k e).2 := by
  classical
  let U := S.sigma fun i => S.filter fun j => i < j ∧ Q i j
  let p (x : (k : Fin K) × Fin (n k)) : Σ _ : I, I :=
    let w := M x.1 x.2
    if w.1 < w.2 then ⟨w.1,w.2⟩ else ⟨w.2,w.1⟩
  have hp (x : (k : Fin K) × Fin (n k)) :
      (p x).1 ∈ S ∧ (p x).2 ∈ S ∧ (p x).1 < (p x).2 ∧ Q (p x).1 (p x).2 := by
    obtain ⟨h₁,h₂,hne,hq⟩ := hM x.1 x.2
    unfold p
    dsimp only
    split_ifs with h
    · exact ⟨h₁,h₂,h,hq⟩
    · exact ⟨h₂,h₁,lt_of_le_of_ne (le_of_not_gt h) hne.symm,(hQ _ _).mpr hq⟩
  have he (x : (k : Fin K) × Fin (n k)) :
      M x.1 x.2 = ((p x).1,(p x).2) ∨ M x.1 x.2 = ((p x).2,(p x).1) := by
    unfold p
    dsimp only
    split_ifs <;> simp
  have hsum : (∑ x : (k : Fin K) × Fin (n k), f (M x.1 x.2).1 (M x.1 x.2).2) =
      ∑ x ∈ U, f x.1 x.2 := by
    apply Finset.sum_nbij p
    · intro x _
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp x
      exact Finset.mem_sigma.mpr ⟨h₁,Finset.mem_filter.mpr ⟨h₂,h₃,h₄⟩⟩
    · intro x _ y _ hxy
      obtain ⟨_,hbase,huniq⟩ := hCov _ (hp x).1 _ (hp x).2.1 (hp x).2.2.1 (hp x).2.2.2
      have hx := huniq x (he x)
      have hy := huniq y (hxy.symm ▸ he y)
      exact hx.trans hy.symm
    · intro x hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp hx
      obtain ⟨h₂,h₃,h₄⟩ := Finset.mem_filter.mp h₂
      obtain ⟨z,hz,_⟩ := hCov _ h₁ _ h₂ h₃ h₄
      refine ⟨z,Finset.mem_univ _,?_⟩
      rcases x with ⟨i,j⟩
      rcases hz with hh|hh
      · simp [p,hh,h₃]
      · simp [p,hh,not_lt_of_ge h₃.le]
    · intro x _
      rcases he x with h|h
      · exact
          congrArg (fun q : I × I => f q.1 q.2) h
      · exact (congrArg (fun q : I × I => f q.1 q.2) h).trans (hf _ _)
  rw [Finset.sum_sigma' Finset.univ (fun _ => Finset.univ)
      (fun k e => f (M k e).1 (M k e).2)]
  simp only [Finset.univ_sigma_univ]
  rw [hsum]
  change _ = ∑ x ∈ S.sigma (fun i => S.filter fun j => i < j ∧ Q i j), f x.1 x.2
  rw [←Finset.sum_sigma' S (fun i => S.filter fun j => i < j ∧ Q i j) f]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show S.filter (fun j => i < j ∧ Q i j) = (S.filter (i < ·)).filter (Q i) by
    ext j; simp [and_assoc]]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hnot
  obtain ⟨hjS,hij⟩ := Finset.mem_filter.mp hj
  exact hz i hi j hjS hij (fun hq => hnot (Finset.mem_filter.mpr ⟨hj,hq⟩))

end ChaosF.S7
