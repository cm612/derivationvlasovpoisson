module

public import ChaosF.Section7.Proofs.SignedJoin
public import ChaosF.Section7.Proofs.SignedDisjointCover

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- At each receiver, at most one edge in each disjoint matching can
contribute to the absolute row sum. -/
theorem signed_receiver_cap {N K : ℕ} {n : Fin K → ℕ}
    (S : Finset (Fin N)) (P : Fin N → Fin N → Prop)
    (g : Fin N → Fin N → ℝ)
    (M : (k : Fin K) → Fin (n k) → Fin N × Fin N)
    (hMatch : ∀ k, IsMatching (M k))
    (hP : ∀ i j, P i j ↔ P j i) (hSymm : ∀ i j, g j i=g i j)
    (hZero : ∀ i∈S, ∀ j∈S, i<j → ¬P i j → g i j=0)
    (hCover : ∀ i∈S, ∀ j∈S, i<j → P i j →
      ∃ p : (k : Fin K) × Fin (n k), M p.1 p.2=(i,j) ∨ M p.1 p.2=(j,i))
    (B : ℝ) (hB : 0 ≤ B) (hCap : ∀ k e, |g (M k e).1 (M k e).2| ≤ B) :
    ∀ i∈S, ∑ j∈S.erase i, |g i j| ≤ (K:ℝ)*B := by
  classical
  intro i hi
  let T := (S.erase i).filter (P i)
  have hnot (j : Fin N) (hj : j∈S.erase i) (ht : j∉T) : g i j=0 := by
    have hPj : ¬P i j := by intro hp; exact ht (Finset.mem_filter.mpr ⟨hj,hp⟩)
    obtain hj' | hj' := lt_or_gt_of_ne (Finset.ne_of_mem_erase hj).symm
    · exact hZero i hi j (Finset.mem_of_mem_erase hj) hj' hPj
    · rw [hSymm j i]
      exact hZero j (Finset.mem_of_mem_erase hj) i hi hj' (fun h => hPj ((hP j i).mp h))
  have hcov (j : T) : ∃ p : (k : Fin K) × Fin (n k), M p.1 p.2=(i,j.1) ∨ M p.1 p.2=(j.1,i) := by
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp j.property
    obtain hj' | hj' := lt_or_gt_of_ne (Finset.ne_of_mem_erase hj).symm
    · exact hCover i hi j (Finset.mem_of_mem_erase hj) hj' hp
    · obtain ⟨q,hq⟩ := hCover j (Finset.mem_of_mem_erase hj) i hi hj' ((hP i j).mp hp)
      exact ⟨q,Or.symm hq⟩
  choose Q hQ using hcov
  have hk : Function.Injective (fun j : T => (Q j).1) := by
    intro j j' he
    change (Q j).1 = (Q j').1 at he
    generalize hqa : Q j = q at he
    obtain ⟨k,a⟩ := q
    generalize hqb : Q j' = q' at he
    obtain ⟨k',a'⟩ := q'
    change k = k' at he
    subst k'
    have ha := hQ j
    have hb := hQ j'
    rw [hqa] at ha
    rw [hqb] at hb
    have hj : (j:Fin N) ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp j.property).1
    have hj' : (j':Fin N) ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp j'.property).1
    by_cases haa : a=a'
    · subst a'
      apply Subtype.ext
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact congrArg Prod.snd (ha.symm.trans hb)
      · exact (hj' (congrArg Prod.fst (hb.symm.trans ha))).elim
      · exact (hj (congrArg Prod.fst (ha.symm.trans hb))).elim
      · exact congrArg Prod.fst (ha.symm.trans hb)
    · have hd := signed_matching_disjoint (M k) (hMatch k) haa
      rcases ha with ha|ha <;> rcases hb with hb|hb
      · exact (hd.1 (by rw [ha,hb])).elim
      · exact (hd.2.1 (by rw [ha,hb])).elim
      · exact (hd.2.2.1 (by rw [ha,hb])).elim
      · exact (hd.2.2.2 (by rw [ha,hb])).elim
  have hcard : T.card ≤ K := by
    simpa using Fintype.card_le_of_injective (fun j : T => (Q j).1) hk
  have hpoint (j : Fin N) (hj : j∈T) : |g i j| ≤ B := by
    let p := Q ⟨j,hj⟩
    rcases hQ ⟨j,hj⟩ with h|h
    · have hc := hCap p.1 p.2
      change M p.1 p.2=(i,j) at h
      simpa only [h] using hc
    · have hc := hCap p.1 p.2
      change M p.1 p.2=(j,i) at h
      simpa only [h,hSymm i j] using hc
  calc
    _ = ∑ j∈T, |g i j| := (Finset.sum_subset (Finset.filter_subset _ _) (by
      intro j hj ht
      rw [hnot j hj ht,abs_zero])).symm
    _ ≤ ∑ _j∈T, B := Finset.sum_le_sum hpoint
    _ = (T.card:ℝ)*B := by simp
    _ ≤ (K:ℝ)*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

end ChaosF.S7
