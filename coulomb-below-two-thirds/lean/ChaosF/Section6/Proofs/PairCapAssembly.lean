module
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

/-- An ordered sum over surviving labels differs by at most the absolute charges
of the deleted labels, provided pair weights are symmetric. -/
theorem pi_remove_pair_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S Q : Finset ι) (w : ι → ι → ℝ) (hsym : ∀ i j, w i j = w j i) :
    |(∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j) -
      (∑ i ∈ S \ Q, ∑ j ∈ (S \ Q).filter (fun j => i < j), w i j)| ≤
    ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |w i j| := by
  classical
  let A := S.product S
  let R := A.filter (fun p => p.1 < p.2)
  let D := R.filter (fun p => p.1 ∈ Q ∨ p.2 ∈ Q)
  let K := R.filter (fun p => p.1 ∉ Q ∧ p.2 ∉ Q)
  let E := (S ∩ Q).product S |>.filter (fun p => p.1 ≠ p.2)
  let f := fun p : ι × ι => w p.1 p.2
  have hsumR : ∑ p ∈ R, f p = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), w i j := by
    simp [R,A,f,Finset.sum_filter,Finset.sum_product]
  have hsumK : ∑ p ∈ K, f p = ∑ i ∈ S \ Q, ∑ j ∈ (S \ Q).filter (fun j => i < j), w i j := by
    have he : K = ((S \ Q).product (S \ Q)).filter (fun p => p.1 < p.2) := by
      ext p
      rcases p with ⟨i,j⟩
      simp only [K,R,A,Finset.mem_filter]
      change ((i,j) ∈ S ×ˢ S ∧ i < j) ∧ i ∉ Q ∧ j ∉ Q ↔ (i,j) ∈ (S \ Q) ×ˢ (S \ Q) ∧ i < j
      simp only [Finset.mem_product,Finset.mem_sdiff]
      tauto
    rw [he]
    simp [f,Finset.sum_filter,Finset.sum_product]
  have hpart : ∑ p ∈ R, f p = (∑ p ∈ D,f p) + ∑ p ∈ K,f p := by
    have he : K = R.filter (fun p => ¬(p.1 ∈ Q ∨ p.2 ∈ Q)) := by ext p; simp [K,not_or]
    rw [he]
    exact (Finset.sum_filter_add_sum_filter_not R (fun p => p.1 ∈ Q ∨ p.2 ∈ Q) f).symm
  have hsumE : ∑ p ∈ E, |f p| = ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |w i j| := by
    have he (i : ι) : S.erase i = S.filter (fun j => i ≠ j) := by
      ext j; simp [Finset.mem_erase,ne_comm,and_comm]
    simp_rw [he, Finset.sum_filter]
    simp [E,f,Finset.sum_filter,Finset.sum_product]
  let flip := fun p : ι × ι => if p.1 ∈ Q then p else (p.2,p.1)
  have hmap (p : ι × ι) (hp : p ∈ D) : flip p ∈ E := by
    rcases p with ⟨i,j⟩
    simp only [D,R,A,Finset.mem_filter] at hp
    change ((i,j) ∈ S ×ˢ S ∧ i < j) ∧ (i ∈ Q ∨ j ∈ Q) at hp
    simp only [Finset.mem_product] at hp
    obtain ⟨⟨⟨h₁,h₂⟩,hlt⟩,hq⟩ := hp
    try dsimp at *
    by_cases hi : i ∈ Q
    · simp [E,flip,hi,h₁,h₂,hlt.ne]
    · have hj := hq.resolve_left hi
      simp [E,flip,hi,h₁,h₂,hj,hlt.ne.symm]
  have hinj : Set.InjOn flip D := by
    intro p hp q hq he
    have hp' : p.1 < p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    have hq' : q.1 < q.2 := (mem_filter.mp (mem_filter.mp hq).1).2
    unfold flip at he
    split at he <;> split at he
    · exact he
    · have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      dsimp at h₁ h₂
      exact False.elim (lt_asymm hp' (by simpa only [← h₁,← h₂] using hq'))
    · have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      dsimp at h₁ h₂
      exact False.elim (lt_asymm hp' (by simpa only [h₁,h₂] using hq'))
    · exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hw (p : ι × ι) : |f (flip p)| = |f p| := by
    unfold flip
    split
    · rfl
    · exact congrArg abs (hsym _ _)
  rw [← hsumR,← hsumK,← hsumE,hpart,add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ p ∈ D.image flip, |f p| := by rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl (fun p _ => (hw p).symm)
    _ ≤ ∑ p ∈ E, |f p| := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp; exact hmap q hq)
      (fun _ _ _ => abs_nonneg _)

/-- Count at most m nonzero partners of each deleted label; no probability input. -/
theorem pi_deleted_rows {ι : Type*} [DecidableEq ι] (S Q : Finset ι) (w : ι → ι → ℝ)
    (m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hcount : ∀ i ∈ S, ((S.erase i).filter (fun j => w i j ≠ 0)).card ≤ m)
    (hbound : ∀ i ∈ S, ∀ j ∈ S.erase i, |w i j| ≤ B) :
    ∑ i ∈ S ∩ Q, ∑ j ∈ S.erase i, |w i j| ≤ m * Q.card * B := by
  classical
  have hr (i : ι) (hi : i ∈ S) : ∑ j ∈ S.erase i, |w i j| ≤ m * B := by
    have hh : ∑ j ∈ S.erase i, |w i j| = ∑ j ∈ (S.erase i).filter (fun j => w i j ≠ 0), |w i j| := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hz : w i j = 0 <;> simp [hz]
    rw [hh]
    calc
      _ ≤ ∑ _j ∈ (S.erase i).filter (fun j => w i j ≠ 0), B :=
        Finset.sum_le_sum fun j hj => hbound i hi j (Finset.mem_filter.mp hj).1
      _ = ((S.erase i).filter (fun j => w i j ≠ 0)).card * B := by simp
      _ ≤ m * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i hi) hB
  calc
    _ ≤ ∑ _i ∈ S ∩ Q, (m : ℝ) * B := Finset.sum_le_sum fun i hi => hr i (Finset.mem_inter.mp hi).1
    _ = ((S ∩ Q).card : ℝ) * (m * B) := by simp
    _ ≤ Q.card * (m * B) := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
    _ = _ := by ring
end ChaosF.Proofs
