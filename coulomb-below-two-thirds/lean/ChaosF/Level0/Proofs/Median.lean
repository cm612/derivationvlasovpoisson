module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open Finset

theorem median_separation_proof {n : ℕ} (t : Fin n → ℝ) (D w : ℝ) (hD : 0 < D)
    (hwin : ∀ x : ℝ, ((Finset.univ.filter (fun p => |t p - x| < D)).card : ℝ) ≤ w) :
    ∃ x : ℝ, (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => t p ≤ x - D)).card : ℝ) ∧
      (n : ℝ) / 2 - w ≤ ((Finset.univ.filter (fun p => x + D ≤ t p)).card : ℝ) := by
  classical
  let low := fun x : ℝ => Finset.univ.filter (fun p => t p ≤ x)
  let high := fun x : ℝ => Finset.univ.filter (fun p => x ≤ t p)
  have hw : 0≤w := le_trans (by positivity) (hwin 0)
  by_cases hn : n=0
  · subst n
    exact ⟨0,by simp; linarith,by simp; linarith⟩
  let vals := (Finset.univ : Finset (Fin n)).image t
  have hv : vals.Nonempty := by
    obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
    exact ⟨t i,Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  let S := vals.filter (fun x => (n:ℝ)/2 ≤ (low x).card)
  have hS : S.Nonempty := by
    refine ⟨vals.max' hv,Finset.mem_filter.mpr ⟨Finset.max'_mem _ _,?_⟩⟩
    have heq : low (vals.max' hv)=Finset.univ := by
      ext i
      simp only [low,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [heq,Finset.card_univ,Fintype.card_fin]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  let x := S.min' hS
  have hx := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hlo : (n:ℝ)/2 ≤ (low x).card := hx.2
  let below := Finset.univ.filter (fun p : Fin n => t p < x)
  have hb : ((below.card:ℕ):ℝ) ≤ (n:ℝ)/2 := by
    by_cases hb0 : below.Nonempty
    · let bvals := below.image t
      have hbv : bvals.Nonempty := hb0.image _
      let y := bvals.max' hbv
      obtain ⟨j,hj,hyj⟩ := Finset.mem_image.mp (Finset.max'_mem bvals hbv)
      have hyx : y<x := by change bvals.max' hbv < x; rw [←hyj]; exact (Finset.mem_filter.mp hj).2
      have hyl : y∈vals := by change bvals.max' hbv ∈ vals; rw [←hyj]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hnot : y∉S := fun h=> (not_le_of_gt hyx) (Finset.min'_le S y h)
      have hlow : ((low y).card:ℝ)<(n:ℝ)/2 := by
        by_contra! hh
        exact hnot (Finset.mem_filter.mpr ⟨hyl,hh⟩)
      have hcard : below.card≤(low y).card := Finset.card_le_card (by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' _ _ (Finset.mem_image_of_mem t hi)⟩)
      exact (Nat.cast_le.mpr hcard).trans hlow.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hb0,Finset.card_empty]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      simp only [Nat.cast_zero]; linarith
  have hc : below.card+(high x).card=n := by
    have heq : below∪high x=Finset.univ := by
      ext i; simp [below,high,lt_or_ge]
    have hdisj : Disjoint below (high x) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (not_le_of_gt (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hj).2
    rw [←Finset.card_union_of_disjoint hdisj,heq,Finset.card_univ,Fintype.card_fin]
  have hhi : (n:ℝ)/2≤(high x).card := by
    have hr : (below.card:ℝ)+(high x).card=n := by exact_mod_cast hc
    linarith
  refine ⟨x,?_ ,?_⟩
  · let A := Finset.univ.filter (fun p : Fin n => t p≤x-D)
    let W := Finset.univ.filter (fun p : Fin n => |t p-x|<D)
    have hsub : low x ⊆ A∪W := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      by_cases ha : t i≤x-D
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,abs_lt.mpr (by constructor <;> linarith)⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le A W)
    have hr : ((low x).card:ℝ)≤(A.card:ℝ)+W.card := by exact_mod_cast h
    linarith [hwin x]
  · let A := Finset.univ.filter (fun p : Fin n => x+D≤t p)
    let W := Finset.univ.filter (fun p : Fin n => |t p-x|<D)
    have hsub : high x ⊆ A∪W := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      by_cases ha : x+D≤t i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,abs_lt.mpr (by constructor <;> linarith)⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le A W)
    have hr : ((high x).card:ℝ)≤(A.card:ℝ)+W.card := by exact_mod_cast h
    linarith [hwin x]

end ChaosF.Proofs
