module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- A group contains at most its nominal number of indices, including
the last shortened group. -/
theorem frame_fine_group_card (n k g : ℕ) (hk : 0<k) :
    ((range n).filter (fun j=>j/k=g)).card≤k := by
  have hsub : (range n).filter (fun j=>j/k=g) ⊆ Ico (g*k) ((g+1)*k) := by
    intro j hj
    have he := (mem_filter.mp hj).2
    refine mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hk).mp (by rw [he]),(Nat.div_lt_iff_lt_mul hk).mp (by rw [he]; omega)⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Ico,Nat.add_mul]; simp)

/-- The number of block fibres touched by a group is at most
k/b + 2, without requiring the averaging grid to align with the blocks. -/
theorem frame_fine_group_blocks (n k b g : ℕ) (hk : 0<k) (hb : 0<b) :
    ((((range n).filter (fun j=>j/k=g)).image (fun j=>j/b)).card:ℝ)≤(k:ℝ)/b+2 := by
  let lo := g*k/b
  let hi := (g+1)*k/b
  have hsub : ((range n).filter (fun j=>j/k=g)).image (fun j=>j/b) ⊆ Icc lo hi := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    have he := (mem_filter.mp hj).2
    have h₁ : g*k≤j := (Nat.le_div_iff_mul_le hk).mp (by rw [he])
    have h₂ : j<(g+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by rw [he]; omega)
    exact mem_Icc.mpr ⟨Nat.div_le_div_right h₁,Nat.div_le_div_right h₂.le⟩
  have hle : lo≤hi := Nat.div_le_div_right (Nat.mul_le_mul_right k (Nat.le_succ g))
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have h₁ : (hi:ℝ)*(b:ℝ)≤(g+1:ℕ)*(k:ℝ) := by unfold hi; exact_mod_cast Nat.div_mul_le_self ((g+1)*k) b
  have h₂ : (g:ℝ)*(k:ℝ)<(lo:ℝ)*(b:ℝ)+(b:ℝ) := by
    have hmod := Nat.mod_lt (g*k) hb
    have he := Nat.mod_add_div (g*k) b
    rw [Nat.mul_comm b (g*k/b)] at he
    have hlt : g*k<lo*b+b := by unfold lo; omega
    exact_mod_cast hlt
  have hgap : (hi:ℝ)+1-(lo:ℝ)≤(k:ℝ)/b+2 := by
    have h₃ : ((hi:ℝ)+1-(lo:ℝ))*b≤(k:ℝ)+2*b := by
      push_cast at h₁
      nlinarith only [h₁,h₂]
    rw [show (k:ℝ)/b+2=((k:ℝ)+2*b)/b by field_simp]
    exact (le_div_iff₀ hb').mpr h₃
  calc
    _ ≤ ((Icc lo hi).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = (hi:ℝ)+1-(lo:ℝ) := by rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    _ ≤ _ := hgap

/-- Local block bounds sum over any one averaging group. -/
theorem frame_fine_group_block_sum (n k b g : ℕ) (hk : 0<k) (hb : 0<b)
    (f : ℕ→ℝ) (hf : ∀ j,0≤f j) (C : ℝ) (hC : 0≤C)
    (h : ∀ l, (∃ j<n,j/b=l) → ∑ j∈(range n).filter (fun j=>j/b=l),f j≤C) :
    ∑ j∈(range n).filter (fun j=>j/k=g),f j≤((k:ℝ)/b+2)*C := by
  let S := (range n).filter (fun j=>j/k=g)
  let B := S.image (fun j=>j/b)
  rw [←Finset.sum_fiberwise_of_maps_to (s:=S) (t:=B) (g:=fun j=>j/b)
    (fun j hj=>mem_image_of_mem _ hj) f]
  calc
    _ ≤ ∑ _l∈B,C := by
      apply sum_le_sum
      intro l hl
      obtain ⟨j,hj,hjl⟩ := mem_image.mp hl
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) (fun j _ _=>hf j)).trans ?_
      exact h l ⟨j,mem_range.mp (mem_filter.mp hj).1,hjl⟩
    _ = (B.card:ℝ)*C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (frame_fine_group_blocks n k b g hk hb) hC
end ChaosF.Proofs
