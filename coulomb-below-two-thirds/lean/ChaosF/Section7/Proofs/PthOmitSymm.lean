module

public import ChaosF.Section7.Proofs.PthOmitCover
public import ChaosF.Section7.Proofs.PthCompareSymm
public import ChaosF.Section7.Proofs.PthPropSymm

/-! # Symmetric exceptions on the two arrays -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (S : Finset (Fin N)) (P : Bool → Fin N → Fin N → Prop)

def pth_omit_both (i j : Fin N) : Prop := ∃ b, P b i j ∨ P b j i

theorem pth_omit_both_symm (i j : Fin N) (h : pth_omit_both P i j) : pth_omit_both P j i := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb.symm⟩

theorem pth_omit_both_count {B : ℝ} (h : ∀ b, pth_total S (P b) (fun _ _ => 1) ≤ B) :
    pth_total S (pth_omit_both P) (fun _ _ => 1) ≤ 4 * B := by
  have hs (b : Bool) : pth_total S (fun i j => P b j i) (fun _ _ => 1) =
      pth_total S (P b) (fun _ _ => 1) := by
    have he (R : Fin N → Fin N → Prop) :
        pth_total S R (fun _ _ => 1) = ∑ i ∈ S, ∑ j ∈ S, if j ≠ i ∧ R i j then (1:ℝ) else 0 := by
      unfold pth_total
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]
    rw [he,he,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [ne_comm]
  let R := fun b i j => P b i j ∨ P b j i
  refine (pth_omit_cover S _ _ Finset.univ R ?_ (fun _ _ => zero_le_one)).trans ?_
  · rintro i _ j _ _ ⟨b,hb⟩
    exact ⟨b,Finset.mem_univ _,hb⟩
  · calc
      _ ≤ ∑ _b : Bool, (B+B) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact (pth_total_union S (P b) (fun i j => P b j i) _ (fun _ _ _ _ _ _ => zero_le_one)).trans
          (add_le_add (h b) ((hs b).le.trans (h b)))
      _ = _ := by simp; ring

theorem pth_omit_kept_symm (F : Pred) (L : Restart N) (Z : ℝ → Config N) (K e : ℝ)
    (i j : Fin N) (h : Kept F L Z K e S (pth_omit_both P) i j) :
    Kept F L Z K e S (pth_omit_both P) j i := by
  exact ⟨fun h' => h.1 (pth_omit_both_symm P j i h'),
    (pth_compare_symm F L Z S K e i j ⟨not_false,h.2⟩).2⟩

end ChaosF.Proofs
