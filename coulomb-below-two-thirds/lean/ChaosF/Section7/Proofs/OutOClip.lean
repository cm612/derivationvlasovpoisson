module

public import ChaosF.Section7.Proofs.OutOProbe
public import ChaosF.Section7.Proofs.ArrExtGuard

/-! # Uniform lower bounds under the probe displacement -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory
open scoped ENNReal

abbrev out_o_H := Phase → (Fin 2 → Phase) → ℝ≥0∞

noncomputable def out_o_clip (N : ℕ) (a : ℝ≥0∞) :=
  (min (ENNReal.ofReal ((N:ℝ)^5)) a).toReal

theorem out_o_clip_eq (N : ℕ) (a : ℝ≥0∞) :
    ENNReal.ofReal (out_o_clip N a) = min (ENNReal.ofReal ((N:ℝ)^5)) a :=
  ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (min_le_left _ _) ENNReal.ofReal_lt_top))

noncomputable def out_o_floor (N : ℕ) (H : out_o_H) (z : Phase) (w : Fin 2 → Phase) :=
  out_o_clip N (⨅ ξ : {ξ : Pos // ‖ξ‖ ≤ 3},
    H z (Function.update w 1 ((w 1).1 + scRf N • ξ.val,(w 1).2)))

theorem out_o_floor_le (N : ℕ) (H : out_o_H) (z : Phase) (w : Fin 2 → Phase)
    (ξ : Pos) (hξ : ‖ξ‖ ≤ 3) :
    out_o_floor N H z w ≤ out_o_clip N (H z
      (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) := by
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ out_o_clip N _ from ENNReal.toReal_nonneg)).mp
  rw [out_o_floor,out_o_clip_eq,out_o_clip_eq]
  exact min_le_min le_rfl (iInf_le (fun η : {η : Pos // ‖η‖ ≤ 3} => H z (Function.update w 1 ((w 1).1 + scRf N • η.val,(w 1).2))) ⟨ξ,hξ⟩)

theorem out_o_le_floor (N : ℕ) (H : out_o_H) (z : Phase) (w : Fin 2 → Phase)
    (x : ℝ) (hx : x ≤ (N:ℝ)^5) (hh : ∀ ξ : Pos, ‖ξ‖ ≤ 3 →
      ENNReal.ofReal x ≤ H z (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) :
    x ≤ out_o_floor N H z w := by
  apply (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ out_o_floor N H z w from ENNReal.toReal_nonneg)).mp
  rw [out_o_floor,out_o_clip_eq]
  exact le_min (ENNReal.ofReal_le_ofReal hx) (le_iInf fun ξ => hh ξ.val ξ.property)

theorem out_o_floor_cap (N : ℕ) (H : out_o_H) (Z : Config N) (K : Finset (Fin N))
    (w : Fin 2 → Phase) : (∑ k ∈ K, out_o_floor N H (Z k) w) ≤ (N:ℝ)^6 := by
  calc
    _ ≤ ∑ _k ∈ K, (N:ℝ)^5 := by
      apply Finset.sum_le_sum
      intro k _
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (N:ℝ)^5)).mp
      rw [out_o_floor,out_o_clip_eq]
      exact min_le_left _ _
    _ = (K.card:ℝ)*N^5 := by simp
    _ ≤ (N:ℝ)*N^5 := by
      gcongr
      simpa using Finset.card_le_univ K
    _ = _ := by ring

end ChaosF.Proofs
