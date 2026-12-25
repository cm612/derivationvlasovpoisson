module

public import ChaosF.Section7.Proofs.PthThirdCount
public import ChaosF.Section7.Proofs.PthMultBoth

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Set Classical

/-- Bound the fine-visit cost of both orientations of the third-label drop set. -/
theorem pth_third_drop_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (κ z : ℝ) (b : Bool)
    (C : Finset Pos) (hz : 0 < z)
    (hm : ∀ i ∈ S, ∀ a, ‖(Z (L.I.from' a) i).1 - (Z (L.I.from' b) i).1‖ ≤ logScale N ^ 3 * L.I.h / 2)
    (R : Finset (ℝ × ℝ)) (Λ : ℝ)
    (hv : ∀ x, ((pth_third_edges F L Z U S κ b z (pth_third_in F L Z S b x R)).card : ℝ) ≤
      pth_third_mass L z Λ) :
    pth_total S (pth_third_drop F L Z S C R)
      (Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')) ≤
      (2 * (C.card : ℝ) * (8 * logScale N) * Λ) *
        (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N) * (charge N / z) := by
  let f := Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')
  let Q := pth_third_adj F L Z S C R
  let P := fun x => pth_third_in F L Z S b x R
  let D := pth_third_mass L z Λ * (charge N / z)
  have hq : 0 ≤ charge N / z := div_nonneg (by unfold charge; positivity) hz.le
  have hf (i j : Fin N) : 0 ≤ f i j := by
    unfold f Uw
    split
    · exact hq
    · exact le_rfl
  have hcover : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j → ∃ x ∈ C, P x i j := by
    intro i _ j _ _ hq
    obtain ⟨k, hk, ⟨a, x, hx, hnear⟩, hhit⟩ := hq
    refine ⟨x, hx, k, hk, ?_, hhit b⟩
    have hkS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hmove := hm k hkS a
    have htri := norm_sub_le ((Z (L.I.from' b) k).1 - (Z (L.I.from' a) k).1)
      (x - (Z (L.I.from' a) k).1)
    rw [sub_sub_sub_cancel_right] at htri
    rw [norm_sub_rev ((Z (L.I.from' a) k).1) ((Z (L.I.from' b) k).1)] at hmove
    rw [norm_sub_rev ((Z (L.I.from' a) k).1) x] at hnear
    exact htri.trans (by linarith)
  have hcount (x : Pos) : pth_total S (P x) f ≤ D := by
    change pth_total S (P x) (fun i j =>
      if pth_third_fine F L Z U κ b z i j then charge N / z else 0) ≤ D
    rw [pth_third_flat, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hv x) hq
  have hsum : pth_total S Q f ≤ (C.card : ℝ) * D := by
    calc
      _ ≤ ∑ x ∈ C, pth_total S (P x) f := pth_omit_cover S Q f C P hcover hf
      _ ≤ ∑ _x ∈ C, D := Finset.sum_le_sum fun x _ => hcount x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsymm : (fun i j => f j i) = f := funext fun i => funext fun j =>
    pth_large_uw_symm F L Z U κ z b (Icc L.I.b L.T') j i
  refine (pth_total_union S Q (fun i j => Q j i) f (fun i _ j _ _ _ => hf i j)).trans ?_
  rw [pth_mult_reverse S Q f, hsymm]
  calc
    _ ≤ (C.card : ℝ) * D + (C.card : ℝ) * D := add_le_add hsum hsum
    _ = _ := by unfold D pth_third_mass; ring

end ChaosF.Proofs
