module

public import ChaosF.Section7.Proofs.PthThirdContact
public import ChaosF.Section7.Proofs.PthCompareSum

/-! # Distinct pairs whose third label lies in a prescribed ball -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
variable (S : Finset (Fin N)) (κ : ℝ) (b : Bool) (z : ℝ)

def pth_third_fine (i j : Fin N) :=
  Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j

noncomputable def pth_third_edges (Q : Fin N → Fin N → Prop) :=
  (S ×ˢ S).filter fun e => Q e.1 e.2 ∧ pth_third_fine F L Z U κ b z e.1 e.2

theorem pth_third_flat (Q : Fin N → Fin N → Prop) (f : Fin N → Fin N → ℝ) :
    pth_total S Q (fun i j => if pth_third_fine F L Z U κ b z i j then f i j else 0) =
      ∑ e ∈ pth_third_edges F L Z U S κ b z Q, f e.1 e.2 := by
  rw [pth_third_edges, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.filter_ne' S i, Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : pth_third_fine F L Z U κ b z i j
  · simp [h, Ne.symm h.1]
  · simp [h]

def pth_third_in (x : Pos) (R : Finset (ℝ × ℝ)) (i j : Fin N) :=
  ∃ k ∈ (S.erase i).erase j, ‖(Z (L.I.from' b) k).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧
    ∃ p ∈ R, pth_third_hit F L Z b p i k

noncomputable def pth_third_mass (Λ : ℝ) :=
  8 * logScale N * (Λ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N))

theorem pth_third_count (hz : z ∈ Icc (F.E.ε N) (scRho N)) (Λ : ℝ) (hl : 0 ≤ Λ)
    (hh : 0 ≤ L.I.h) (h : Tubes F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ S)
    (R : Finset (ℝ × ℝ)) (hr : (R.card : ℝ) ≤ 8 * logScale N)
    (hs : ∀ p ∈ R, pth_third_shell N p) (x : Pos) :
    ((pth_third_edges F L Z U S κ b z (pth_third_in F L Z S b x R)).card : ℝ) ≤
      pth_third_mass L z Λ := by
  let A (p : ℝ × ℝ) := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
    pth_third_fine F L Z U κ b z e.1 e.2 ∧ ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧
      ‖(Z (L.I.from' b) k).1 - x‖ ≤ logScale N ^ 3 * L.I.h ∧ pth_third_hit F L Z b p e.1 k
  let B := Λ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N)
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp : 0 ≤ powScale 20000 N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0 ≤ B := by unfold B; positivity
  have hA (p) (hpr : p ∈ R) : ((A p).card : ℝ) ≤ B := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs p hpr
    refine le_trans (h.sparse z hz x p.1 p.2 h₁ h₂ h₃ h₄) ?_
    unfold B
    gcongr
  have hsub : pth_third_edges F L Z U S κ b z (pth_third_in F L Z S b x R) ⊆ R.biUnion A := by
    intro e he
    obtain ⟨hij,⟨k,hk,hx,p,hpr,hp⟩,hf⟩ := Finset.mem_filter.mp he
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    obtain ⟨hkj,hki,hkS⟩ := (Finset.mem_erase.mp hk).imp_right Finset.mem_erase.mp
    exact Finset.mem_biUnion.mpr ⟨p,hpr,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi,hj,hf,k,hkS,hki,hkj,hx,hp⟩⟩
  calc
    _ ≤ ((R.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ R, ((A p).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := R) (t := A))
    _ ≤ ∑ _p ∈ R, B := Finset.sum_le_sum hA
    _ = R.card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr hB

end ChaosF.Proofs
