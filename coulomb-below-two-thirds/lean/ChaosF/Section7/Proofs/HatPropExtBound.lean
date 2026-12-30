module

public import ChaosF.Section7.Proofs.ArrExtPoint
public import ChaosF.Section7.Proofs.ArrExtBound
public import ChaosF.Section7.Proofs.HatPropExtPairs
public import ChaosF.Section7.Proofs.HatPropExtFixed

/-! # Conditional bounds summed over the separated triples -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ : ℝ → ℝ) (Z : Config N) (Y : Fin N → Fin N → ℝ → Pos)

noncomputable def w2_hat_ext_part_sum (S : Finset (Fin N)) (κ z : ℝ)
    (c : arr_ExtColour N) (D : Finset (Fin N)) :=
  arr_ext_part (S \ (D ∪ (arr_ext_J c ∪ arr_ext_K c))) (arr_ext_K c \ D)
    (Ww F L b Z Y κ z (Icc L.I.b L.T')) (arr_ext_part_cost F L b χ Z (arr_ext_J c))

theorem w2_hat_ext_part_eq (S : Finset (Fin N)) (κ z : ℝ)
    (c : arr_ExtColour N) (D : Finset (Fin N)) (i j k : Fin N)
    (hik : i ≠ k) (hjk : j ≠ k) (hm : arr_ext_match i j k c)
    (hi : i ∈ S) (hj : j ∈ S) (h₁ : i ∉ D) (h₂ : j ∉ D) (h₃ : k ∉ D) :
    w2_hat_ext_part_sum F L b χ Z Y S κ z c D i j k =
      Ww F L b Z Y κ z (Icc L.I.b L.T') i j *
        arr_ext_part_cost F L b χ Z (arr_ext_J c) i j k := by
  obtain ⟨h₄,h₅,h₆,_⟩ := arr_ext_match_mem hik hjk hm
  exact ite_eq_left ⟨Finset.mem_sdiff.mpr ⟨hi,fun h => (Finset.mem_union.mp h).elim h₁ h₄⟩,
    Finset.mem_sdiff.mpr ⟨hj,fun h => (Finset.mem_union.mp h).elim h₂ h₅⟩,
    Finset.mem_sdiff.mpr ⟨h₆,h₃⟩⟩

theorem w2_hat_ext_W_nn (κ z : ℝ) (i j : Fin N) :
    0 ≤ Ww F L b Z Y κ z (Icc L.I.b L.T') i j := by
  unfold Ww
  split
  · exact div_nonneg (by unfold charge; positivity) (sq_nonneg _)
  · exact le_rfl

theorem w2_hat_ext_bound {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (S : Finset (Fin N)) (κ z A C X : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (S' : Finset (Fin N)) (hS : S ⊆ S') (hco : F.Coarse (L.I.from' b) Z 20 A S')
    (hAdj : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z Y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp (L.I.from' b) Z 20 i ∧ i ∈ F.ccomp (L.I.from' b) Z 20 j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, arr_rep_speed F L b (n:=0) (4*logScale N^2)
      (fun d => Z (![i,j] d)))
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : ∃ B, L.Ok F B) (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hA : 0 < A) (hC : 0 < C) (hX : 0 < X)
    (c : arr_ExtColour N) (D : Finset (Fin N))
    (hg : ∀ i j k, 0 ≤ arr_ext_part_cost F L b χ Z (arr_ext_J c) i j k)
    (hc : w2_hat_ExtFixed F L b χ κ C X (arr_ext_J c) (arr_ext_K c) Z Y D) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j,
      w2_hat_ext_part_sum F L b χ Z Y S κ z c D i j k) ≤
        (1+C*X*(2*(A+1))) * (N*scTau N^3*L.sq) := by
  obtain ⟨g,ht,hg',hle⟩ := hc
  let V := S \ (D ∪ (arr_ext_J c ∪ arr_ext_K c))
  have hv : V ⊆ S := Finset.sdiff_subset
  have havoid (i) (hi : i ∈ V) : i ∉ D ∧ i ∉ arr_ext_J c ∪ arr_ext_K c :=
    ⟨fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hx),
      fun hx => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ hx)⟩
  refine le_trans ?_ (w2_hat_ext_pairs F L b Z Y S κ z A C X hz S' hS hco hAdj hspd h ho hκ hρ hA hC hX
    _ _ g ht hg' V hv havoid)
  exact arr_ext_reduce S V (arr_ext_K c \ D) hv _ _ (w2_hat_ext_W_nn F L b Z Y κ z)
    hg _ (fun i j => hle (fun d => Z (![i,j] d)))

end ChaosF.Proofs
