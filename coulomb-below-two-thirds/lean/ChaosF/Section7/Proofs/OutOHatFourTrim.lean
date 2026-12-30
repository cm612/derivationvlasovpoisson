module
public import ChaosF.Section7.Proofs.OutOHatFourIndex
public import ChaosF.Section7.Proofs.MatrixFourTrim

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem out_o_hat_four_trim {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (hN : 2≤N) {Λ : ℝ} (hL : L.Ok F Λ)
    (S₀ : Finset (Fin N)) (Λ₀ : ℝ) (hprices : L.I.Prices F.E false Λ₀ S₀ Z)
    (U : (Fin 4→Fin N)→ℝ) (hU : ∀ a,0≤U a) (A : ℝ) (k : ℕ) (hA : 0<A) (hk : 1≤k)
    (hG : ∀ w : (Fin 4→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a≤J)→
      ∑ a,w a*U a≤2*Real.exp 1*A+2*(k:ℝ)*4*J) :
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))*(4*(2*Real.exp 1+8)*k) ∧
      ∀ S⊆S₀\O,
      ∑ a∈Finset.univ.filter (fun a : Fin 4→Fin N=>
        (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
        (a 0≠a 3 ∧ L.I.pr F.E false (Z (a 0)) (Z (a 3)) ≤ rr L)), U a≤(2*Real.exp 1+8)*A := by
  let P₀ := fun i j=>i≠j ∧ L.I.pr F.E false (Z i) (Z j) ≤ rr L
  have hsP (i j : Fin N) (h : P₀ i j) : P₀ j i := by
    have he : L.I.pr F.E false (Z i) (Z j)=L.I.pr F.E false (Z j) (Z i) := by
      unfold Step.pr
      simp only [norm_sub_rev]
    refine ⟨Ne.symm h.1,?_⟩
    change L.I.pr F.E false (Z j) (Z i)≤rr L
    rw [←he]
    exact h.2
  have hDP (i : Fin N) (hi : i∈S₀) : (S₀.filter (P₀ i)).card≤⌈Λ₀⌉₊ := by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hrr : rr L ≤ dPlus L.I.h N := by
      unfold rr
      apply div_le_self (Real.rpow_nonneg (mul_nonneg (by positivity : 0 ≤ (N:ℝ)) (by
        obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
        exact (ht.trans_le hth).le)) _)
      exact Real.one_le_rpow hN1 (by norm_num [scLam,powScale,eta])
    have hsub : S₀.filter (P₀ i) ⊆ (S₀.erase i).filter (fun j=>L.I.near F.E false (Z i) (Z j)) := by
      intro j hj
      obtain ⟨hj, hne, hpr⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm,hj⟩,hpr.trans hrr⟩
    have hb : (((S₀.erase i).filter (fun j=>L.I.near F.E false (Z i) (Z j))).card:ℝ) ≤
        (⌈Λ₀⌉₊:ℝ) := (hprices.degree i hi).trans (Nat.le_ceil Λ₀)
    exact (Finset.card_le_card hsub).trans (by exact_mod_cast hb)
  have hDP' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (P₀ i) (fun a=>Classical.propDecidable (P₀ i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDP i hi
  obtain ⟨O,hO,hMass⟩ := matrix_four_trim S₀ P₀ hsP ⌈Λ₀⌉₊ hDP' U hU A k hA
    (by exact_mod_cast (show 0<k by omega)) hG
  refine ⟨O,hO.trans_eq ?_,?_⟩
  · ring
  · simpa only [P₀] using hMass

end ChaosF.Proofs
