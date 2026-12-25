module
public import ChaosF.Section7.Proofs.OutOHatFiveEvent
public import ChaosF.Section7.Proofs.MatrixHeavyEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
theorem out_o_hat_five_heavy {N : ℕ} (F : Pred) (L : Restart N) (third : Bool)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (κ z B₀ : ℝ)
    {pad Cf cf Λ : ℝ} (hE : F.E.Good pad Cf cf) (htime : L.I.InTime F.E.T)
    (hN : 2≤N) (hL : L.Ok F Λ) (hO : L.Outer)
    (S₀ : Finset (Fin N)) (Λ₀ : ℝ)
    (hprices : L.I.Prices F.E false Λ₀ S₀ (shift Zh ξ))
    (hcap : ∀ i∈S₀,∑ l∈S₀.erase i,min 1 (L.I.Bker F.E false (rr L) (shift Zh ξ i) (shift Zh ξ l))≤Λ₀)
    (A : ℝ) (k : ℕ) (hA : 0<A) (hk : 1≤k)
    (hG : ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),
        w a*out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ)≤J)→
      ∑ a,w a*out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ)≤2*Real.exp 1*A+2*(k:ℝ)*5*J) :
    let Z := shift Zh ξ
    ∃ O : Finset (Fin N),(O.card:ℝ)≤(1+(⌈Λ₀⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k) ∧
      ∀ S⊆S₀\O,
        ∑ a∈Finset.univ.filter (fun a : Fin 5→Fin N=>
          (∀ q,a q∈S₀) ∧ a 0∈S ∧ a 1∈S ∧ a 2∈S ∧
          (a (if third then 2 else 0)≠a 3 ∧ 1<L.I.Bker F.E false (rr L) (Z (a (if third then 2 else 0))) (Z (a 3))) ∧
          (a 3≠a 4 ∧ L.I.pr F.E false (Z (a 3)) (Z (a 4))≤rr L)),
          out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ)≤(2*Real.exp 1+10)*A := by
  intro Z
  obtain ⟨_,hB₀,hBsym,_⟩ := out_o_mat_kernel F L false hE htime hN hL hO
  let B := fun i j=>i≠j ∧ 1<L.I.Bker F.E false (rr L) (Z i) (Z j)
  let P₀ := fun i j=>i≠j ∧ L.I.pr F.E false (Z i) (Z j) ≤ rr L
  have hsB (i j : Fin N) (h : B i j) : B j i := ⟨Ne.symm h.1,(hBsym _ _).symm ▸ h.2⟩
  have hsP (i j : Fin N) (h : P₀ i j) : P₀ j i := by
    have he : L.I.pr F.E false (Z i) (Z j)=L.I.pr F.E false (Z j) (Z i) := by
      unfold Step.pr
      simp only [norm_sub_rev]
    refine ⟨Ne.symm h.1,?_⟩
    change L.I.pr F.E false (Z j) (Z i) ≤ rr L
    rw [←he]
    exact h.2
  have hDB (i : Fin N) (hi : i∈S₀) : (S₀.filter (B i)).card≤⌈Λ₀⌉₊ :=
    matrix_heavy_degree S₀ (fun i j=>L.I.Bker F.E false (rr L) (Z i) (Z j)) (fun i j=>(hB₀ _ _).1) Λ₀ hcap i hi
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ' : 1 ≤ scLam N := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hh : 0<L.I.h := by
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hN L hL.level
    exact ht.trans_le hth
  have hrr : rr L ≤ dPlus L.I.h N := by
    unfold rr
    exact div_le_self (Real.rpow_nonneg (mul_nonneg hn.le hh.le) _) hτ'
  have hDP (i : Fin N) (hi : i∈S₀) : (S₀.filter (P₀ i)).card≤⌈Λ₀⌉₊ := by
    have hsub : S₀.filter (P₀ i) ⊆ (S₀.erase i).filter (fun j=>L.I.near F.E false (Z i) (Z j)) := by
      intro j hj
      obtain ⟨hj,hij,hpr⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij.symm,hj⟩,hpr.trans hrr⟩
    exact (Finset.card_le_card hsub).trans (by
      exact_mod_cast (hprices.degree i hi).trans (Nat.le_ceil Λ₀))
  let U := fun a : Fin 5→Fin N=>out_o_hat_five_actual F L third χ κ z B₀ a (Zh,ξ)
  have hq : 0<charge N := by unfold charge; positivity
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hnear := out_o_mat_near_nonneg F L false
  have hΘ (z w : Phase) : 0≤matrixTheta F N (L.I.a) z w := by
    have hR : 0≤scRf N := Real.rpow_nonneg hn.le _
    unfold matrixTheta coarseB
    exact le_min zero_le_one (mul_nonneg (mul_nonneg hq.le hτ.le) (integral_nonneg fun _=>by positivity))
  have hU (a : Fin 5→Fin N) : 0≤U a := by
    unfold U out_o_hat_five_actual hatMatrixProbeTuple
    split_ifs with ht
    · apply mul_nonneg (div_nonneg hq.le (sq_nonneg _))
      unfold out_o_mat_five_aux matrixFiveWeight
      split_ifs <;> first | exact mul_nonneg (mul_nonneg (hΘ _ _) (hB₀ _ _).1) (hnear _ _) | exact (show (0:ℝ)≤0 from le_rfl)
    · exact le_rfl
  have hdp : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
  have hlog : 0<logScale N := zero_lt_one.trans_le (prc_logScale_ge_one hN)
  have hDB' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (B i) (fun a=>Classical.propDecidable (B i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDB i hi
  have hDP' (i : Fin N) (hi : i∈S₀) : (@Finset.filter _ (P₀ i) (fun a=>Classical.propDecidable (P₀ i a)) S₀).card≤⌈Λ₀⌉₊ := by
    rw [Finset.filter_congr_decidable]
    exact hDP i hi
  obtain ⟨O,hO,hMass⟩ := matrix_heavy_trim S₀ B P₀ hsB hsP ⌈Λ₀⌉₊ ⌈Λ₀⌉₊ hDB' hDP' third U hU A k hA
    (by exact_mod_cast (show 0<k by omega)) hG
  refine ⟨O,hO.trans_eq ?_,?_⟩
  · ring
  · simpa only [B,P₀,U] using hMass

end ChaosF.Proofs
