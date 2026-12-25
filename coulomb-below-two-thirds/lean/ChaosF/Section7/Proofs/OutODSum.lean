module

public import ChaosF.Section7.Proofs.OutODBound
public import ChaosF.Section7.Proofs.OutODEvent
public import ChaosF.Section7.Proofs.ArrRepeatFirst
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # Direct-pair sums split at the matrix threshold -/

@[expose] public section
namespace ChaosF.Proofs

open Set S6 S7 Classical

private theorem out_o_dsplit_row {ι : Type*} [DecidableEq ι] (P Q : Finset ι) (hPQ : P ⊆ Q)
    (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i) {d A : ℝ} (hd : 0 < d)
    (hA : ∑ k ∈ Q, min 1 (X k / d) ≤ A) :
    ∑ k ∈ P, X k ≤ A*d + ∑ k ∈ P.filter (fun k => d ≤ X k), X k := by
  have hcap : ∑ k ∈ P, min 1 (X k / d) ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun k _ _ =>
      le_min zero_le_one (div_nonneg (hX k) hd.le))).trans hA
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ k ∈ P, (min 1 (X k / d) * d + if d ≤ X k then X k else 0) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : d ≤ X k
      · rw [if_pos hk]
        exact le_add_of_nonneg_left (mul_nonneg (le_min zero_le_one (div_nonneg (hX k) hd.le)) hd.le)
      · rw [if_neg hk, add_zero, min_eq_right ((div_le_one hd).mpr (le_of_not_ge hk))]
        rw [div_mul_cancel₀ _ hd.ne']
    _ = (∑ k ∈ P, min 1 (X k / d))*d + ∑ k ∈ P, if d ≤ X k then X k else 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcap hd.le) le_rfl

theorem out_o_dsplit {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (S : Finset (Fin N)) (κ z A : ℝ) (hτ : 0 < scTau N)
    (hA : ∀ i ∈ S, ∑ k ∈ S.erase i,
      min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ A)
    (hp : ∀ i j, 0 ≤ out_o_direct F L b Z i j) :
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j *
        ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k) ≤
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j) *
        (A*scTau N^2) +
    (∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j *
        ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => scTau N^2 ≤ Tw F L b Z (Icc F.α F.θ) i k), Tw F L b Z (Icc F.α F.θ) i k) := by
  let J (i : Fin N) := S.erase i
  let W (i j : Fin N) := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j
  let X := Tw F L b Z (Icc F.α F.θ)
  let H (i j : Fin N) := ((S.erase i).erase j).filter (fun k => scTau N^2 ≤ X i k)
  have hX (i k : Fin N) : 0 ≤ X i k :=
    le_min zero_le_one (coarseB_nonneg F N (L.I.from' b) (Z i) (Z k))
  have hW (i j : Fin N) : 0 ≤ W i j := by
    apply mul_nonneg _ (hp i j)
    unfold Ww
    split
    · unfold charge
      positivity
    · exact le_rfl
  change (∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ (S.erase i).erase j, X i k) ≤
    (∑ i ∈ S, ∑ j ∈ J i, W i j) * (A*scTau N^2) +
      ∑ i ∈ S, ∑ j ∈ J i, W i j * ∑ k ∈ H i j, X i k
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ J i, W i j * (A*scTau N^2 + ∑ k ∈ H i j, X i k) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (out_o_dsplit_row _ _ (Finset.erase_subset _ _) (X i) (hX i) (pow_pos hτ _) (hA i hi))
          (hW i j)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]

theorem out_o_dsum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S => L.Outer → ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * out_o_direct F L b Z i j *
          ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc F.α F.θ) i k ≤ Λ * scTau L.nn ^ 2 := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨m,hsc⟩ := arr_probe_scales Cf κ (by linarith) Bs
  have hd := arr_tube_data P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hb := arr_light_rows P Bs T pad Cf cf (a+1+1) (by linarith)
  have hp := out_o_done_event P hP Bs T pad Cf cf κ (a+1+1) (by linarith) (by linarith)
  have ht := out_o_dthree_event P hP Bs T pad Cf cf κ (a+1+1) (by linarith) (by linarith)
  refine arr_raise (arr_collect (a:=a) (arr_collect hd hb) (arr_collect hp ht))
    14 4 0 (n+m) (by norm_num) ?_
  intro N hN F L b Z Λ A B c S₀ S h ho _ hA _ hpoly hdata houter z hz
  obtain ⟨⟨U,hU,_,_,⟨R,hR,_,_,hr⟩,V,hV,_,_,hv⟩,Y,hY,_,_,
    ⟨C,hC,_,_,hc⟩,K,hK,_,_,D,hD,X,hX,hx⟩ := hdata
  have hw := hwin N (by omega) F _ h
  have hρ := (hsc N (by omega) h.two).2.2.1
  have ht' : 0 < scTau N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by have := h.two; omega) : (0:ℝ) < N) _
  have hbn (i j : Fin N) : 0 ≤ out_o_direct F L b Z i j := by
    have hrr : 0 ≤ rr L := by
      have hh : 0 ≤ L.I.h := (show 0 ≤ charge N from by unfold charge; positivity).trans
        (arr_ext_scales L h.two ho).1
      unfold rr dPlus scLam powScale
      positivity
    exact div_nonneg (by unfold charge; positivity)
      (mul_nonneg (hrr.trans (le_max_left _ _)) (norm_nonneg _))
  have hrad := out_o_radius hw ho houter hr
  have h₁ := out_o_dlight F L b Z S κ z R C hz hw.short hr h ho
    (by linarith) hρ hrad hc
  have h₂ := out_o_dheavy F L b Z S κ z R V D (X*scTau N^2) hz ht' hr hv hrad hx
  refine (out_o_dsplit F L b Z S κ z V ht' hv hbn).trans
    ((add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hV.1.le (sq_nonneg _))) h₂).trans ?_)
  rw [pow_zero,mul_one] at hpoly
  exact (arr_direct_scale ⟨hR.1,hR.2.trans hU.2⟩ ⟨hV.1,hV.2.trans hU.2⟩
    ⟨hC.1,hC.2.trans hY.2⟩ ⟨hD.1,hD.2.trans (hK.2.trans hY.2)⟩
    ⟨hX.1,hX.2.trans (hK.2.trans hY.2)⟩).trans
      (mul_le_mul_of_nonneg_right hpoly (sq_nonneg _))

end ChaosF.Proofs
