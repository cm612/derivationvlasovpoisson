module
public import ChaosF.Section7.Proofs.PthRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 Classical
set_option backward.isDefEq.respectTransparency false

/-- A multiplier-changing third edge consumes a fixed amount of the
coarse capped row. This applies to arbitrary sources, not just
other surviving receivers. -/
theorem cur_shift_mult_edge_bound {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (i k : Fin N) :
    (if 1≤gz 2 N*F.Lrow s Z i k then (1:ℝ) else 0)≤
      1000*(F.bplus s Z i k+F.crow s Z i k+F.drow s Z i k) := by
  have hN : 0<N := by have := hF.two; omega
  have hN₁ : 1≤N := by omega
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hz₂ := guard_gz_pos N hN 2
  have hz₃ := guard_gz_pos N hN 3
  have hz₄ := guard_gz_pos N hN 4
  have hz₁₆ := guard_gz_pos N hN 16
  let J := Icc F.α F.θ
  let B := F.Bw s Z J i k
  let C := F.Cw s Z J i k
  have hB : 0≤B := guard_B_nonneg s Z J i k hR hτ
  have hC : 0≤C := guard_C_nonneg s Z J i k hR hτ
  have hb : 0≤gz 4 N*B := mul_nonneg hz₄.le hB
  have hd : 0≤gz 3 N*C/scRf N := div_nonneg (mul_nonneg hz₃.le hC) hR.le
  have hc : 0≤F.crow s Z i k := by
    unfold Pred.crow
    exact le_min zero_le_one (mul_nonneg hz₁₆.le (by positivity))
  have hshift : shift Z (fun _=>(0:Pos))=Z := by funext k; unfold shift; rw [smul_zero,sub_zero]
  have hL : F.Lrow s Z i k≤1000*B+1000/scRf N*C := by
    simpa only [hshift,B,C,J] using guard_Lrow_bound s Z (fun _=>(0 : Pos)) P Bs T pad Cf cf hF hP hexp
      (fun _=>by simp) i k hR hτ hf hy hu
  have hL0 := pth_Lrow_nonneg s Z hP hF.ok.order hR hτ i k
  have hzL : gz 2 N*F.Lrow s Z i k≤gz 3 N*F.Lrow s Z i k :=
    mul_le_mul_of_nonneg_right (guard_gz_ge N hN₁ (by norm_num : (2:ℝ)≤3)) hL0
  have hzB : gz 3 N*B≤gz 4 N*B := mul_le_mul_of_nonneg_right (guard_gz_ge N hN₁ (by norm_num : (3:ℝ)≤4)) hB
  have ht := mul_le_mul_of_nonneg_left hL hz₃.le
  have hsum : gz 2 N*F.Lrow s Z i k≤1000*(gz 4 N*B+gz 3 N*C/scRf N) := by
    calc
      _ ≤ gz 3 N*(1000*B+1000/scRf N*C) := hzL.trans ht
      _ = 1000*(gz 3 N*B+gz 3 N*C/scRf N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hzB le_rfl) (by norm_num)
  have hcap : min 1 (gz 2 N*F.Lrow s Z i k)≤1000*(min 1 (gz 4 N*B)+min 1 (gz 3 N*C/scRf N)) := by
    by_cases h₁ : gz 4 N*B≤1
    · rw [min_eq_right h₁]
      by_cases h₂ : gz 3 N*C/scRf N≤1
      · rw [min_eq_right h₂]; exact (min_le_right _ _).trans hsum
      · rw [min_eq_left (le_of_not_ge h₂)]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left (le_of_not_ge h₁)]; exact (min_le_left _ _).trans (by linarith [le_min zero_le_one hd])
  have hind : (if 1≤gz 2 N*F.Lrow s Z i k then (1:ℝ) else 0)≤min 1 (gz 2 N*F.Lrow s Z i k) := by
    split_ifs with h
    · rw [min_eq_left h]
    · exact le_min zero_le_one (mul_nonneg hz₂.le hL0)
  refine hind.trans (hcap.trans ?_)
  change 1000*(F.bplus s Z i k+F.drow s Z i k)≤_
  linarith

theorem cur_shift_mult_rows {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf A Λ : ℝ) (hF : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (S : Finset (Fin N)) (hS : F.Coarse s Z A Λ S) :
    (∀ i∈S,(∑ k∈Finset.univ.erase i,if 1≤gz 2 N*F.Lrow s Z i k then (1:ℝ) else 0)≤1000*Λ) ∧
    ∀ k,(∑ i∈S.erase k,if 1≤gz 2 N*F.Lrow s Z i k then (1:ℝ) else 0)≤1000*Λ := by
  refine ⟨?_,?_⟩
  · intro i hi
    calc
      _ ≤ ∑ k∈Finset.univ.erase i,1000*(F.bplus s Z i k+F.crow s Z i k+F.drow s Z i k) :=
        Finset.sum_le_sum fun k _=>cur_shift_mult_edge_bound s Z P Bs T pad Cf cf hF hP hexp hf hy hu i k
      _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS.rows i hi) (by norm_num)
  · intro k
    calc
      _ ≤ ∑ i∈S.erase k,1000*(F.bplus s Z i k+F.crow s Z i k+F.drow s Z i k) :=
        Finset.sum_le_sum fun i _=>cur_shift_mult_edge_bound s Z P Bs T pad Cf cf hF hP hexp hf hy hu i k
      _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS.cols k) (by norm_num)

/-- If the multiplier is not one, at least one of the two
orientations has a third label with a bad row. -/
theorem cur_shift_mult_bad {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (i j : Fin N)
    (hm : F.mult s Z i j≠1) :
    ∃ k∈(Finset.univ.erase i).erase j,1≤gz 2 N*F.Lrow s Z i k ∨ 1≤gz 2 N*F.Lrow s Z j k := by
  by_contra! H
  apply hm
  unfold Pred.mult
  apply Finset.prod_eq_one
  intro k hk
  obtain ⟨hi,hj⟩ := H k hk
  rw [hP.χ.inner _ hi.le,hP.χ.inner _ hj.le,one_mul]

end ChaosF.Proofs
