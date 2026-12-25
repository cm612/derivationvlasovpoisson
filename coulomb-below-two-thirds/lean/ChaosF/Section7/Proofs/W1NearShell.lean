module
public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section7.Proofs.W1NearVisit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- Upper-radius discretization is performed on the fine predicate,
not on W itself. Its weight changes by at most four. -/
theorem w1_near_shell_sum {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (κ : ℝ) (hκ : 0≤κ) (y : Fin N→Fin N→ℝ→Pos) (z z' : ℝ) (hz : 0<z)
    (J : Set ℝ) (hzz : z≤z') (hz'z : z'≤2*z) (S : Finset (Fin N))
    (X : Fin N→Fin N→ℝ) (hX : ∀ i j,0≤X i j) :
    ∑ i∈S,∑ j∈S.erase i,Ww F L back Z y κ z J i j*X i j≤
      4*(charge N/z'^2)*(∑ i∈S,∑ j∈S.erase i,if Fine F L back Z y κ z' J i j then X i j else 0) := by
  have hz' := hz.trans_le hzz
  have hq : 0≤charge N := by unfold charge; positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _=>?_ 
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _=>?_
  by_cases h : Fine F L back Z y κ z J i j
  · have h' : Fine F L back Z y κ z' J i j := by
      obtain ⟨hne,hspd,t,ht,hr⟩ := h
      exact ⟨hne,hspd,t,ht,hr.trans (mul_le_mul_of_nonneg_left hzz hκ)⟩
    rw [if_pos h',Ww,if_pos h]
    apply mul_le_mul_of_nonneg_right _ (hX i j)
    calc
      _ ≤ charge N/(z'/2)^2 := by
        apply div_le_div_of_nonneg_left hq (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by field_simp; ring
  · rw [Ww,if_neg h,zero_mul]
    split_ifs
    · exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hq (sq_nonneg _))) (hX i j)
    · simp

end ChaosF.Proofs
