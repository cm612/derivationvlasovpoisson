module

public import ChaosF.Section7.Proofs.PthCompareTerms
public import ChaosF.Section7.Proofs.PthCompareParts
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section7.Proofs.PthSuffixError
public import ChaosF.Section6.Proofs.PriceSelected

/-! # Nonnegativity of the suffix comparison costs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_compare_positive {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (h : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hZ : F.E.Solution Z) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T'))
    (κ : ℝ) (b : Bool) (z : ℝ) (i j : Fin N) :
    0 ≤ pth_x_omit_suf F L Z U S b z i j ∧ 0 ≤ pth_x_omit_step F L Z S b z i j ∧
      0 ≤ pth_x_prop F L Z S b z i j ∧ 0 ≤ pth_x_err F L Z U S b z i j ∧
      0 ≤ pth_direct_sup F L Z U b κ z i j ∧ 0 ≤ dvv F L Z i := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := (h b).two; omega)
  have hℓ : 0 ≤ L.ℓ := by
    rcases ho.level with hlev | hlev <;> rw [hlev.2.2.1] <;> exact Real.rpow_nonneg hn.le _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hh₁ : 0 ≤ sch1 N := Real.rpow_nonneg hn.le _
  have hd (k : Fin N) : 0 ≤ dvv F L Z k :=
    (norm_nonneg _).trans (step_dvv_ge F L Z pad Cf cf (h b).env hZ
      ((h b).ok.start.trans ho.start) ho.order (ho.suffix.trans (ho.stop.trans (h b).ok.stop))
        k false L.I.b ⟨ho.order, le_rfl⟩)
  have he (k : Fin N) : 0 ≤ err F L Z U k :=
    pth_suffix_error_nonneg F L Z U P Bs T pad Cf cf Λ (h b).two h ho hU k
  have hw (J : Set ℝ) (k l : Fin N) : 0 ≤ Tw F L b (Z (L.I.from' b)) J k l :=
    le_min zero_le_one (matching_Bw_nonneg F (L.I.from' b) (Z (L.I.from' b)) J k l)
  have hparts (k l : Fin N) :=
    (pth_compare_parts F L Z U Sᶜ b k l ho.order ho.suffix).2.2.2
  refine ⟨?_, ?_, ?_, ?_, (pth_compare_direct F L Z U b κ z i j ho.order hZ).1, hd i⟩
  · exact mul_nonneg hℓ (add_nonneg (hparts i j).2.2 (hparts j i).2.2)
  · exact mul_nonneg hℓ (add_nonneg (add_nonneg (add_nonneg (hparts i j).1
      (hparts j i).1) (hparts i j).2.1) (hparts j i).2.1)
  · exact mul_nonneg (div_nonneg (mul_nonneg hℓ hh₁) hτ)
      (Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg (hw _ i k) (add_nonneg (hd i) (hd k)))
        (mul_nonneg (hw _ j k) (add_nonneg (hd j) (hd k))))
  · exact mul_nonneg (div_nonneg (sq_nonneg _) hτ)
      (Finset.sum_nonneg fun k _ => add_nonneg (mul_nonneg (hw _ i k) (add_nonneg (he i) (he k)))
        (mul_nonneg (hw _ j k) (add_nonneg (he j) (he k))))

end ChaosF.Proofs
