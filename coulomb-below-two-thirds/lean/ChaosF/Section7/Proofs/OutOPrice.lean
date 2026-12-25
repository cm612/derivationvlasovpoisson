module

public import ChaosF.Section7.Proofs.ArrExtGuard

/-! # Passing to the receiver terms of a conditional price -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

theorem out_o_price_min {N : ℕ} {F : Pred} {L : Restart N} {b : Bool}
    {J : Finset (Fin N)} {g : Config N → (Fin 2 → Phase) → ℝ} {M : ℝ}
    (h : arr_ExtPrice F L b J g M) :
    arr_ExtPrice F L b J (fun X w => min ((N:ℝ)^6) (g X w)) M := by
  obtain ⟨hm,hg,hd,hs,ht⟩ := h
  refine ⟨hm,measurable_const.min hg,?_,?_,?_⟩
  · intro X Y he
    simp only [hd X Y he]
  · intro X w ξ
    simp only [hs]
  intro X
  exact le_trans (mul_le_mul_of_nonneg_left
    (lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))) bot_le) (ht X)

theorem out_o_cost_le {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (A : Phase → ℝ) (z : Phase) (w : Fin 2 → Phase) :
    arr_rep_tw F L b (w 0) z * (A (w 0) + A z) ≤ arr_ext_cost F L b A z w := by
  rw [arr_ext_tw_symm]
  apply mul_le_mul_of_nonneg_left _ (arr_ext_tw_nn ..)
  have hs : 0 ≤ L.sq := Real.sqrt_nonneg _
  exact (le_add_of_nonneg_right (mul_nonneg hs (add_nonneg zero_le_one (arr_ext_V_nn ..)))).trans
    (le_add_of_nonneg_right (mul_nonneg hs (add_nonneg (arr_ext_V_nn ..) (arr_ext_V_nn ..))))

theorem out_o_price_cap {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (K : Finset (Fin N)) (A : Phase → ℝ)
    (h : ∀ x, 0 ≤ A x ∧ A x ≤ (N:ℝ)^3) (w : Fin 2 → Phase) :
    (∑ k ∈ K, arr_rep_tw F L b (w 0) (Z k) * (A (w 0) + A (Z k))) ≤ (N:ℝ)^6 := by
  have hn' : (2:ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ ∑ _k ∈ K, ((N:ℝ)^3 + N^3) := by
      exact Finset.sum_le_sum fun k _ =>
        (mul_le_of_le_one_left (add_nonneg (h _).1 (h _).1) (min_le_left _ _)).trans
          (add_le_add (h _).2 (h _).2)
    _ = K.card*((N:ℝ)^3 + N^3) := by simp; ring
    _ ≤ (N:ℝ)*((N:ℝ)^3 + N^3) := by
      gcongr
      simpa using Finset.card_le_univ K
    _ = 2*(N:ℝ)^4 := by ring
    _ ≤ (N:ℝ)^2*(N:ℝ)^4 := by gcongr; nlinarith
    _ = _ := by ring

end ChaosF.Proofs
