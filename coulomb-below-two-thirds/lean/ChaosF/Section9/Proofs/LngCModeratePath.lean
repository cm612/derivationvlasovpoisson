module

public import ChaosF.Section9.Proofs.LongParams

/-! # A visit test following a prescribed reference trajectory -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_mod_path {N : ℕ} (hN : 2 ≤ N) (P : Pm) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (D : Block N)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2) (x : ℝ) (hx : x ∈ Icc xe xD) (j : Fin N) :
    ∃ τ : VisitTest, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * sc (xT + x - xD) N ∧
      cost τ = (2 * sc xT N) * (P.Lv N * sc (xT + xf) N) ^ 2 ∧
      ∀ i u, u ∈ Icc 0 (2 * sc xT N) →
        ‖(D.bar u i).1 - (D.bar u j).1‖ ≤
          P.Lv N * (if Sec D j then sc (xT + xf) N else sc (xT + xD) N) →
        ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ P.Lv N * sc (xVp x) N →
        Hits P D τ u i := by
  let τ : VisitTest := ⟨fun u => D.bar u j, 0, 2 * sc xT N, P.Lv N * sc (xT + xf) N, 1⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hm' : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
  have hTp : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  have hL : 0 ≤ P.Lv N := Real.rpow_nonneg hn.le _
  have hB : τ.B = (N : ℝ) ^ (P.κ / 20 + (xT + xf)) := by
    change P.Lv N * sc (xT + xf) N = _
    unfold Pm.Lv sc
    rw [← Real.rpow_add hn]
  have hBe : P.κ / 20 + (xT + xf) ≤ xT := by
    norm_num [xf, eta]
    linarith [hκ.2]
  have hb : τ.B ≤ sc xT N := hB.trans_le (Real.rpow_le_rpow_of_exponent_le hN₁ hBe)
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · constructor
    · refine ⟨D.γ 0 j, (hbox j).trans ?_, Or.inl rfl⟩
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast (N : ℝ) P.m]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ hm'
    · change 0 ≤ 0 ∧ 0 + 2 * sc xT N ≤ 3 * sc xT N
      exact ⟨le_rfl, by linarith⟩
    · change τ.B / 1 ≤ 2 * sc xT N
      rw [div_one]
      linarith
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rw [← Real.rpow_natCast (N : ℝ) P.m]
      rcases hv with rfl | rfl
      · rw [hB]
        exact ⟨Real.rpow_le_rpow_of_exponent_le hN₁ (by
            norm_num [xT, xf, eta]
            linarith [hκ.1]),
          Real.rpow_le_rpow_of_exponent_le hN₁ (by
            have ht : xT ≤ 0 := by norm_num [xT, eta]
            linarith)⟩
      · change (N : ℝ) ^ (-(P.m : ℝ)) ≤ 1 ∧ 1 ≤ (N : ℝ) ^ (P.m : ℝ)
        exact ⟨Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith),
          Real.one_le_rpow hN₁ (by linarith)⟩
  · change τ.B / 1 ≤ _
    rw [div_one, hB, sc, ← Real.rpow_add hn]
    refine Real.rpow_le_rpow_of_exponent_le hN₁ ?_
    have he := hx.1
    norm_num [xT, xf, xe, xD, eta] at he ⊢
    linarith [hκ.2]
  · change (2 * sc xT N) * 1 * (P.Lv N * sc (xT + xf) N) ^ 2 = _
    rw [mul_one]
  · intro i u hu hp hv
    change u ∈ Icc 0 (0 + 2 * sc xT N) ∧
      ‖(D.bar u j).1 - (D.bar u i).1‖ ≤ P.Lv N * sc (xT + xf) N ∧
      ‖(D.bar u j).2 - (D.bar u i).2‖ ≤ P.Lv N * 1
    rw [zero_add, mul_one, norm_sub_rev (D.bar u j).1, norm_sub_rev (D.bar u j).2]
    refine ⟨hu, hp.trans (mul_le_mul_of_nonneg_left ?_ hL), ?_⟩
    · split
      · exact le_rfl
      · apply Real.rpow_le_rpow_of_exponent_le hN₁
        norm_num [xD, xf, eta]
        linarith
    · have hxi := level_exponents_proof x hx
      have hVp : xVp x ≤ 0 := by linarith [hxi.2.1, hxi.2.2.2.1]
      exact hv.trans (mul_le_of_le_one_right hL (Real.rpow_le_one_of_one_le_of_nonpos hN₁ hVp))

end ChaosF.Proofs
