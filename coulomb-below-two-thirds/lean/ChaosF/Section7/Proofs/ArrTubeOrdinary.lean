module

public import ChaosF.Section7.Proofs.ArrTubeData
public import ChaosF.Section7.Proofs.ArrTubeLarge
public import ChaosF.Section7.Proofs.ArrTubeWeights

/-! # The coarse and weighted tube bounds -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7 Classical

theorem arr_tube_ordinary {N : ℕ} (hn : 2 ≤ N) (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S : Finset (Fin N)) (κ A B : ℝ) (hβ : BetaRange F.E.β)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : 1 ≤ B) (h : arr_TubeData F L b Z κ A S) :
    (∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ ≤ scTau N → y₁ / scTau N ≤ u →
      ((S.filter fun i => Hits F L b Z w y₁ u t₁ t₂ i ∧ ∃ j ∈ S, j ≠ i ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20 * scRf N).card : ℝ) ≤
          B * (1 + N * scTau N * y₁^2 * ff N * min 1 (u^4))) ∧
    (∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ),
      F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ → (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N →
      scRf N ≤ y₁ → y₁ / scTau N ≤ u →
      ∑ i ∈ S.filter (Hits F L b Z w y₁ u t₁ t₂), ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j ≤
          B * (charge N / z^2 +
            if y₁ ≤ scTau N then N * scTau N^2 * y₁^2 * min 1 (u^4) else N * scTau N * y₁^3)) := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn₁
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hεR : F.E.ε N ≤ scRho N := by
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have := hβ.1
    norm_num [eta]
    linarith
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hτ₀ : 0 ≤ scTau N := Real.rpow_nonneg hn₀.le _
  have hRf₀ : 0 ≤ scRf N := Real.rpow_nonneg hn₀.le _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hq (z : ℝ) : 0 ≤ charge N / z^2 := by unfold charge; positivity
  have heq (y u : ℝ) : (N : ℝ) * scTau N * arr_tube_vol N y u =
      if y ≤ scTau N then N * scTau N^2 * y^2 * min 1 (u^4) else N * scTau N * y^3 := by
    unfold arr_tube_vol
    split_ifs <;> ring
  constructor
  · intro w y u t₁ t₂ ha hab hb hlen hy hyτ hu
    have hyN : y ≤ (N : ℝ) := hyτ.trans (hτ₁.trans hn₁)
    have hV := arr_tube_vol_nonneg (N := N) (hRf₀.trans hy) u
    have hc := (h.count (F.E.ε N) ⟨le_rfl, hεR⟩ y ⟨hy, hyN⟩ u hu
      ⟨w,t₁,t₂⟩ ⟨ha,hab,hb,hlen⟩).1
    refine hc.trans ((mul_le_mul_of_nonneg_right hAB (by positivity)).trans_eq ?_)
    rw [arr_tube_vol, ite_eq_left hyτ, ff]
    ring
  · intro z hz w y u t₁ t₂ ha hab hb hlen hy hu
    by_cases hyN : y ≤ (N : ℝ)
    · have hV := arr_tube_vol_nonneg (N := N) (hRf₀.trans hy) u
      have hc := (h.count z hz y ⟨hy,hyN⟩ u hu ⟨w,t₁,t₂⟩ ⟨ha,hab,hb,hlen⟩).2
      rw [arr_tube_weights]
      have hbnd := arr_tube_weight_bound hn (hε.trans_le hz.1) (Nat.cast_nonneg _) hA hV hc
      exact hbnd.trans ((mul_le_mul_of_nonneg_right hAB (add_nonneg (hq z) (by positivity))).trans_eq
        (by rw [heq]))
    · have hy' := lt_of_not_ge hyN
      have hyτ : ¬ y ≤ scTau N := not_le_of_gt ((hτ₁.trans hn₁).trans_lt hy')
      rw [ite_eq_right hyτ]
      refine (arr_tube_large hn F L b Z S κ z y hβ hz.1 hy' _).trans ?_
      have hterm : 0 ≤ (N : ℝ) * scTau N * y^3 := by
        exact mul_nonneg (mul_nonneg hn₀.le hτ₀) (pow_nonneg (hn₀.trans hy').le _)
      exact (le_add_of_nonneg_left (hq z)).trans
        (le_mul_of_one_le_left (add_nonneg (hq z) hterm) hB)

end ChaosF.Proofs
