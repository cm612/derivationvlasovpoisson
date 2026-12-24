module

public import ChaosF.Section7.Proofs.OutFarRef

/-! # A sampled far row on a short time interval -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- A launch row test bounds the far force throughout one mesh interval on configurations
whose positions remain close to their launch positions. -/
theorem out_far_sample (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ d : ℝ, charge N ≤ d → E.ε N ≤ d / 16 → d ≤ 1 →
        d ^ 3 ≤ likelihoodScale N * charge N → ∀ s ∈ Icc 0 E.T,
          ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f s N) G ∧
            ∀ V ∈ G, ∀ u ∈ Icc s E.T, u - s ≤ (N : ℝ) ^ (-10 : ℝ) →
              ∀ Y : Config N, (∀ i, ‖(Y i).1 - (V i).1‖ ≤ charge N ^ 5) →
                ∀ i, ‖outRow (outForce χ E.ζ (E.ε N) d) E.f u Y Finset.univ i‖ ≤
                  C * (d + likelihoodScale N * charge N / d ^ 2) := by
  obtain ⟨N₁, hspeed⟩ := out_speed_good T pad Cf cf a ha
  obtain ⟨N₂, hpoly⟩ := polynomial_paid_by_confidence 3 (a + 1) (by linarith)
  obtain ⟨N₃, hthreshold⟩ := out_far_threshold
  obtain ⟨L, hL, hlip⟩ := out_far_lip hχ
  let A := |xt_rowC Cf cf (a + 1) 1|
  let B := 4 * out_bias_constant Cf cf + 4 * L + 32
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 < B := by unfold B out_bias_constant; positivity
  refine ⟨A + B, add_pos_of_nonneg_of_pos hA hB, N₁ + N₂ + N₃ + ⌈1 + Cf * T⌉₊, ?_⟩
  intro E hE hT N hN₀ hN d hd hεd hd1 hdpq s hs
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hN1 (by norm_num [eta])
  have hq : 0 < charge N := inv_pos.mpr hNp
  have hdp : 0 < d := hq.trans_le hd
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hNp _
  have hlog : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N := by
    simpa only [one_mul] using (hthreshold N (by omega) hN).1
  have hlarge : 1 + Cf * E.T ≤ (N : ℝ) := by
    rw [hT]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨G, hG, hrow⟩ := xt_row_final hE.data (out_in_pad hE hs) hχ hE.cut hε hεd hdp hd1
    hN (a := a + 1) (L := 1) (by linarith) zero_le_one hp hdpq hlog Finset.univ
  obtain ⟨H, hH, hHv⟩ := hspeed E hE hT N (by omega) hN s (by simpa only [hT] using hs)
  have hbad := out_bad_cube hN (hpoly N (by omega)) hd hH
  refine ⟨G ∩ H, out_grid_inter hN a _ G H hG hH, ?_⟩
  intro V hV u hu hus Y hmov i
  have huT : u ∈ Icc 0 E.T := ⟨hs.1.trans hu.1, hu.2⟩
  have hshort : |u - s| ≤ (N : ℝ) ^ (-10 : ℝ) := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  let R := fun t (Z : Config N) => outRow (outForce χ E.ζ (E.ε N) d) E.f t Z Finset.univ i
  have hchange : ‖R u Y - R s V‖ ≤ B * d :=
    out_far_change_configs hχ hE hs huT hs hshort hN hlarge hd hεd hL.le
      (hlip _ hE.cut _ _ hε hεd) hH.1 hbad hHv Y V hmov i
  have hX : 0 ≤ likelihoodScale N * charge N / d ^ 2 :=
    div_nonneg (mul_nonneg (zero_le_one.trans hp) hq.le) (sq_nonneg _)
  have hRs : ‖R s V‖ ≤ A * (likelihoodScale N * charge N / d ^ 2) :=
    (hrow V hV.1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hX)
  change ‖R u Y‖ ≤ _
  calc
    ‖R u Y‖ = ‖(R u Y - R s V) + R s V‖ := by rw [sub_add_cancel]
    _ ≤ B * d + A * (likelihoodScale N * charge N / d ^ 2) :=
      (norm_add_le _ _).trans (add_le_add hchange hRs)
    _ ≤ _ := by
      nlinarith [mul_nonneg hA hdp.le, mul_nonneg hB.le hX]

end ChaosF.Proofs
