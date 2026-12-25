module

public import ChaosF.Section7.Proofs.OutInnerDet
public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.InlB
public import ChaosF.Section4.Proofs.ContactSpeedGrid
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.FdiffInnerGrid

/-! # Assembly of the tested inner-step lists -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- Combine the inner lists, speed-grid tests and launch tests before
applying the deterministic trimming and pointwise estimates. -/
theorem out_inner_step_list
    (hLists : ∀ (χ : ℝ → ℝ), RadialCutoff χ → ∀ (T pad Cf cf a : ℝ), 0 < a →
      ∀ r : RunConst, r.Pos →
      ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ,
        ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
          Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
            ∀ j < nSteps (innerLen T N) te,
              ∃ S₀ S : Finset (Fin N), S4.InnerLists (R.inner E Z te j) E χ Z (C * logScale N ^ m) m₁ S₀ S)
    (hNear : ContactNearPricesInput) (hInnerP : ContactInnerPricesInput)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf →
      E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          ∀ j < nSteps (innerLen T N) te, ∃ S₀ : Finset (Fin N),
            StepList (R.inner E Z te j) E χ Z c (C * logScale N ^ m) m₁ S₀ := by
  classical
  by_cases hT : 0 < T
  · obtain ⟨B, hB, m, m₁, mt, n₁, hLists⟩ := hLists χ hχ T pad Cf cf (a + 2) (by linarith) r hr
    obtain ⟨Cs, hCs, n₂, hSpeed⟩ := contact_speed_grid_tests T pad Cf cf (a + 2) (by linarith)
    obtain ⟨C₁,C₂,C₃,C₄,hC₁,hC₂,hC₃,hC₄,k₁,k₂,k₃,k₄,n₃,hTests⟩ :=
      inl_tests hNear hInnerP χ hχ T pad Cf cf (a + 1) (by linarith)
    let B' := C₁ + C₂ + C₃ + C₄ + Cs
    let m' := k₁ + k₂ + k₃ + k₄
    have hB' : 0 < B' := by dsimp [B']; positivity
    obtain ⟨C, hC, M, n₄, hDet⟩ := out_inner_det χ hχ T pad Cf cf m₁ B B' hB hB' m m'
    obtain ⟨n₅, hpart⟩ := partition_lengths_proof T hT
    refine ⟨eta, C, by norm_num [eta], hC, M, m₁, max (max mt 12 + 1) 16 + 1,
      max n₁ (max n₂ (max n₃ (max n₄ n₅))), ?_⟩
    intro E hE hET N hN hN2
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
    have hLS := tested_and_proof hN2 (a := a + 1) (a' := a + 2) (by linarith)
      (hLists E hE hET N (by omega) hN2) (hSpeed E hE hET N (by omega) hN2) hp1
    obtain ⟨𝒯, G, hcard, htest, hQ⟩ := tested_and_proof hN2 (a := a) (a' := a + 1) le_rfl
      hLS (hTests E hE hET N (by omega) hN2) hp1
    refine ⟨𝒯, G, hcard, htest, ?_⟩
    intro te hte Z hZ hpass R hR j hj
    obtain ⟨⟨hListsAt, hSpeedAt⟩, hTestsAt⟩ := hQ te hte Z hZ hpass
    obtain ⟨S, S₂, hListsAt⟩ := hListsAt R hR j hj
    have hte' : te ∈ obsMesh T N := hET ▸ hte
    have hteI := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
    obtain ⟨_, _, _, _, _, hlen, _, _, _⟩ := hpart N (by omega)
    have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
    let I := R.inner E Z te j
    have hI : I.Inner := ⟨rfl, rfl⟩
    have hcanon := fdiff_canon_time T hlen0 hlen.2 te hteI j hj
    have hstart : I.a = startOf (innerLen T N) j := by rw [← hET]; rfl
    have hend : I.b = endOf (innerLen T N) te j := by rw [← hET]; rfl
    have ht : I.InTime T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hstart]; exact hcanon.start
      · rw [hstart, hend]; exact hcanon.order
      · rw [hend]; exact hcanon.stop
      · rw [hstart, hend]; exact hcanon.length
    have hL1 : 1 ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      linarith [Real.exp_one_lt_d9]
    have hmono (A : ℝ) (k : ℕ) (hA : A ≤ B') (hk : k ≤ m') :
        A * logScale N ^ k ≤ B' * logScale N ^ m' :=
      mul_le_mul hA (pow_le_pow_right₀ hL1 hk) (pow_nonneg (zero_le_one.trans hL1) _) hB'.le
    have hFast : ∀ u ∈ Icc I.a I.b, ∑ i ∈ Finset.univ.filter (fun i => logScale N ^ 2 / 2 ≤ ‖(Z u i).2‖),
        (1 + ‖(Z u i).2‖) ≤ B' * logScale N ^ m' * likelihoodScale N := by
      intro u hu
      have hu' : u ∈ Icc 0 te := ⟨ht.start.trans hu.1, hu.2.trans (hend.trans_le (min_le_right _ _))⟩
      refine (hSpeedAt u hu').trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hp1))
      simpa only [pow_zero, mul_one] using
        hmono Cs 0 (by dsimp [B']; linarith) (Nat.zero_le _)
    have hh : 0 < I.h := by change 0 < scH N; unfold scH powScale; positivity
    have hData : ∀ back, InlData I E χ back (Z (I.from' back)) B' m' B' m' B' m' B' m' := by
      intro back
      refine inl_data_mono I E χ back _ hE (hET.symm ▸ ht) hN2 hh
        C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ B' m' ?_ ?_ ?_ ?_ (hTestsAt R j hj back)
      all_goals apply hmono <;> first | (dsimp [B']; linarith) | (dsimp [m']; omega)
    have hPp : likelihoodScale N ≤ I.P := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact hDet E hE hET N (by omega) hN2 I hI ht Z hZ hPp S S₂ hListsAt hFast hData
  · exact ⟨eta, 1, by norm_num [eta], one_pos, 0, 0, 0, 0,
      fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩

end ChaosF.Proofs
