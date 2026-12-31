module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundStepAux

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma m7Coeff_integral_le_JKernel
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {i j : Fin N} {Z : Config N} {t : ℕ} {k p' : Fin N}
    (hpair : M7BackgroundPairCompare α T f χ row flow n s N i j t k p' Z)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    (∫ r in (0 : ℝ)..u,
      m7StepCoeff row N (m7BackgroundStepLval row n t N) 2
        (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
        (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r) ≤
      9 * predictionJKernel row N (m7BackgroundStepLval row n t N)
        flow.Φ s (Z k) (Z p') := by
  classical
  let lval := m7BackgroundStepLval row n t N
  have hlpos : 0 < lval := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact signBPrime_pos' row hN
    · exact signB_pos' row hN
  have hlh : lval ≤ signH row N := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
    · exact (signBPrime_le_signB_le_signH row hrow hN).2
  unfold M7BackgroundPairCompare at hpair
  dsimp only at hpair
  rcases hpair with ⟨hMcomp, hBhi, hBlo, hYclose⟩
  let Y : ℝ → Pos := fun r => m7BgRelPos α T f χ row flow n s N i j t k p' r Z
  let W : ℝ → Pos := fun r => m7BgRelVel α T f χ row flow n s N i j t k p' r Z
  let Yi : ℝ → Pos := fun r => m7IndRelPos flow s N k p' r Z
  let Wi : ℝ → Pos := fun r => m7IndRelVel flow s N k p' r Z
  have hYcont : ContinuousOn Y (Set.Icc (0 : ℝ) (signH row N)) :=
    m7BgRelPos_continuousOn hχ hrow hN hs n i j t k p' Z
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) (signH row N)) :=
    m7BgRelVel_continuousOn hχ hrow hN hs n i j t k p' Z
  have hYicont : ContinuousOn Yi (Set.Icc (0 : ℝ) (signH row N)) :=
    m7IndRelPos_continuousOn flow hrow hN hs k p' Z
  have hWicont : ContinuousOn Wi (Set.Icc (0 : ℝ) (signH row N)) :=
    m7IndRelVel_continuousOn flow hrow hN hs k p' Z
  have hIntA : IntervalIntegrable (fun r : ℝ =>
      r * predictionM row N lval (Y r) (W r) +
        (if ‖Y r‖ ≤ 2 * predictionRadius row N lval (W r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (W r) *
            predictionRadius row N lval (W r) ^ (2 - (row.d : ℝ))))
      volume (0 : ℝ) (signH row N) :=
    m7Coeff_intervalIntegrable hrow hd hN hlpos hlh hYcont hWcont 2
  have hIntI : IntervalIntegrable (fun r : ℝ =>
      r * predictionM row N lval (Yi r) (Wi r) +
        (if ‖Yi r‖ ≤ 3 * predictionRadius row N lval (Wi r) then (1 : ℝ) else 0) /
          (predictionRho row N lval (Wi r) *
            predictionRadius row N lval (Wi r) ^ (2 - (row.d : ℝ))))
      volume (0 : ℝ) (signH row N) :=
    m7Coeff_intervalIntegrable hrow hd hN hlpos hlh hYicont hWicont 3
  have hmain := predictionCoeff_integral_le_JKernel
    (row := row) hrow hd hN hlpos hlh flow.Φ s k p' Z
    Y W Yi Wi (fun _ => rfl) (fun _ => rfl) (by norm_num : (0 : ℝ) ≤ 9)
    hMcomp hBhi hBlo hYclose hIntA hIntI hu
  have hmax : max (9 : ℝ) 4 = 9 := by norm_num
  rw [hmax] at hmain
  simpa [m7StepCoeff, Y, W, lval] using hmain

lemma m7BackgroundStepDeriv_norm_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {delta : Fin N → ℝ}
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k)
    {t : ℕ}
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j,
      ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z) r ≤ delta k)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j)
    {r : ℝ} (hr0 : 0 < r) (hrH : r ≤ signH row N) :
    ‖m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
      (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ (predictionIndexSet i j).erase k,
          m7StepCoeff row N (m7BackgroundStepLval row n t N) 2
            (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
            (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
            (delta k + delta p') := by
  classical
  let S : Finset (Fin N) := (predictionIndexSet i j).erase k
  let lval := m7BackgroundStepLval row n t N
  have hlpos : 0 < lval := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact signBPrime_pos' row hN
    · exact signB_pos' row hN
  have hlh : lval ≤ signH row N := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
    · exact (signBPrime_le_signB_le_signH row hrow hN).2
  have hrIcc : r ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hr0.le, hrH⟩
  have hCq0 : 0 ≤ m7QDerivSplitConst α row χ hχ :=
    m7QDerivSplitConst_nonneg hα row χ hχ
  have hNinv0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hterm : ∀ p' ∈ S,
      ‖fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z)
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
            backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z)‖ ≤
        m7QDerivSplitConst α row χ hχ *
          m7StepCoeff row N lval 2
            (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
            (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
            (delta k + delta p') := by
    intro p' hp'
    have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'
    let Δ : Phase := backgroundPath α χ row flow.Φ n s N i j t k r Z -
      backgroundPath α χ row flow.Φ n s N i j t p' r Z
    let Wdiff : Phase := backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
      backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z
    have hvk := hdelta_bounds k hk r hrIcc
    have hvp := hdelta_bounds p' hp'I r hrIcc
    have hvars := m7_variation_diff_norms (w₁ := backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z)
      (w₂ := backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z)
      hr0 hvk hvp
    have hδsum_nn : 0 ≤ delta k + delta p' :=
      add_nonneg (hdelta_nonneg k hk) (hdelta_nonneg p' hp'I)
    let Y : Pos := position Δ
    let W : Pos := velocity Δ
    let v1 : Pos := position Wdiff
    let v2 : Pos := velocity Wdiff
    have hfd := RieszChaos.m7_predictionQ_fderiv_split_uniform (α := α) hα hχ row hrow hd hdα hN hlpos hlh
      Y W v1 v2
    have hMnn : 0 ≤ predictionM row N lval Y W := predictionM_nonneg row hN hlpos Y W
    have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hlpos W
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hlpos
    have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
    have hdenpos : 0 < predictionRho row N lval W *
        predictionRadius row N lval W ^ (2 - (row.d : ℝ)) := by
      have hexp : 0 < 2 - (row.d : ℝ) := by linarith
      exact mul_pos hρpos (Real.rpow_pos_of_pos hBpos _)
    have hind0 : 0 ≤ (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h1 : predictionM row N lval Y W * ‖v1‖ ≤
        predictionM row N lval Y W * (r * (delta k + delta p')) :=
      mul_le_mul_of_nonneg_left hvars.1 hMnn
    have h2 : (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
          (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v2‖ ≤
        (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
          (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * (delta k + delta p') := by
      refine mul_le_mul_of_nonneg_left hvars.2 ?_
      exact div_nonneg hind0 hdenpos.le
    have hcomb : predictionM row N lval Y W * ‖v1‖ +
        (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
          (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v2‖ ≤
        m7StepCoeff row N lval 2
          (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
          (delta k + delta p') := by
      have hsum := add_le_add h1 h2
      have hcoeff : m7StepCoeff row N lval 2
          (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r =
          r * predictionM row N lval Y W +
            (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
              (predictionRho row N lval W *
                predictionRadius row N lval W ^ (2 - (row.d : ℝ))) := by
        dsimp [m7StepCoeff, Y, W, m7BgRelPos, m7BgRelVel, Δ, position, velocity]
        rfl
      rw [hcoeff]
      calc predictionM row N lval Y W * ‖v1‖ +
            (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
              (predictionRho row N lval W *
                predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v2‖
          ≤ predictionM row N lval Y W * (r * (delta k + delta p')) +
              (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
                (predictionRho row N lval W *
                  predictionRadius row N lval W ^ (2 - (row.d : ℝ))) *
                (delta k + delta p') := hsum
        _ = (r * predictionM row N lval Y W +
              (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
                (predictionRho row N lval W *
                  predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) *
              (delta k + delta p') := by ring
    have hfd' : ‖fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
          (backgroundPath α χ row flow.Φ n s N i j t k r Z -
            backgroundPath α χ row flow.Φ n s N i j t p' r Z)
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
            backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z)‖ =
        ‖fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
          (Y, W) (v1, v2)‖ := by
      rfl
    rw [hfd']
    calc ‖fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
            (Y, W) (v1, v2)‖
        ≤ m7QDerivSplitConst α row χ hχ *
            (predictionM row N lval Y W * ‖v1‖ +
              (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
                (predictionRho row N lval W *
                  predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v2‖) := hfd
      _ ≤ m7QDerivSplitConst α row χ hχ *
            (m7StepCoeff row N lval 2
              (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
              (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
              (delta k + delta p')) :=
          mul_le_mul_of_nonneg_left hcomb hCq0
      _ = m7QDerivSplitConst α row χ hχ *
              m7StepCoeff row N lval 2
                (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
                (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
              (delta k + delta p') := by rw [mul_assoc]
  have hnorm_sum :
      ‖m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
        (1 / (N : ℝ)) *
          ∑ p' ∈ S, m7QDerivSplitConst α row χ hχ *
            m7StepCoeff row N lval 2
              (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
              (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
              (delta k + delta p') := by
    unfold m7BackgroundStepDeriv
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
    have hsum := norm_sum_le S (fun p' =>
      fderiv ℝ (fun q : Pos × Pos => predictionQ α χ row N lval q.1 q.2)
        (backgroundPath α χ row flow.Φ n s N i j t k r Z -
          backgroundPath α χ row flow.Φ n s N i j t p' r Z)
        (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
          backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z))
    exact mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum hterm)) hNinv0
  have hfactor : (∑ p' ∈ S, m7QDerivSplitConst α row χ hχ *
        m7StepCoeff row N lval 2
          (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
          (delta k + delta p')) =
      m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ S, m7StepCoeff row N lval 2
          (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
          (delta k + delta p') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p' hp'
    ring
  have hbound2 : ‖m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
      (1 / (N : ℝ)) * (m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ S, m7StepCoeff row N lval 2
          (fun r : ℝ => m7BgRelPos α T f χ row flow n s N i j t k p' r Z)
          (fun r : ℝ => m7BgRelVel α T f χ row flow n s N i j t k p' r Z) r *
          (delta k + delta p')) := by
    refine hnorm_sum.trans ?_
    rw [hfactor]
  simpa [S, lval, mul_assoc] using hbound2

lemma m7_predictionBStar_predictionJK
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {N : ℕ} (hN : 1 ≤ N)
    (lval K : ℝ) (s : ℝ) (i j k : Fin N) (Z : Config N)
    (hk : k ∈ predictionIndexSet i j) (delta : Fin N → ℝ) :
    predictionBStar
        (fun a b => predictionJK K row N lval flow.Φ s a b Z)
        (predictionIndexSet i j) delta k =
      K * ((1 / (N : ℝ)) *
        ∑ p' ∈ (predictionIndexSet i j).erase k,
          predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p')) := by
  classical
  have hJself : predictionJK K row N lval flow.Φ s k k Z = 0 :=
    predictionJK_self_eq_zero K row N lval flow.Φ s k Z
  unfold predictionBStar
  conv_lhs => rw [← Finset.insert_erase hk]
  rw [Finset.sum_insert (Finset.notMem_erase k (predictionIndexSet i j))]
  have hzero : predictionJK K row N lval flow.Φ s k k Z * (delta k + delta k) = 0 := by
    rw [hJself, zero_mul]
  rw [hzero, zero_add]
  have hterm : ∀ p' ∈ (predictionIndexSet i j).erase k,
      predictionJK K row N lval flow.Φ s k p' Z * (delta k + delta p') =
        K * ((1 / (N : ℝ)) *
          (predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p'))) := by
    intro p' hp'
    have hkne : k ≠ p' := (Finset.mem_erase.mp hp').1.symm
    rw [predictionJK_eq_kernel_of_ne (K := K) row N lval flow.Φ s k p' Z hkne]
    ring
  calc (∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionJK K row N lval flow.Φ s k p' Z * (delta k + delta p'))
      = ∑ p' ∈ (predictionIndexSet i j).erase k,
          K * ((1 / (N : ℝ)) *
            (predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
              (delta k + delta p'))) := Finset.sum_congr rfl hterm
    _ = K * ((1 / (N : ℝ)) *
          ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
              (delta k + delta p')) := by
        rw [Finset.mul_sum, Finset.mul_sum]

end RieszChaos.ProofsB.S11Migrate.M7
