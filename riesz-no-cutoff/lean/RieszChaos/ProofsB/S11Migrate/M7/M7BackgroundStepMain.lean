module

public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundStepCompare

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The fixed `N`-independent matrix constant `K` for the background step. -/
noncomputable def m7BackgroundStepK (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  2 * m7QDerivSplitConst α row χ hχ * 9

lemma m7BackgroundStepK_nonneg {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    0 ≤ m7BackgroundStepK α row χ hχ := by
  unfold m7BackgroundStepK
  have h := m7QDerivSplitConst_nonneg hα row χ hχ
  positivity

lemma m7BackgroundStepDeriv_integral_norm_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (hstep : M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hcomp : M7BackgroundStepComparison α T f χ row flow n s N i j Z)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {delta : Fin N → ℝ}
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k)
    {t : ℕ}
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j,
      ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        variationSize
          (backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z) r ≤ delta k)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖∫ r in (0 : ℝ)..u, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
      (1 / 2 : ℝ) * predictionBStar
        (fun a b => predictionJK (m7BackgroundStepK α row χ hχ) row N
          (m7BackgroundStepLval row n t N) flow.Φ s a b Z)
        (predictionIndexSet i j) delta k := by
  classical
  let H : ℝ := signH row N
  let lval := m7BackgroundStepLval row n t N
  let K := m7BackgroundStepK α row χ hχ
  let S : Finset (Fin N) := (predictionIndexSet i j).erase k
  have hHpos : 0 < H := signH_pos'' row hN
  have huH : u ≤ H := hu.2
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
  have hlval : lval = signB row N ∨ lval = signBPrime row N := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs <;> simp
  have hCq0 : 0 ≤ m7QDerivSplitConst α row χ hχ :=
    m7QDerivSplitConst_nonneg hα row χ hχ
  have hK0 : 0 ≤ K := by
    dsimp [K, m7BackgroundStepK]
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  -- continuity and integrability
  have hderiv_cont : ContinuousOn (fun r : ℝ =>
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
      (Set.Icc (0 : ℝ) H) := by
    simpa [H] using m7BackgroundStepDeriv_continuousOn (flow := flow) hα hχ hrow hN hs hstep t k hk
  have hderiv_int_u : IntervalIntegrable (fun r : ℝ =>
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
      volume (0 : ℝ) u := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr ?_
    have hcontIcc : ContinuousOn (fun r : ℝ =>
        m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z)
        (Set.Icc (0 : ℝ) u) := hderiv_cont.mono (fun r hr =>
      ⟨hr.1, le_trans hr.2 huH⟩)
    exact (hcontIcc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- the coefficient function for each p'
  let Yact : Fin N → ℝ → Pos := fun p' r =>
    m7BgRelPos α T f χ row flow n s N i j t k p' r Z
  let Wact : Fin N → ℝ → Pos := fun p' r =>
    m7BgRelVel α T f χ row flow n s N i j t k p' r Z
  have hcoeff_int_H : ∀ p' ∈ S,
      IntervalIntegrable (m7StepCoeff row N lval 2 (Yact p') (Wact p'))
        volume (0 : ℝ) H := by
    intro p' hp'
    have hYc : ContinuousOn (Yact p') (Set.Icc (0 : ℝ) H) := by
      simpa [Yact, H] using m7BgRelPos_continuousOn hχ hrow hN hs n i j t k p' Z
    have hWc : ContinuousOn (Wact p') (Set.Icc (0 : ℝ) H) := by
      simpa [Wact, H] using m7BgRelVel_continuousOn hχ hrow hN hs n i j t k p' Z
    simpa [lval] using m7Coeff_intervalIntegrable hrow hd hN hlpos hlh hYc hWc 2
  have hcoeff_int_u : ∀ p' ∈ S,
      IntervalIntegrable (m7StepCoeff row N lval 2 (Yact p') (Wact p'))
        volume (0 : ℝ) u := by
    intro p' hp'
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr ?_
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hHpos.le).mp (hcoeff_int_H p' hp')).mono_set
      (Set.Ioc_subset_Ioc_right huH)
  -- majorant interval integrability
  have hmajor_int : IntervalIntegrable (fun r : ℝ =>
      (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ S, m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
          (delta k + delta p')) volume (0 : ℝ) u := by
    have hsum_int : IntervalIntegrable (fun r : ℝ =>
        ∑ p' ∈ S, m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
          (delta k + delta p')) volume (0 : ℝ) u := by
      have hsum := IntervalIntegrable.sum (ε := ℝ) S (fun p' hp' =>
        (hcoeff_int_u p' hp').mul_const (delta k + delta p'))
      simpa only [Finset.sum_fn] using hsum
    exact hsum_int.const_mul ((1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ)
  have hpoint : ∀ r ∈ Set.Ioo (0 : ℝ) u,
      ‖m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
        (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
          ∑ p' ∈ S, m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
            (delta k + delta p') := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hrH : r ≤ signH row N := le_trans hr.2.le huH
    have h := m7BackgroundStepDeriv_norm_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) hα hχ hrow hd hdα flow hN hs hdelta_nonneg hdelta_bounds hk hr0 hrH
    simpa [S, lval, Yact, Wact] using h
  have hmono : (∫ r in (0 : ℝ)..u, ‖m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖) ≤
      ∫ r in (0 : ℝ)..u, ((1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ S, m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
          (delta k + delta p')) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hu.1 hderiv_int_u.norm hmajor_int ?_
    intro r hr
    exact hpoint r hr
  have hnorm_le : ‖∫ r in (0 : ℝ)..u,
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖ ≤
      (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
        ∑ p' ∈ S,
          (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
            (delta k + delta p') := by
    refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans (hmono.trans ?_)
    -- integral of constant times sum
    have hmajor_eq : (∫ r in (0 : ℝ)..u,
        ((1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
          ∑ p' ∈ S, m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
            (delta k + delta p'))) =
        (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
          ∑ p' ∈ S,
            (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
              (delta k + delta p') := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl ?_
        intro p' hp'
        have hfun : (fun r : ℝ => m7StepCoeff row N lval 2 (Yact p') (Wact p') r *
              (delta k + delta p')) =
            fun r : ℝ => (delta k + delta p') *
              m7StepCoeff row N lval 2 (Yact p') (Wact p') r := by
          funext r; ring
        rw [hfun, intervalIntegral.integral_const_mul]
        ring
      · intro p' hp'
        exact (hcoeff_int_u p' hp').mul_const (delta k + delta p')
    exact hmajor_eq.le
  -- replace each coefficient integral by the independent J kernel
  have hcoeff_le : ∀ p' ∈ S,
      (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) ≤
        9 * predictionJKernel row N lval flow.Φ s (Z k) (Z p') := by
    intro p' hp'
    have hp'e : p' ∈ (predictionIndexSet i j).erase k := by simpa [S] using hp'
    have hpair := hcomp t k p' hk hp'e
    have h := m7Coeff_integral_le_JKernel (α := α) (T := T) (f := f) (χ := χ)
      (row := row) hα hχ hrow hd hN hs (t := t) (k := k) (p' := p') hpair hu
    simpa [Yact, Wact, lval] using h
  have hsum_le : (∑ p' ∈ S,
        (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
          (delta k + delta p')) ≤
      9 * ∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
        (delta k + delta p') := by
    have hterm : ∀ p' ∈ S,
        (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
          (delta k + delta p') ≤
        9 * (predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
          (delta k + delta p')) := by
      intro p' hp'
      have hp'erase : p' ∈ (predictionIndexSet i j).erase k := by
        simpa only [S] using hp'
      have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'erase
      have hδsum : 0 ≤ delta k + delta p' :=
        add_nonneg (hdelta_nonneg k hk) (hdelta_nonneg p' hp'I)
      have hmul := mul_le_mul_of_nonneg_right (hcoeff_le p' hp') hδsum
      calc (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
            (delta k + delta p')
          ≤ (9 * predictionJKernel row N lval flow.Φ s (Z k) (Z p')) *
              (delta k + delta p') := hmul
        _ = 9 * (predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
              (delta k + delta p')) := by ring
    calc (∑ p' ∈ S, _)
        ≤ ∑ p' ∈ S, 9 * (predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p')) := Finset.sum_le_sum hterm
      _ = 9 * ∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p') := by
          rw [Finset.mul_sum]
  have hBstar_eq := m7_predictionBStar_predictionJK (row := row) (flow := flow)
    hN lval K s i j k Z hk delta
  have hKfactor : (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ * 9 =
      (1 / 2 : ℝ) * K * (1 / (N : ℝ)) := by
    dsimp [K, m7BackgroundStepK]
    ring
  calc ‖∫ r in (0 : ℝ)..u, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z‖
      ≤ (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
          ∑ p' ∈ S,
            (∫ r in (0 : ℝ)..u, m7StepCoeff row N lval 2 (Yact p') (Wact p') r) *
              (delta k + delta p') := hnorm_le
    _ ≤ (1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
          (9 * ∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p')) := by
        exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / 2 : ℝ) * (K * ((1 / (N : ℝ)) *
          ∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
            (delta k + delta p'))) := by
        have hsumfactor :
            ((1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ *
                (9 * ∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
                  (delta k + delta p'))) =
              ((1 / (N : ℝ)) * m7QDerivSplitConst α row χ hχ * 9) *
                (∑ p' ∈ S, predictionJKernel row N lval flow.Φ s (Z k) (Z p') *
                  (delta k + delta p')) := by ring
        rw [hsumfactor, hKfactor]
        ring
    _ = (1 / 2 : ℝ) * predictionBStar
        (fun a b => predictionJK K row N lval flow.Φ s a b Z)
        (predictionIndexSet i j) delta k := by
        rw [m7_predictionBStar_predictionJK (row := row) (flow := flow)
          hN lval K s i j k Z hk delta]

theorem m7_backgroundSteps_two_of_identity_comparison
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hdα : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    (hstep : M7BackgroundStepIdentity α T f χ row flow n s N i j Z)
    (hcomp : M7BackgroundStepComparison α T f χ row flow n s N i j Z)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    M7BackgroundSteps 2 (m7BackgroundStepK α row χ hχ)
      α T f χ row flow n s N i j Z := by
  intro t delta hdelta_nonneg hdelta_bounds k hk u hu
  classical
  let H : ℝ := signH row N
  let lval := m7BackgroundStepLval row n t N
  let K := m7BackgroundStepK α row χ hχ
  have hHpos : 0 < H := signH_pos'' row hN
  have hlpos : 0 < lval := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs
    · exact signBPrime_pos' row hN
    · exact signB_pos' row hN
  have hlval : lval = signB row N ∨ lval = signBPrime row N := by
    dsimp [lval, m7BackgroundStepLval]
    split_ifs <;> simp
  have hK0 : 0 ≤ K := m7BackgroundStepK_nonneg hα row χ hχ
  let Jfunc : Fin N → Fin N → ℝ := fun a b => predictionJK K row N lval flow.Φ s a b Z
  have hBstar_nn : 0 ≤ predictionBStar Jfunc (predictionIndexSet i j) delta k := by
    unfold predictionBStar
    refine Finset.sum_nonneg ?_
    intro p' hp'
    have hp'I : p' ∈ predictionIndexSet i j := hp'
    exact mul_nonneg
      (predictionJK_nonneg hK0 hrow hN hlval flow.Φ s k p' Z)
      (add_nonneg (hdelta_nonneg k hk) (hdelta_nonneg p' hp'I))
  have hboundary : ‖m7BackgroundStepBoundary α χ row N i j k lval Z‖ ≤
      predictionW α χ row N lval i j k Z :=
    m7BackgroundStepBoundary_norm_le_predictionW hN i j k hk lval Z
  have hWnn : 0 ≤ predictionW α χ row N lval i j k Z :=
    m7_predictionW_nonneg α χ row N lval i j k Z
  have hderiv_le : ∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖∫ q in (0 : ℝ)..r,
        m7BackgroundStepDeriv α T f χ row flow n s N i j t k q Z‖ ≤
        (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k := by
    intro r hr
    have h := m7BackgroundStepDeriv_integral_norm_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) hα hχ hrow hd hdα flow hstep hcomp hN hs hdelta_nonneg hdelta_bounds hk
      (u := r) (by simpa [H] using hr)
    simpa [K, Jfunc, lval] using h
  have hvel_bound_r : ∀ r ∈ Set.Icc (0 : ℝ) H,
      ‖velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z)‖ ≤
        predictionW α χ row N lval i j k Z +
          (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k := by
    intro r hr
    have hvel_eq := hstep.velocity_eq t k hk r (by simpa [H] using hr)
    rw [hvel_eq]
    refine (norm_add_le _ _).trans (add_le_add hboundary (hderiv_le r hr))
  have hvel_bound : ‖velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z)‖ ≤
      predictionW α χ row N lval i j k Z +
        (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k :=
    hvel_bound_r u (by simpa [H] using hu)
  have hpos_bound : ‖position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z)‖ / u ≤
      predictionW α χ row N lval i j k Z +
        (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k := by
    by_cases hu0 : u = 0
    · subst hu0
      simp only [div_zero]
      exact add_nonneg hWnn (mul_nonneg (by norm_num) hBstar_nn)
    · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hpos_eq := hstep.position_eq t k hk u hu
      rw [hpos_eq]
      have hcontvel : ContinuousOn (fun r : ℝ =>
          velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z))
          (Set.Icc (0 : ℝ) H) := by
        have hc := hstep.continuous_variation (t + 1) k hk
        exact (continuous_snd : Continuous (fun q : Phase => q.2)).comp_continuousOn
          (by simpa [H] using hc)
      have hvelint_u : IntervalIntegrable (fun r : ℝ =>
          velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z))
          volume (0 : ℝ) u := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr ?_
        have hcontIcc : ContinuousOn (fun r : ℝ =>
            velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z))
            (Set.Icc (0 : ℝ) u) := hcontvel.mono (fun r hr =>
          ⟨hr.1, le_trans hr.2 hu.2⟩)
        exact (hcontIcc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hupos.le
        (f := fun r : ℝ => velocity
          (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z))
      have hmono : (∫ r in (0 : ℝ)..u, ‖velocity
            (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z)‖) ≤
          ∫ _r in (0 : ℝ)..u, (predictionW α χ row N lval i j k Z +
            (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k) := by
        refine intervalIntegral.integral_mono_on hupos.le hvelint_u.norm
          intervalIntegrable_const ?_
        intro r hr
        exact hvel_bound_r r ⟨hr.1, le_trans hr.2 hu.2⟩
      have hconst : (∫ _r in (0 : ℝ)..u, (predictionW α χ row N lval i j k Z +
            (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k)) =
          u * (predictionW α χ row N lval i j k Z +
            (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k) := by
        rw [intervalIntegral.integral_const]
        simp [sub_zero]
      have hcomb : ‖∫ r in (0 : ℝ)..u, velocity
            (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z)‖ ≤
          u * (predictionW α χ row N lval i j k Z +
            (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k) :=
        hnorm.trans (hmono.trans_eq hconst)
      have hRnn : 0 ≤ predictionW α χ row N lval i j k Z +
          (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k :=
        add_nonneg hWnn (mul_nonneg (by norm_num) hBstar_nn)
      calc ‖∫ r in (0 : ℝ)..u, velocity
              (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z)‖ / u
          ≤ (u * (predictionW α χ row N lval i j k Z +
              (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k)) / u :=
            div_le_div_of_nonneg_right hcomb hupos.le
        _ = predictionW α χ row N lval i j k Z +
              (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k := by
            field_simp [hupos.ne']
  have hvar := add_le_add hvel_bound hpos_bound
  calc variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) u
      = ‖velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z)‖ +
          ‖position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z)‖ / u := rfl
    _ ≤ (predictionW α χ row N lval i j k Z +
          (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k) +
        (predictionW α χ row N lval i j k Z +
          (1 / 2 : ℝ) * predictionBStar Jfunc (predictionIndexSet i j) delta k) := hvar
    _ = 2 * predictionW α χ row N lval i j k Z +
          predictionBStar Jfunc (predictionIndexSet i j) delta k := by ring

end RieszChaos.ProofsB.S11Migrate.M7
