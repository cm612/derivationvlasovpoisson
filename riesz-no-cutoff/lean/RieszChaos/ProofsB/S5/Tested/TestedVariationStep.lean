module

public import RieszChaos.ProofsB.S5.Tested.TestedVariationIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

theorem testedVariation_succ_le_of_step_identity
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {t : ℕ} {Z : Config N} {delta : Fin N → ℝ} {tau : ℝ}
    (hN : 1 ≤ N) (hij : i ≠ j)
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) (htau_nonneg : 0 ≤ tau)
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row flow.Φ n s N i j n k r Z) r ≤ delta k)
    (htau_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i t r Z) r ≤ tau)
    {KM : ℝ} (hKM : 0 ≤ KM)
    (hMcomp : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionM row N (signB row N)
          (testedStepRelPos α χ row flow.Φ n s N i j t Z k r)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r) ≤
        KM * predictionM row N (signB row N)
          (testedStepIndPos flow.Φ s N i k Z r)
          (testedStepIndVel flow.Φ s N i k Z r))
    (hBhi : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionRadius row N (signB row N)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r) ≤
        (5 / 4 : ℝ) * predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r))
    (hBlo : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      (3 / 4 : ℝ) * predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r) ≤
        predictionRadius row N (signB row N)
          (testedStepRelVel α χ row flow.Φ n s N i j t Z k r))
    (hYclose : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖testedStepRelPos α χ row flow.Φ n s N i j t Z k r -
          testedStepIndPos flow.Φ s N i k Z r‖ ≤
        predictionRadius row N (signB row N)
          (testedStepIndVel flow.Φ s N i k Z r) / 4)
    (hIntA : ∀ k ∈ predictionIndexSet i j,
      IntervalIntegrable (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r)
        volume (0 : ℝ) (signH row N))
    (hIntI : ∀ k ∈ predictionIndexSet i j,
      IntervalIntegrable (testedStepCoeffI row N flow.Φ s i k Z) volume (0 : ℝ) (signH row N))
    (hGint : IntervalIntegrable
      (testedStepDerivVariation α χ row flow.Φ n s N i j t Z) volume (0 : ℝ) (signH row N))
    (hTVint : IntervalIntegrable
      (testedStepVelocityVariation α χ row flow.Φ n s N i j t Z) volume (0 : ℝ) (signH row N))
    (hTv : ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      velocity (testedVariation α χ row flow.Φ n s N i j i (t + 1) v Z) =
        testedStepVelocityVariation α χ row flow.Φ n s N i j t Z v)
    (hTx : ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      position (testedVariation α χ row flow.Φ n s N i j i (t + 1) v Z) =
        ∫ r in (0 : ℝ)..v, testedStepVelocityVariation α χ row flow.Φ n s N i j t Z r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        K * (predictionSource α χ row N i j Z +
          (∑ k ∈ predictionIndexSet i j,
            predictionJ row N (signB row N) flow.Φ s i k Z * delta k) +
          (predictionRowSum
            (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z)
            (predictionIndexSet i j) i) * tau) := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  let H : ℝ := signH row N
  have hHpos : 0 < H := signH_pos'' row hN
  obtain ⟨Cstep, hCstep_nn, hCbound⟩ :=
    norm_integral_testedStepDerivVariation_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) hα hχ hrow hd hdα flow (n := n) (s := s) (N := N) (i := i) (j := j)
      (t := t) (Z := Z) (delta := delta) (tau := tau) hN hij hdelta_nonneg htau_nonneg
      hdelta_bounds htau_bounds hKM hMcomp hBhi hBlo hYclose hIntA hIntI hGint
  let J : Fin N → ℝ := fun k => predictionJ row N (signB row N) flow.Φ s i k Z
  let Ssum : ℝ := ∑ k ∈ I, J k * (tau + delta k)
  have hSsum_nn : 0 ≤ Ssum := by
    refine Finset.sum_nonneg ?_
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    exact mul_nonneg
      (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (add_nonneg htau_nonneg (hdelta_nonneg k hk'))
  have hboundary := norm_testedStepBoundary_le_source α χ row N i j Z hij
  have hTVbound : ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖testedStepVelocityVariation α χ row flow.Φ n s N i j t Z v‖ ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
    intro v hv
    have hvH : v ≤ H := by simpa [H] using hv.2
    have hIntv := hCbound v (by simpa [H] using hv)
    unfold testedStepVelocityVariation
    calc ‖testedStepBoundary α χ row N i j Z +
          ∫ r in (0 : ℝ)..v, testedStepDerivVariation α χ row flow.Φ n s N i j t Z r‖
        ≤ ‖testedStepBoundary α χ row N i j Z‖ +
            ‖∫ r in (0 : ℝ)..v, testedStepDerivVariation α χ row flow.Φ n s N i j t Z r‖ :=
          norm_add_le _ _
      _ ≤ predictionSource α χ row N i j Z + Cstep * Ssum := by
          simpa [Ssum, J, I] using add_le_add hboundary hIntv
  have hsource_nn : 0 ≤ predictionSource α χ row N i j Z := by
    unfold predictionSource
    positivity
  have hrow_nn : 0 ≤ predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i := by
    unfold predictionRowSum
    refine Finset.sum_nonneg ?_
    intro k hk
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
  have hSdelta_nn : 0 ≤ ∑ k ∈ I, J k * delta k := by
    refine Finset.sum_nonneg ?_
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    exact mul_nonneg (predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z)
      (hdelta_nonneg k hk')
  let K : ℝ := max 2 (2 * Cstep)
  have hK_nn : 0 ≤ K := le_trans (by norm_num) (le_max_left 2 (2 * Cstep))
  refine ⟨K, hK_nn, ?_⟩
  intro u hu
  have huIcc : u ∈ Set.Icc (0 : ℝ) H := by simpa [H] using hu
  have hTV_int_u : IntervalIntegrable
      (testedStepVelocityVariation α χ row flow.Φ n s N i j t Z) volume (0 : ℝ) u := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le huIcc.1).mpr ?_
    exact hTVint.1.mono_set (Set.Ioc_subset_Ioc_right huIcc.2)
  have hTV_norm_int : IntervalIntegrable
      (fun r => ‖testedStepVelocityVariation α χ row flow.Φ n s N i j t Z r‖)
      volume (0 : ℝ) u := hTV_int_u.norm
  have hvariation : variationSize
      (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z) u ≤
        2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := by
    unfold variationSize
    have hvel_norm : ‖velocity
        (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z)‖ ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
      rw [hTv u (by simpa [H] using hu)]
      exact hTVbound u (by simpa [H] using hu)
    have hpos_norm : ‖position
        (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z)‖ / u ≤
        predictionSource α χ row N i j Z + Cstep * Ssum := by
      by_cases hu0 : u = 0
      · subst hu0
        have hnn : (0 : ℝ) ≤ predictionSource α χ row N i j Z + Cstep * Ssum :=
          add_nonneg hsource_nn (mul_nonneg hCstep_nn hSsum_nn)
        simpa using hnn
      · have hupos : 0 < u := lt_of_le_of_ne huIcc.1 (Ne.symm hu0)
        rw [hTx u (by simpa [H] using hu)]
        have hnorm_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hupos.le
          (f := testedStepVelocityVariation α χ row flow.Φ n s N i j t Z)
        have hmono : (∫ r in (0 : ℝ)..u,
              ‖testedStepVelocityVariation α χ row flow.Φ n s N i j t Z r‖) ≤
            ∫ _r in (0 : ℝ)..u, (predictionSource α χ row N i j Z + Cstep * Ssum) := by
          refine intervalIntegral.integral_mono_on hupos.le hTV_norm_int intervalIntegrable_const ?_
          intro r hr
          exact hTVbound r ⟨hr.1, le_trans hr.2 (by simpa [H] using hu.2)⟩
        have hconst_int : (∫ _r in (0 : ℝ)..u,
            (predictionSource α χ row N i j Z + Cstep * Ssum)) =
            u * (predictionSource α χ row N i j Z + Cstep * Ssum) := by
          rw [intervalIntegral.integral_const]
          simp
        have hcombined : ‖∫ r in (0 : ℝ)..u,
            testedStepVelocityVariation α χ row flow.Φ n s N i j t Z r‖ ≤
            u * (predictionSource α χ row N i j Z + Cstep * Ssum) :=
          hnorm_int.trans (hmono.trans_eq hconst_int)
        have hnonneg_rhs : 0 ≤ predictionSource α χ row N i j Z + Cstep * Ssum :=
          add_nonneg hsource_nn (mul_nonneg hCstep_nn hSsum_nn)
        calc ‖∫ r in (0 : ℝ)..u,
              testedStepVelocityVariation α χ row flow.Φ n s N i j t Z r‖ / u
            ≤ (u * (predictionSource α χ row N i j Z + Cstep * Ssum)) / u :=
              div_le_div_of_nonneg_right hcombined hupos.le
          _ = predictionSource α χ row N i j Z + Cstep * Ssum := by
              field_simp [hupos.ne']
    calc ‖velocity (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z)‖ +
          ‖position (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z)‖ / u
        ≤ (predictionSource α χ row N i j Z + Cstep * Ssum) +
            (predictionSource α χ row N i j Z + Cstep * Ssum) :=
          add_le_add hvel_norm hpos_norm
      _ = 2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := by ring
  have hSsum_eq : Ssum =
      (∑ k ∈ I, J k * delta k) + (∑ k ∈ I, J k) * tau := by
    dsimp [Ssum]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hrow_eq : (∑ k ∈ I, J k) = predictionRowSum
      (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i := by
    rfl
  have hfinish : 2 * (predictionSource α χ row N i j Z + Cstep * Ssum) ≤
      K * (predictionSource α χ row N i j Z +
        (∑ k ∈ I, J k * delta k) +
        (predictionRowSum
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i) * tau) := by
    have hSnn' : 0 ≤ (∑ k ∈ I, J k * delta k) + (∑ k ∈ I, J k) * tau := by
      rw [← hSsum_eq]; exact hSsum_nn
    have htotal_nn : 0 ≤ predictionSource α χ row N i j Z +
        (∑ k ∈ I, J k * delta k) + (∑ k ∈ I, J k) * tau := by
      have hrowtau_nn : 0 ≤ (∑ k ∈ I, J k) * tau :=
        mul_nonneg (by simpa [hrow_eq] using hrow_nn) htau_nonneg
      linarith [hsource_nn, hSdelta_nn, hrowtau_nn]
    have hK1 : 2 ≤ K := le_max_left 2 (2 * Cstep)
    have hK2 : 2 * Cstep ≤ K := le_max_right 2 (2 * Cstep)
    have hA := mul_le_mul_of_nonneg_right hK1 hsource_nn
    have hB := mul_le_mul_of_nonneg_right hK2 hSsum_nn
    rw [hSsum_eq] at hB
    rw [hSsum_eq, ← hrow_eq]
    nlinarith [hA, hB]
  calc variationSize (testedVariation α χ row flow.Φ n s N i j i (t + 1) u Z) u
      ≤ 2 * (predictionSource α χ row N i j Z + Cstep * Ssum) := hvariation
    _ ≤ K * (predictionSource α χ row N i j Z +
        (∑ k ∈ I, J k * delta k) +
        (predictionRowSum
          (fun k p => predictionJ row N (signB row N) flow.Φ s k p Z) I i) * tau) := by
        simpa [hrow_eq] using hfinish

end RieszChaos.ProofsB.S5Additive
