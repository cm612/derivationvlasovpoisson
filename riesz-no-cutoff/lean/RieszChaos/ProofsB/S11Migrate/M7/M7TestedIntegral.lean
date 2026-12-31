module

public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedPointwise
public import RieszChaos.ProofsB.S5.Tested.KernelComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S5Additive

theorem norm_integral_m7TestedStepDerivVariationTs_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    (flow : IndependentVlasovFlow α T f)
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {t : ℕ} {Z : Config N} {delta : Fin N → ℝ} {tau : ℝ}
    (hN : 1 ≤ N)
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) (htau_nonneg : 0 ≤ tau)
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row flow.Φ n s N i j n k r Z) r ≤ delta k)
    (htau_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row flow.Φ n s N i j i t r Z) r ≤ tau)
    {Cq : ℝ} (hCq0 : 0 ≤ Cq)
    (hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        Cq * (predictionM row N (signB row N) Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
            (predictionRho row N (signB row N) W *
              predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) * ‖v₂‖))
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
      (m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z) volume (0 : ℝ) (signH row N)) :
    ∀ v ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖∫ r in (0 : ℝ)..v, m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤
        (Cq * max KM 4) * ∑ k ∈ predictionIndexSet i j,
          predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  let H : ℝ := signH row N
  have hHpos : 0 < H := signH_pos'' row hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ H := by
    have h := (signBPrime_le_signB_le_signH row hrow hN).2
    simpa [H] using h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let K0 : ℝ := max KM 4
  have hK0nn : 0 ≤ K0 := le_trans hKM (le_max_left _ _)
  let C : ℝ := Cq * K0
  intro v hv
  have hvH : v ≤ H := by simpa [H] using hv.2
  have hsub_int : IntervalIntegrable
      (m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z) volume (0 : ℝ) v := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mpr ?_
    exact hGint.1.mono_set (Set.Ioc_subset_Ioc_right hvH)
  have hnorm_int :
      ‖∫ r in (0 : ℝ)..v, m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤
        ∫ r in (0 : ℝ)..v, ‖m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ :=
    intervalIntegral.norm_integral_le_integral_norm hv.1
  have hnormGint : IntervalIntegrable
      (fun r => ‖m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖) volume (0 : ℝ) v :=
    hsub_int.norm
  -- the pointwise majorant function
  let major : ℝ → ℝ := fun r =>
    (1 / (N : ℝ)) * Cq *
      ∑ k ∈ I, testedStepCoeffA α χ row flow.Φ n s N i j t Z k r * (tau + delta k)
  have hmajor_int : IntervalIntegrable major volume (0 : ℝ) v := by
    have hsum_int : IntervalIntegrable
        (fun r => ∑ k ∈ I,
          testedStepCoeffA α χ row flow.Φ n s N i j t Z k r * (tau + delta k))
        volume (0 : ℝ) v := by
      have hsum := IntervalIntegrable.sum (ε := ℝ) I (fun k hk => by
        have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
        have hkint : IntervalIntegrable
            (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r)
            volume (0 : ℝ) v := by
          refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mpr ?_
          exact (hIntA k hk').1.mono_set (Set.Ioc_subset_Ioc_right hvH)
        exact hkint.mul_const (tau + delta k))
      simpa only [Finset.sum_fn] using hsum
    exact hsum_int.const_mul _
  have hpoint : ∀ r ∈ Set.Ioo (0 : ℝ) v,
      ‖m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ ≤ major r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hrH : r ≤ H := le_trans hr.2.le hvH
    have h := norm_m7TestedStepDerivVariationTs_le (α := α) (χ := χ) (row := row)
      (Φ := flow.Φ) (n := n) (s := s) (N := N) (i := i) (j := j) (t := t) (Z := Z)
      (delta := delta) (tau := tau) hN hdelta_nonneg htau_nonneg hdelta_bounds htau_bounds
      hCq0 hCq hr0 (by simpa [H] using hrH)
    simpa [major, I, H] using h
  have hmono :
      (∫ r in (0 : ℝ)..v, ‖m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖) ≤
        ∫ r in (0 : ℝ)..v, major r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hv.1 hnormGint hmajor_int ?_
    intro r hr
    exact hpoint r hr
  have hCoeffInt : ∀ k ∈ I, IntervalIntegrable
      (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) volume (0 : ℝ) v := by
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mpr ?_
    exact (hIntA k hk').1.mono_set (Set.Ioc_subset_Ioc_right hvH)
  have hmajor_eq :
      (∫ r in (0 : ℝ)..v, major r) =
        (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, (∫ r in (0 : ℝ)..v,
              testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k) := by
    dsimp [major]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k hk
      have h1 : (fun r => testedStepCoeffA α χ row flow.Φ n s N i j t Z k r * (tau + delta k)) =
          fun r => (tau + delta k) * testedStepCoeffA α χ row flow.Φ n s N i j t Z k r := by
        funext r; ring
      rw [h1, intervalIntegral.integral_const_mul]
      ring
    · intro k hk
      exact (hCoeffInt k hk).mul_const (tau + delta k)
  have hJk : ∀ k ∈ I,
      predictionJ row N (signB row N) flow.Φ s i k Z =
        (1 / (N : ℝ)) * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k) := by
    intro k hk
    have hkI : k ∈ predictionIndexSet i j := by simpa [I] using hk
    have hki : i ≠ k := by
      have hkne := (mem_predictionIndexSet.mp hkI).1
      exact Ne.symm hkne
    exact predictionJ_eq_kernel_of_ne row N (signB row N) flow.Φ s i k Z hki
  have hker_bound : ∀ k ∈ I,
      (∫ r in (0 : ℝ)..v,
          testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) ≤
        K0 * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k) := by
    intro k hk
    have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
    have hkern := predictionCoeff_integral_le_JKernel (row := row)
      hrow hd hN hlpos hlh flow.Φ s i k Z
      (fun r => testedStepRelPos α χ row flow.Φ n s N i j t Z k r)
      (fun r => testedStepRelVel α χ row flow.Φ n s N i j t Z k r)
      (fun r => testedStepIndPos flow.Φ s N i k Z r)
      (fun r => testedStepIndVel flow.Φ s N i k Z r)
      (fun _ => rfl) (fun _ => rfl) hKM
      (fun r hr => hMcomp k hk' r hr)
      (fun r hr => hBhi k hk' r hr)
      (fun r hr => hBlo k hk' r hr)
      (fun r hr => hYclose k hk' r hr)
      (hIntA k hk')
      (hIntI k hk')
      (by simpa [H] using hv)
    change (∫ r in (0 : ℝ)..v,
      testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) ≤
        K0 * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k)
    exact hkern
  have hsum_bound :
      (∑ k ∈ I, (∫ r in (0 : ℝ)..v,
          testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k)) ≤
        K0 * ∑ k ∈ I,
          predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k) * (tau + delta k) := by
    have h1 : ∀ k ∈ I,
        (∫ r in (0 : ℝ)..v, testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k) ≤
          (K0 * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k)) *
            (tau + delta k) := by
      intro k hk
      have hk' : k ∈ predictionIndexSet i j := by simpa [I] using hk
      exact mul_le_mul_of_nonneg_right (hker_bound k hk)
        (add_nonneg htau_nonneg (hdelta_nonneg k hk'))
    have hs : (∑ k ∈ I, (∫ r in (0 : ℝ)..v,
          testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k)) ≤
        ∑ k ∈ I, (K0 * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k)) *
          (tau + delta k) := Finset.sum_le_sum h1
    have hfactor : (∑ k ∈ I,
          (K0 * predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k)) *
            (tau + delta k)) =
        K0 * ∑ k ∈ I, predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k) *
          (tau + delta k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk; ring
    exact hs.trans (le_of_eq hfactor)
  have hsum_J :
      (∑ k ∈ I,
          predictionJKernel row N (signB row N) flow.Φ s (Z i) (Z k) * (tau + delta k)) =
        (N : ℝ) * ∑ k ∈ I,
          predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hJk k hk]
    field_simp [hNpos.ne']
  have hNinv : (1 / (N : ℝ)) = (N : ℝ)⁻¹ := by ring
  have hfinal :
      (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, (∫ r in (0 : ℝ)..v,
            testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k) ≤
        C * ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
    have hcoefnonneg : 0 ≤ (1 / (N : ℝ)) * Cq :=
      mul_nonneg (one_div_pos.mpr hNpos).le hCq0
    have hbound' :
        (∑ k ∈ I, (∫ r in (0 : ℝ)..v,
          testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k)) ≤
          K0 * ((N : ℝ) * ∑ k ∈ I,
            predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k)) := by
      simpa [hsum_J] using hsum_bound
    have hstep := mul_le_mul_of_nonneg_left hbound' hcoefnonneg
    calc (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, (∫ r in (0 : ℝ)..v,
            testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k)
        ≤ (1 / (N : ℝ)) * Cq *
          (K0 * ((N : ℝ) * ∑ k ∈ I,
            predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k))) := hstep
      _ = C * ∑ k ∈ I, predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
          dsimp [C]
          field_simp [hNpos.ne']
  calc ‖∫ r in (0 : ℝ)..v, m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖
      ≤ ∫ r in (0 : ℝ)..v, ‖m7TestedStepDerivVariationTs α T χ row flow.Φ n s N i j t Z r‖ := hnorm_int
    _ ≤ ∫ r in (0 : ℝ)..v, major r := hmono
    _ = (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, (∫ r in (0 : ℝ)..v,
            testedStepCoeffA α χ row flow.Φ n s N i j t Z k r) * (tau + delta k) := hmajor_eq
    _ ≤ (Cq * max KM 4) * ∑ k ∈ predictionIndexSet i j,
          predictionJ row N (signB row N) flow.Φ s i k Z * (tau + delta k) := by
        simpa [C, K0] using hfinal

end RieszChaos.ProofsB.S11Migrate.M7
