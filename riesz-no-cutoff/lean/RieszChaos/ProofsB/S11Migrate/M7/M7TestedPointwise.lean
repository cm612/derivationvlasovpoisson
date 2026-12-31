module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly
public import RieszChaos.ProofsB.S5.Tested.TestedVariationDefs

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

/-- Derivative forcing of one `mathcalTs` tested update. -/
noncomputable def m7TestedStepDerivVariationTs (α T : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (r : ℝ) : Pos :=
  (1 / (N : ℝ)) • ∑ k ∈ predictionIndexSet i j,
    fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
      (position (testedPath α χ row Φ n s N i j i t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z),
        velocity (testedPath α χ row Φ n s N i j i t r Z -
          backgroundPath α χ row Φ n s N i j n k r Z))
      (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z),
        velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
          backgroundVariationTs α T χ row Φ n s N i j n k r Z))

/-- Velocity component of `mathcalTs` on the next tested update, written as
its boundary value plus the integral of the derivative forcing. -/
noncomputable def m7TestedStepVelocityVariationTs (α T : ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (t : ℕ) (Z : Config N) (v : ℝ) : Pos :=
  testedStepBoundary α χ row N i j Z +
    ∫ r in (0 : ℝ)..v, m7TestedStepDerivVariationTs α T χ row Φ n s N i j t Z r

lemma norm_m7TestedStepDerivVariationTs_le
    {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {t : ℕ} {Z : Config N} {delta : Fin N → ℝ} {tau : ℝ}
    (hN : 1 ≤ N)
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) (htau_nonneg : 0 ≤ tau)
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariationTs α T χ row Φ n s N i j n k r Z) r ≤ delta k)
    (htau_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariationTs α T χ row Φ n s N i j i t r Z) r ≤ tau)
    {Cq : ℝ} (hCq0 : 0 ≤ Cq)
    (hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        Cq * (predictionM row N (signB row N) Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
            (predictionRho row N (signB row N) W *
              predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) * ‖v₂‖))
    {r : ℝ} (hr0 : 0 < r) (hrH : r ≤ signH row N) :
    ‖m7TestedStepDerivVariationTs α T χ row Φ n s N i j t Z r‖ ≤
      (1 / (N : ℝ)) * Cq *
        ∑ k ∈ predictionIndexSet i j,
          testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  have hrIcc : r ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hr0.le, hrH⟩
  have hvar_rel : ∀ k ∈ I,
      variationSize (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z) r ≤ tau + delta k := by
    intro k hk
    have hsub := variationSize_sub_le'
      (testedVariationTs α T χ row Φ n s N i j i t r Z)
      (backgroundVariationTs α T χ row Φ n s N i j n k r Z) hr0.le
    have h1 := htau_bounds r hrIcc
    have h2 := hdelta_bounds k hk r hrIcc
    exact hsub.trans (add_le_add h1 h2)
  have hnorm_v : ∀ k ∈ I,
      ‖velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ ≤ tau + delta k := by
    intro k hk
    have h := hvar_rel k hk
    unfold variationSize at h
    have hnn : 0 ≤ ‖position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ / r :=
      div_nonneg (norm_nonneg _) hr0.le
    exact (le_add_of_nonneg_right hnn).trans h
  have hnorm_x : ∀ k ∈ I,
      ‖position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ ≤ r * (tau + delta k) := by
    intro k hk
    have h := hvar_rel k hk
    unfold variationSize at h
    have hnn : 0 ≤ ‖velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ := norm_nonneg _
    have hdiv : ‖position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ / r ≤ tau + delta k :=
      (le_add_of_nonneg_left hnn).trans h
    have hmul := mul_le_mul_of_nonneg_right hdiv hr0.le
    have hcancel : ‖position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ / r * r =
        ‖position (testedVariationTs α T χ row Φ n s N i j i t r Z -
        backgroundVariationTs α T χ row Φ n s N i j n k r Z)‖ := by
      field_simp [hr0.ne']
    rw [hcancel] at hmul
    simpa [mul_comm] using hmul
  have hterm : ∀ k ∈ I,
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z),
            velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z))‖ ≤
        Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
    intro k hk
    let Y : Pos := testedStepRelPos α χ row Φ n s N i j t Z k r
    let W : Pos := testedStepRelVel α χ row Φ n s N i j t Z k r
    let Tx : Pos := position (testedVariationTs α T χ row Φ n s N i j i t r Z -
      backgroundVariationTs α T χ row Φ n s N i j n k r Z)
    let Tv : Pos := velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
      backgroundVariationTs α T χ row Φ n s N i j n k r Z)
    let Ma : ℝ := predictionM row N (signB row N) Y W
    let Ja : ℝ :=
      (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
        (predictionRho row N (signB row N) W *
          predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ)))
    have h := hCq Y W Tx Tv
    have hMnn : 0 ≤ Ma := predictionM_nonneg row hN (signB_pos' row hN) Y W
    have hJKnn : 0 ≤ Ja := by
      dsimp [Ja]
      apply div_nonneg
      · split_ifs <;> norm_num
      · apply mul_nonneg
        · exact (predictionRho_pos row N (signB row N) W
            (predictionTheta_pos row hN (signB_pos' row hN))).le
        · exact Real.rpow_nonneg (predictionRadius_pos row hN (signB_pos' row hN) W).le _
    have hx : ‖Tx‖ ≤ r * (tau + delta k) := by simpa [Tx] using hnorm_x k hk
    have hv : ‖Tv‖ ≤ tau + delta k := by simpa [Tv] using hnorm_v k hk
    have hτδ : 0 ≤ tau + delta k := add_nonneg htau_nonneg (hdelta_nonneg k hk)
    have h1 : Ma * ‖Tx‖ ≤ (r * Ma) * (tau + delta k) := by
      calc Ma * ‖Tx‖ ≤ Ma * (r * (tau + delta k)) :=
            mul_le_mul_of_nonneg_left hx hMnn
        _ = (r * Ma) * (tau + delta k) := by ring
    have h2 : Ja * ‖Tv‖ ≤ Ja * (tau + delta k) :=
      mul_le_mul_of_nonneg_left hv hJKnn
    have hsum := add_le_add h1 h2
    have hsum' : Ma * ‖Tx‖ + Ja * ‖Tv‖ ≤ (r * Ma + Ja) * (tau + delta k) := by
      calc Ma * ‖Tx‖ + Ja * ‖Tv‖ ≤ (r * Ma) * (tau + delta k) + Ja * (tau + delta k) := hsum
        _ = (r * Ma + Ja) * (tau + delta k) := by ring
    have hmul := mul_le_mul_of_nonneg_left hsum' hCq0
    have hgoal : Cq * (Ma * ‖Tx‖ + Ja * ‖Tv‖) ≤
        Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
      have hrhs : (r * Ma + Ja) * (tau + delta k) =
          testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
        simp [testedStepCoeffA, Ma, Ja, Y, W]
      calc Cq * (Ma * ‖Tx‖ + Ja * ‖Tv‖)
          ≤ Cq * ((r * Ma + Ja) * (tau + delta k)) := hmul
        _ = Cq * (testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k)) := by
            rw [hrhs]
        _ = Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by ring
    have h' : ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (Tx, Tv)‖ ≤ Cq * (Ma * ‖Tx‖ + Ja * ‖Tv‖) := by
      simpa [Ma, Ja] using h
    exact h'.trans hgoal
  -- assemble the finite sum
  have hsum_le :
      ‖∑ k ∈ I,
        fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z),
            velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z))‖ ≤
        ∑ k ∈ I, Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
    have hns := norm_sum_le (s := I) (f := fun k =>
      fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
        (testedStepRelPos α χ row Φ n s N i j t Z k r,
          testedStepRelVel α χ row Φ n s N i j t Z k r)
        (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
            backgroundVariationTs α T χ row Φ n s N i j n k r Z),
          velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
            backgroundVariationTs α T χ row Φ n s N i j n k r Z)))
    exact hns.trans (Finset.sum_le_sum hterm)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hunfold : m7TestedStepDerivVariationTs α T χ row Φ n s N i j t Z r =
      (1 / (N : ℝ)) • ∑ k ∈ I,
        fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z),
            velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z)) := by
    unfold m7TestedStepDerivVariationTs
    rfl
  rw [hunfold, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
  have hsumfactor :
      ∑ k ∈ I, Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) =
        Cq * ∑ k ∈ I, testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc (1 / (N : ℝ)) * ‖∑ k ∈ I, fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z),
            velocity (testedVariationTs α T χ row Φ n s N i j i t r Z -
              backgroundVariationTs α T χ row Φ n s N i j n k r Z))‖
      ≤ (1 / (N : ℝ)) *
          ∑ k ∈ I, Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hNpos).le
    _ = (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
        rw [hsumfactor]
        ring


end RieszChaos.ProofsB.S11Migrate.M7
