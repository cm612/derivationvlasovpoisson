module

public import RieszChaos.ProofsB.S5.Tested.TestedStep

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

noncomputable def testedStepRelPos (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (k : Fin N) (r : ℝ) : Pos :=
  position (testedPath α χ row Φ n s N i j i t r Z -
    backgroundPath α χ row Φ n s N i j n k r Z)

noncomputable def testedStepRelVel (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (k : Fin N) (r : ℝ) : Pos :=
  velocity (testedPath α χ row Φ n s N i j i t r Z -
    backgroundPath α χ row Φ n s N i j n k r Z)

noncomputable def testedStepIndPos (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (N : ℕ) (i k : Fin N) (Z : Config N) (r : ℝ) : Pos :=
  position (independentRel Φ s r (Z i) (Z k))

noncomputable def testedStepIndVel (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (N : ℕ) (i k : Fin N) (Z : Config N) (r : ℝ) : Pos :=
  velocity (independentRel Φ s r (Z i) (Z k))

noncomputable def testedStepCoeffA (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N)
    (t : ℕ) (Z : Config N) (k : Fin N) (r : ℝ) : ℝ :=
  r * predictionM row N (signB row N)
      (testedStepRelPos α χ row Φ n s N i j t Z k r)
      (testedStepRelVel α χ row Φ n s N i j t Z k r) +
    (if ‖testedStepRelPos α χ row Φ n s N i j t Z k r‖ ≤
        2 * predictionRadius row N (signB row N)
          (testedStepRelVel α χ row Φ n s N i j t Z k r)
      then (1 : ℝ) else 0) /
      (predictionRho row N (signB row N)
          (testedStepRelVel α χ row Φ n s N i j t Z k r) *
        predictionRadius row N (signB row N)
          (testedStepRelVel α χ row Φ n s N i j t Z k r) ^
            (2 - (row.d : ℝ)))

noncomputable def testedStepCoeffI (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) (r : ℝ) : ℝ :=
  r * predictionM row N (signB row N)
      (testedStepIndPos Φ s N i k Z r) (testedStepIndVel Φ s N i k Z r) +
    (if ‖testedStepIndPos Φ s N i k Z r‖ ≤
        3 * predictionRadius row N (signB row N)
          (testedStepIndVel Φ s N i k Z r)
      then (1 : ℝ) else 0) /
      (predictionRho row N (signB row N)
          (testedStepIndVel Φ s N i k Z r) *
        predictionRadius row N (signB row N)
          (testedStepIndVel Φ s N i k Z r) ^ (2 - (row.d : ℝ)))

lemma variationSize_sub_le' (w₁ w₂ : Phase) {r : ℝ} (hr : 0 ≤ r) :
    variationSize (w₁ - w₂) r ≤ variationSize w₁ r + variationSize w₂ r := by
  unfold variationSize
  have hv : ‖velocity (w₁ - w₂)‖ ≤ ‖velocity w₁‖ + ‖velocity w₂‖ := by
    simpa [velocity, sub_eq_add_neg] using norm_sub_le (velocity w₁) (velocity w₂)
  have hx : ‖position (w₁ - w₂)‖ ≤ ‖position w₁‖ + ‖position w₂‖ := by
    simpa [position, sub_eq_add_neg] using norm_sub_le (position w₁) (position w₂)
  have hdiv : ‖position (w₁ - w₂)‖ / r ≤
      (‖position w₁‖ + ‖position w₂‖) / r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · exact div_le_div_of_nonneg_right hx (lt_of_le_of_ne hr (Ne.symm hr0)).le
  calc ‖velocity (w₁ - w₂)‖ + ‖position (w₁ - w₂)‖ / r
      ≤ (‖velocity w₁‖ + ‖velocity w₂‖) +
          (‖position w₁‖ + ‖position w₂‖) / r := add_le_add hv hdiv
    _ = (‖velocity w₁‖ + ‖position w₁‖ / r) +
          (‖velocity w₂‖ + ‖position w₂‖ / r) := by
        rw [add_div]
        ring


lemma norm_testedStepDerivVariation_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {t : ℕ} {Z : Config N} {delta : Fin N → ℝ} {tau : ℝ}
    (hN : 1 ≤ N) (_hij : i ≠ j)
    (hdelta_nonneg : ∀ k ∈ predictionIndexSet i j, 0 ≤ delta k) (htau_nonneg : 0 ≤ tau)
    (hdelta_bounds : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (backgroundVariation α χ row Φ n s N i j n k r Z) r ≤ delta k)
    (htau_bounds : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      variationSize (testedVariation α χ row Φ n s N i j i t r Z) r ≤ tau)
    {Cq : ℝ} (hCq0 : 0 ≤ Cq)
    (hCq : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        Cq * (predictionM row N (signB row N) Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N (signB row N) W then (1 : ℝ) else 0) /
            (predictionRho row N (signB row N) W *
              predictionRadius row N (signB row N) W ^ (2 - (row.d : ℝ))) * ‖v₂‖))
    {r : ℝ} (hr0 : 0 < r) (hrH : r ≤ signH row N) :
    ‖testedStepDerivVariation α χ row Φ n s N i j t Z r‖ ≤
      (1 / (N : ℝ)) * Cq *
        ∑ k ∈ predictionIndexSet i j,
          testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
  classical
  let I : Finset (Fin N) := predictionIndexSet i j
  have hrIcc : r ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hr0.le, hrH⟩
  have hvar_rel : ∀ k ∈ I,
      variationSize (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z) r ≤ tau + delta k := by
    intro k hk
    have hsub := variationSize_sub_le'
      (testedVariation α χ row Φ n s N i j i t r Z)
      (backgroundVariation α χ row Φ n s N i j n k r Z) hr0.le
    have h1 := htau_bounds r hrIcc
    have h2 := hdelta_bounds k hk r hrIcc
    exact hsub.trans (add_le_add h1 h2)
  have hnorm_v : ∀ k ∈ I,
      ‖velocity (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ ≤ tau + delta k := by
    intro k hk
    have h := hvar_rel k hk
    unfold variationSize at h
    have hnn : 0 ≤ ‖position (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ / r :=
      div_nonneg (norm_nonneg _) hr0.le
    exact (le_add_of_nonneg_right hnn).trans h
  have hnorm_x : ∀ k ∈ I,
      ‖position (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ ≤ r * (tau + delta k) := by
    intro k hk
    have h := hvar_rel k hk
    unfold variationSize at h
    have hnn : 0 ≤ ‖velocity (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ := norm_nonneg _
    have hdiv : ‖position (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ / r ≤ tau + delta k :=
      (le_add_of_nonneg_left hnn).trans h
    have hmul := mul_le_mul_of_nonneg_right hdiv hr0.le
    have hcancel : ‖position (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ / r * r =
        ‖position (testedVariation α χ row Φ n s N i j i t r Z -
        backgroundVariation α χ row Φ n s N i j n k r Z)‖ := by
      field_simp [hr0.ne']
    rw [hcancel] at hmul
    simpa [mul_comm] using hmul
  have hterm : ∀ k ∈ I,
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z),
            velocity (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z))‖ ≤
        Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
    intro k hk
    let Y : Pos := testedStepRelPos α χ row Φ n s N i j t Z k r
    let W : Pos := testedStepRelVel α χ row Φ n s N i j t Z k r
    let Tx : Pos := position (testedVariation α χ row Φ n s N i j i t r Z -
      backgroundVariation α χ row Φ n s N i j n k r Z)
    let Tv : Pos := velocity (testedVariation α χ row Φ n s N i j i t r Z -
      backgroundVariation α χ row Φ n s N i j n k r Z)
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
          (position (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z),
            velocity (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z))‖ ≤
        ∑ k ∈ I, Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
    have hns := norm_sum_le (s := I) (f := fun k =>
      fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
        (testedStepRelPos α χ row Φ n s N i j t Z k r,
          testedStepRelVel α χ row Φ n s N i j t Z k r)
        (position (testedVariation α χ row Φ n s N i j i t r Z -
            backgroundVariation α χ row Φ n s N i j n k r Z),
          velocity (testedVariation α χ row Φ n s N i j i t r Z -
            backgroundVariation α χ row Φ n s N i j n k r Z)))
    exact hns.trans (Finset.sum_le_sum hterm)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hunfold : testedStepDerivVariation α χ row Φ n s N i j t Z r =
      (1 / (N : ℝ)) • ∑ k ∈ I,
        fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N (signB row N) p.1 p.2)
          (testedStepRelPos α χ row Φ n s N i j t Z k r,
            testedStepRelVel α χ row Φ n s N i j t Z k r)
          (position (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z),
            velocity (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z)) := by
    unfold testedStepDerivVariation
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
          (position (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z),
            velocity (testedVariation α χ row Φ n s N i j i t r Z -
              backgroundVariation α χ row Φ n s N i j n k r Z))‖
      ≤ (1 / (N : ℝ)) *
          ∑ k ∈ I, Cq * testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hNpos).le
    _ = (1 / (N : ℝ)) * Cq *
          ∑ k ∈ I, testedStepCoeffA α χ row Φ n s N i j t Z k r * (tau + delta k) := by
        rw [hsumfactor]
        ring



end RieszChaos.ProofsB.S5Additive
