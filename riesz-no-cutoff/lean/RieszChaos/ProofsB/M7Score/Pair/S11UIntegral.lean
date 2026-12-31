module

public import RieszChaos.ProofsB.S11.OneRow.OneRowGood

public import RieszChaos.ProofsB.S10.Corrected.Defs

public import RieszChaos.ProofsB.Cut.CutMicroRows

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs

public import RieszChaos.ProofsB.M7Score.Pair.S11Terms

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- `u ↦ (a+u)^r` is interval integrable on `[0,h]` for `a > 0`. -/
lemma m7sc_intervalIntegrable_rpow_add {a h r : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    IntervalIntegrable (fun u : ℝ => (a + u) ^ r) volume 0 h := by
  have hcont : ContinuousOn (fun u : ℝ => (a + u) ^ r) (Set.uIcc 0 h) := by
    refine ContinuousOn.rpow_const ((continuous_const.add continuous_id).continuousOn) ?_
    intro u hu
    left
    rw [Set.uIcc_of_le hh] at hu
    have hu0 : 0 ≤ u := hu.1
    have : 0 < a + u := by linarith
    exact this.ne'
  exact hcont.intervalIntegrable

/-- Offset-integrated bound for the `sourceRow` term of a pair. -/
lemma m7sc_sourceRow_uIntegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {η0 C : ℝ}
    (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hInner : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z))
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
        (if u ≤ 40 * signm row N then (1 : ℝ) else 0)) :
    (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z))
        ∂(productLaw f s N)) ≤
    1640 * C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      signB row N ^ (1 + (row.d : ℝ)) * signm row N ^ 2 := by
  have hh : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hR : 0 ≤ signRstar row N := (lengthScale_pos (row.Rstar : ℝ) hN).le
  have hm : 0 ≤ signm row N := (signm_pos row hN).le
  have hRm : signRstar row N ≤ signm row N := signRstar_le_signm row hrow hN
  have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) := Real.rpow_nonneg hR _
  have hBd : 0 ≤ signB row N ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hNpow : 0 ≤ (N : ℝ) ^ (2 * η0) := Real.rpow_nonneg (by positivity) _
  let Cfac : ℝ := C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
    signB row N ^ (1 + (row.d : ℝ))
  have hCfac : 0 ≤ Cfac := by dsimp [Cfac]; positivity
  let g : ℝ → ℝ := fun u => Cfac * ((u + signRstar row N) *
    (if u ≤ 40 * signm row N then (1 : ℝ) else 0))
  have hg_int : IntervalIntegrable g volume 0 (signH row N) := by
    unfold g
    exact (intervalIntegrable_u_add_indicator hh hR).const_mul Cfac
  have hg0 : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ g u := by
    intro u hu
    dsimp [g]
    refine mul_nonneg hCfac (mul_nonneg ?_ ?_)
    · linarith [hu.1, hR]
    · split_ifs <;> norm_num
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              sourceRow α χ row N i j Z))
        ∂(productLaw f s N)) ≤ g u := by
    intro u hu
    have h := hInner u hu
    have heq : g u = C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) * signB row N ^ (1 + (row.d : ℝ)) *
        (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
      dsimp [g, Cfac]; ring
    rwa [heq]
  have hstep := intervalIntegral_le_of_pointwise_le hh hle hg0 hg_int
  have hgval : (∫ u in (0 : ℝ)..(signH row N), g u) =
      Cfac * ∫ u in (0 : ℝ)..(signH row N),
        (u + signRstar row N) * (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
  have hind := intervalIntegral_u_add_indicator_le hh hR hRm hm
  calc (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                sourceRow α χ row N i j Z))
          ∂(productLaw f s N))
      ≤ ∫ u in (0 : ℝ)..(signH row N), g u := hstep
    _ = Cfac * ∫ u in (0 : ℝ)..(signH row N),
          (u + signRstar row N) * (if u ≤ 40 * signm row N then (1 : ℝ) else 0) := hgval
    _ ≤ Cfac * (1640 * signm row N ^ 2) :=
        mul_le_mul_of_nonneg_left hind hCfac
    _ = 1640 * C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          signB row N ^ (1 + (row.d : ℝ)) * signm row N ^ 2 := by
        dsimp [Cfac]; ring

/-- Offset-integrated bound for the `softJ` term of a pair. -/
lemma m7sc_softJ_uIntegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {C0 η0 C : ℝ}
    (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hInner : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              softJ α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) *
        ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
          (N : ℝ)⁻¹)) :
    (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              softJ α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤
    2 * C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
      (signH row N) ^ 2 *
      ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
        (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹) := by
  have hh : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hR : 0 ≤ signRstar row N := (lengthScale_pos (row.Rstar : ℝ) hN).le
  have hRh : signRstar row N ≤ signH row N := signRstar_le_signH row hrow hN
  have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) := Real.rpow_nonneg hR _
  have hbr0 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹ := by
    have h1 : 0 ≤ (signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) := by
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (signBPrime_pos' row hN).le _)
    have h2 : 0 ≤ (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) := by
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (signB_pos' row hN).le _)
    have h3 : 0 ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  have hNpow : 0 ≤ (N : ℝ) ^ (2 * η0) := Real.rpow_nonneg (by positivity) _
  let Cfac : ℝ := C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
    ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
      (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  have hCfac : 0 ≤ Cfac := by dsimp [Cfac]; positivity
  let g : ℝ → ℝ := fun u => Cfac * (u + signRstar row N)
  have hg_int : IntervalIntegrable g volume 0 (signH row N) := by
    have hcont : Continuous (fun u : ℝ => Cfac * (u + signRstar row N)) :=
      (continuous_id.add continuous_const).const_mul Cfac
    exact hcont.continuousOn.intervalIntegrable
  have hg0 : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ g u := by
    intro u hu
    dsimp [g]
    exact mul_nonneg hCfac (by linarith [hu.1, hR])
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              softJ α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤ g u := by
    intro u hu
    have h := hInner u hu
    have heq : g u = C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (u + signRstar row N) *
        ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
      dsimp [g, Cfac]; ring
    rwa [heq]
  have hstep := intervalIntegral_le_of_pointwise_le hh hle hg0 hg_int
  have hgval : (∫ u in (0 : ℝ)..(signH row N), g u) =
      Cfac * ∫ u in (0 : ℝ)..(signH row N), (u + signRstar row N) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
  have hind : (∫ u in (0 : ℝ)..(signH row N), (u + signRstar row N)) ≤
      2 * (signH row N) ^ 2 :=
    intervalIntegral_u_add_le hh hR hRh
  calc (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                softJ α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N))
      ≤ ∫ u in (0 : ℝ)..(signH row N), g u := hstep
    _ = Cfac * ∫ u in (0 : ℝ)..(signH row N), (u + signRstar row N) := hgval
    _ ≤ Cfac * (2 * (signH row N) ^ 2) := mul_le_mul_of_nonneg_left hind hCfac
    _ = 2 * C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
          (signH row N) ^ 2 *
          ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
            (N : ℝ)⁻¹) := by
        dsimp [Cfac]; ring

/-- Offset-integrated bound for the bare-force term of a pair. -/
lemma m7sc_bare_uIntegral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {C0 η0 η1 C Cr : ℝ}
    (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hCr : 0 ≤ Cr)
    (hInner : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              trpredBare α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ))
    (hRpowBd : (∫ u in (0 : ℝ)..(signH row N),
        (signA row N + u) ^ (-1 + (row.d : ℝ))) ≤
      Cr * (N : ℝ) ^ η1 * (signH row N) ^ (row.d : ℝ)) :
    (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              trpredBare α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤
    C * Cr * (N : ℝ) ^ (2 * η0 + η1) * signRstar row N ^ (row.d : ℝ) *
      (signH row N) ^ (row.d : ℝ) / (N : ℝ) := by
  have hh : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hR : 0 ≤ signRstar row N := (lengthScale_pos (row.Rstar : ℝ) hN).le
  have hRd : 0 ≤ signRstar row N ^ (row.d : ℝ) := Real.rpow_nonneg hR _
  have hA : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hNpow : 0 ≤ (N : ℝ) ^ (2 * η0) := Real.rpow_nonneg (by positivity) _
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  let Cfac : ℝ := C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) / (N : ℝ)
  have hCfac : 0 ≤ Cfac := by dsimp [Cfac]; positivity
  let g : ℝ → ℝ := fun u => Cfac * ((signA row N + u) ^ (-1 + (row.d : ℝ)))
  have hg_int : IntervalIntegrable g volume 0 (signH row N) := by
    unfold g
    exact (m7sc_intervalIntegrable_rpow_add (a := signA row N) hA hh).const_mul Cfac
  have hg0 : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ g u := by
    intro u hu
    dsimp [g]
    exact mul_nonneg hCfac (Real.rpow_nonneg (by linarith [hA, hu.1]) _)
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N,
        goodIndRow α T f χ row flow s N Z *
          ((1 - transEta χ row N u * switchCij χ row N i j Z) *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              trpredBare α f χ row N flow.Φ s n i j Z C0))
        ∂(productLaw f s N)) ≤ g u := by
    intro u hu
    have h := hInner u hu
    have heq : g u = C * (N : ℝ) ^ (2 * η0) * signRstar row N ^ (row.d : ℝ) *
        (signA row N + u) ^ (-1 + (row.d : ℝ)) / (N : ℝ) := by
      dsimp [g, Cfac]; ring
    rwa [heq]
  have hstep := intervalIntegral_le_of_pointwise_le hh hle hg0 hg_int
  have hgval : (∫ u in (0 : ℝ)..(signH row N), g u) =
      Cfac * ∫ u in (0 : ℝ)..(signH row N),
        (signA row N + u) ^ (-1 + (row.d : ℝ)) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
  calc (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                trpredBare α f χ row N flow.Φ s n i j Z C0))
          ∂(productLaw f s N))
      ≤ ∫ u in (0 : ℝ)..(signH row N), g u := hstep
    _ = Cfac * ∫ u in (0 : ℝ)..(signH row N),
          (signA row N + u) ^ (-1 + (row.d : ℝ)) := hgval
    _ ≤ Cfac * (Cr * (N : ℝ) ^ η1 * (signH row N) ^ (row.d : ℝ)) :=
        mul_le_mul_of_nonneg_left hRpowBd hCfac
    _ = C * Cr * (N : ℝ) ^ (2 * η0 + η1) * signRstar row N ^ (row.d : ℝ) *
          (signH row N) ^ (row.d : ℝ) / (N : ℝ) := by
        dsimp [Cfac]
        have hpow : (N : ℝ) ^ (2 * η0) * (N : ℝ) ^ η1 =
            (N : ℝ) ^ (2 * η0 + η1) := by
          rw [← Real.rpow_add hNpos]
        rw [← hpow]
        ring

end RieszChaos.ProofsB.S11
