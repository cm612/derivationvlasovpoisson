module

public import ChaosF.Section9.Proofs.LngABallScale
public import ChaosF.Section9.Proofs.LngABallMean
public import ChaosF.Section9.Proofs.LngCBallRanges
public import ChaosF.Section9.Proofs.LngCLaunchBall

/-! The three launch-ball tests with their prescribed radii. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set Classical

/-- Longer-horizon tube counts imply the launch, secondary, and phase ball counts. -/
theorem lngC_launch_balls : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (P P' : Pm) (D : Block N),
    1 ≤ P.m → 0 < P.C → 10 ^ 11 * P.C ≤ P'.C → P.mc + 3 ≤ P'.mc →
    (∀ i, i ∉ D.O → ‖D.γ 0 i‖ ≤ N) →
    (∀ u ∈ Icc 0 (3 * sc xT N), ∀ i, i ∉ D.O → ‖(D.bar u i).2‖ ≤ 2 * logScale N ^ 2) →
    TubeCounts P D.φ D.t₀ (D.γ 0) D.O (fun _ => True) 1 →
    TubeCounts P D.φ D.t₀ (D.γ 0) D.O (Sec D) (sc xrho N) →
    (∀ u ∈ Icc 0 (3 * sc xT N), ∀ x,
      ((ballCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) u (10 * logScale N * scD N) x).card : ℝ) ≤ P'.Lc N) ∧
    (∀ u ∈ Icc 0 (3 * sc xT N), ∀ x,
      ((ballCount D.φ D.t₀ (D.γ 0) (live D.O (Sec D)) u (100 * sc (xT + xf) N) x).card : ℝ) ≤ P'.Lc N) ∧
    (∀ u ∈ Icc 0 (3 * sc xT N), ∀ x v,
      (((live D.O fun _ => True).filter fun j => ‖(D.bar u j).1 - x‖ ≤ 100 * sc (xT + xD) N ∧
        ‖(D.bar u j).2 - v‖ ≤ 100 * sc xo N).card : ℝ) ≤ P'.Lc N) := by
  obtain ⟨N₀, hN₀⟩ := lngC_ball_ranges
  refine ⟨N₀, ?_⟩
  intro N hlarge hN P P' D hm hp hc hmc hz hv ht htsec
  obtain ⟨hr, hrs, hrp, hU, hUp⟩ := hN₀ N hlarge hN
  obtain ⟨hmean, hmeans, hmeanp⟩ := lngA_ball_mean hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpow : (N : ℝ) ≤ (N : ℝ) ^ P.m := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ N by linarith) hm
  have hpoly (i : Fin N) (hi : i ∉ D.O) : ‖D.γ 0 i‖ ≤ (N : ℝ) ^ P.m := (hz i hi).trans hNpow
  have hlog := st_logScale_one hN
  have hLc : 0 ≤ P.Lc N := mul_nonneg hp.le (pow_nonneg (zero_le_one.trans hlog) _)
  have habsorb (a : ℝ) (ha : a ≤ 10 ^ 11 * logScale N ^ 3) : P.Lc N * a ≤ P'.Lc N :=
    (mul_le_mul_of_nonneg_left ha hLc).trans (lngA_lc_absorb hN P P' hp hc hmc)
  have hvel (u : ℝ) (hu : u ∈ Icc 0 (3 * sc xT N)) (i : Fin N) (hi : i ∉ D.O) :
      ‖(D.bar u i).2‖ ≤ 8 * logScale N ^ 2 :=
    (hv u hu i hi).trans (by nlinarith [sq_nonneg (logScale N)])
  let U := logScale N ^ 2
  let U' := 20 * sc xo N
  have hUpos : 0 < U := by dsimp [U]; positivity
  have hUpPos : 0 < U' := by dsimp [U', sc]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro u hu x
    let r := 10 * logScale N * scD N
    obtain ⟨hlen, hbox⟩ := lngA_ball_scale hN P.m hm (2 * r) U hr.1 hr.2 hU.1 hU.2
    have h := lngC_launch_ball hN P D (fun _ => True) 1 ht hpoly u r U hu
      (by dsimp [r, scD]; positivity) hUpos hlen hbox hp.le zero_le_one (hvel u hu) x
    exact h.trans (habsorb _ hmean)
  · intro u hu x
    let r := 100 * sc (xT + xf) N
    obtain ⟨hlen, hbox⟩ := lngA_ball_scale hN P.m hm (2 * r) U hrs.1 hrs.2 hU.1 hU.2
    have h := lngC_launch_ball hN P D (Sec D) (sc xrho N) htsec hpoly u r U hu
      (by dsimp [r, sc]; positivity) hUpos hlen hbox hp.le (by unfold sc; positivity) (hvel u hu) x
    exact h.trans (habsorb _ hmeans)
  · intro u hu x v
    let r := 100 * sc (xT + xD) N
    obtain ⟨hlen, hbox⟩ := lngA_ball_scale hN P.m hm (2 * r) U' hrp.1 hrp.2 hUp.1 hUp.2
    have h := lngC_launch_phase hN P D ht hpoly u r U' hu (by dsimp [r, sc]; positivity)
      hUpPos hlen hbox hp.le x v
    have hsub : ((live D.O fun _ => True).filter fun j =>
        ‖(D.bar u j).1 - x‖ ≤ r ∧ ‖(D.bar u j).2 - v‖ ≤ 100 * sc xo N) ⊆
        (live D.O fun _ => True).filter (fun j =>
          ‖(D.bar u j).1 - x‖ ≤ r ∧ ‖(D.bar u j).2 - v‖ ≤ 8 * U') := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      have hxo : 0 ≤ sc xo N := by unfold sc; positivity
      exact ⟨hj.1, hj.2.1, hj.2.2.trans (by dsimp [U']; linarith only [hxo])⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h.trans (habsorb _ hmeanp))

end ChaosF.Proofs
