module

public import CoulombCutoff.Long.S5Paths.PartnerMaskAux
public import CoulombCutoff.Long.S5Paths.SlowPartners

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- The nonnegative low-speed impulse on a prefix is controlled by the original full-window
quantity in the partner hypothesis. -/
theorem partner_low_prefix_le {N : ℕ} (pd : PathData N) (Z₀ : Config N)
    (hΦ : IsParticleFlow pd.Kε pd.Φ) (hχ : IsCutoffProfile pd.χ)
    {ω C₀ : ℝ} (hK : IsCutoffKernel ω (cutoffScale pd.β N) C₀ pd.Kε)
    (j : Fin N) {U H a LJ ts s : ℝ} (hs : 0 ≤ s) (hprefix : a + s ≤ min (a + LJ) ts) :
    (∑ k ∈ Finset.univ.erase j,
      ∫ r in a..(a+s),
        if ‖(pd.Φ r Z₀ j).2 - (pd.Φ r Z₀ k).2‖ < (rangeOf pd.β).Vcut N H U then
          (N : ℝ)⁻¹ * ‖pd.Kε ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1) -
            farKernelLong pd.χ pd.Kε ((rangeOf pd.β).bsc N) ((pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1)‖
        else 0) ≤ pd.impulseBelowV Z₀ U H a LJ ts j := by
  rw [PathData.impulseBelowV_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let b := (rangeOf pd.β).bsc N
  let V := (rangeOf pd.β).Vcut N H U
  let X (r : ℝ) := (pd.Φ r Z₀ j).1 - (pd.Φ r Z₀ k).1
  let W (r : ℝ) := ‖(pd.Φ r Z₀ j).2 - (pd.Φ r Z₀ k).2‖
  let F (r : ℝ) := (N : ℝ)⁻¹ * ‖pd.Kε (X r) - farKernelLong pd.χ pd.Kε b (X r)‖
  let P : Set ℝ := {r | W r < V}
  have hcΦ (i : Fin N) : Continuous (fun r => pd.Φ r Z₀ i) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) i).continuousAt)
  have hcX : Continuous X := (continuous_fst.comp (hcΦ j)).sub (continuous_fst.comp (hcΦ k))
  have hcW : Continuous W := ((continuous_snd.comp (hcΦ j)).sub (continuous_snd.comp (hcΦ k))).norm
  have hcF : Continuous F := by
    have hcK := hK.continuous.comp hcX
    have hcχ := hχ.contDiff.continuous.comp
      (((continuous_const.mul hcX.norm).div_const b) : Continuous (fun r => 2 * ‖X r‖ / b))
    unfold F farKernelLong
    exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
  have hP : MeasurableSet P := measurableSet_lt hcW.measurable measurable_const
  have hint := partner_intervalIntegrable_indicator hcF hP a (min (a + LJ) ts)
  have hF0 (r : ℝ) : 0 ≤ P.indicator F r := Set.indicator_nonneg
    (fun _ _ => by dsimp [F]; positivity) _
  change (∫ r in a..(a+s), if W r < V then F r else 0) ≤
    ∫ r in a..(min (a + LJ) ts), if W r < V then F r else 0
  change (∫ r in a..(a+s), P.indicator F r) ≤ ∫ r in a..(min (a + LJ) ts), P.indicator F r
  exact intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hs) hprefix
    (Filter.Eventually.of_forall hF0) hint

end CoulombCutoff
