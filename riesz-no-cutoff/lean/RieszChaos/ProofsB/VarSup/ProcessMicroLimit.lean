module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The microscopic smallness bound controls the correction and its residual
uniformly in time, along any positive cutoff sequence tending to zero. -/
theorem varSup_process_micro_limit {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (S : (n : ℕ) → ℝ → Config n → Config n) (P : (n : ℕ) → ℝ → ConfigObservable n)
    (hsm : ∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R))
    (hi : ∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
      MicroIntegrable T f (S N) (P N R)
        (fun r z z' => bKernel (linearisedKernel α f) r z z' -
          bKernel (regularisedLinearisedKernel α χ R f) r z z') s)
    (hlim : Tendsto (fun R : ℝ => limsup
      (fun N : ℕ => microSubcriticalSupremum α T f χ S P N R) atTop)
      (𝓝[>] 0) (𝓝 0))
    {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝[>] 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ n in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ z, |P n (R r) s z| ≤ ε) ∧
        (∫⁻ z, ENNReal.ofReal
          |varSupProcessMicro α T f χ (R r) (S n) (P n (R r)) s z|
          ∂productLaw f s n) ≤ ENNReal.ofReal ε := by
  have hpos : ∀ᶠ r in atTop, 0 < R r := hR.eventually self_mem_nhdsWithin
  have hlimR := (hlim.comp hR).eventually_lt_const (ENNReal.ofReal_pos.mpr he)
  filter_upwards [hpos, hlimR] with r hr hl
  filter_upwards [eventually_lt_of_limsup_lt hl] with n hn
  intro s hs
  let U := varSupProcessMicro α T f χ (R r) (S n) (P n (R r)) s
  let B := configSupNorm (P n (R r) s)
  let I := configL1Norm f s U
  have hBound : ENNReal.ofReal (B + I) ≤ microSubcriticalSupremum α T f χ S P n (R r) := by
    unfold microSubcriticalSupremum
    exact le_sSup (mem_range_self (⟨s, hs⟩ : Set.Icc (0 : ℝ) T))
  have hε : B + I ≤ ε :=
    (ENNReal.ofReal_le_ofReal_iff he.le).mp (hBound.trans hn.le)
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨C, _, hC⟩ := (hsm n (R r) hr).bounded
  have hUpper : BddAbove (range fun z : Config n => |P n (R r) s z|) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hC s hs' z
  have hB (z : Config n) : |P n (R r) s z| ≤ B := le_csSup hUpper (mem_range_self z)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hI₀ : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hIU : Integrable U (productLaw f s n) := (hi n (R r) s hr hs).2
  refine ⟨fun z => (hB z).trans (le_trans (le_add_of_nonneg_right hI₀) hε), ?_⟩
  have hEq : (∫⁻ z, ENNReal.ofReal |U z| ∂productLaw f s n) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hIU.abs (Eventually.of_forall fun _ => abs_nonneg _)).symm
  change (∫⁻ z, ENNReal.ofReal |U z| ∂productLaw f s n) ≤ ENNReal.ofReal ε
  rw [hEq]
  exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_left hB₀).trans hε)

end RieszChaos.ProofsB
