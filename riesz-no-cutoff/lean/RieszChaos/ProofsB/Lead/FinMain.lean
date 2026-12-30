module

public import RieszChaos.ProofsB.Lead.FinCond
public import RieszChaos.ProofsB.Lead.IncPath
public import RieszChaos.ProofsB.Lead.IncModulus
public import RieszChaos.ProofsB.Lead.LimMass
public import RieszChaos.ProofsB.Lead.LimCovA
public import RieszChaos.ProofsB.Lead.LimCovB
public import RieszChaos.ProofsB.Lead.LimCovG2
public import RieszChaos.ProofsB.Lead.LimCovG3
public import RieszChaos.ProofsB.Lead.GauFdd

/-! # The leading limits for the exact Coulomb flow (TeX 3367–3369) -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ

namespace RieszChaos.ProofsB

/-- The statement of `exactCoulomb_leading_limits`. -/
theorem fin_leading_limits :
    ∀ (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds),
      0 < σ → σ < 1 / 6 → 0 < T0 → SmoothCutoff χ →
        ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
          ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
            (h : SoftSetup σ T0 χ B f fd),
            ∀ (M : ℝ), 0 < M →
            ∀ (D : ExactCoulombSetup σ T0 χ f),
            ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
              ExactCoulombLeadingLimitConclusion h T M D L := by
  intro σ T0 χ B hσ0 hσ1 hT0 hχ
  have hT := limT_pos B hT0
  have hTT := limT_le_T0 T0 B
  refine fin_cond σ T0 χ B hσ0 hσ1 hT0 hχ
    (fun f fd h D ε hε => lim_mass_scaled h D ε hε)
    (fun f fd h D M ε hM hε => lim_mass_layer h D M hM ε hε)
    (fun f fd h D => ?_) (fun f fd h D M => ?_)
    (fun f fd h D N => (inc_first_measurable D hTT N).aemeasurable)
    (fun f fd h D M N => (inc_second_measurable D N).aemeasurable)
    (fun f fd h D ε hε δ hδ => inc_first_modulus D hT hTT hε hδ)
    (fun f fd h D M ε hM hε δ hδ => inc_second_modulus D hM hε hδ)
    (fun f fd h D M hM L d k g g' O hOm hO => ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN Z
    exact inc_first_continuous D hN hTT Z
  · filter_upwards [eventually_ge_atTop 1, fin_good_eventually D M] with N hN hg Z
    exact inc_second_continuous D hN hg.1 hg.2 Z
  · exact gau_fdd D hT hTT hM L
      (fun t ht u hu => RieszChaos.LimCovA.lim_covA h D ht.1 hu.1 ht.2 hu.2)
      (fun u hu u' hu' => RieszChaos.LimCovB.lim_covB h D hu.1 hu'.1)
      (fun t ht u hu => RieszChaos.LimCovB.lim_covC h D ht.1 ht.2 hu.1)
      (fun t ht t' ht' => RieszChaos.LimCovG2.lim_G_ff h D ht ht')
      (fun t ht u hu => lim_G_tu h D ht hu.1)
      (fun u hu t ht => lim_G_ut h D hu.1 ht)
      (fun u hu u' hu' => lim_G_uu h D hu.1 hu'.1)
      (fun ε hε => lim_mass_scaled h D ε hε)
      (fun ε hε => lim_mass_layer h D M hM ε hε) g g' O hOm hO

end RieszChaos.ProofsB
