module

public import RieszChaos.ProofsB.VarSup.ActiveGram
public import RieszChaos.ProofsB.VarSup.ActiveReference
public import RieszChaos.ProofsB.VarSup.GridGap

/-! # Uniform lower information bound on all resampled meshes -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Metric

/-- The same constants work at all sufficiently fine meshes for every
background, parameter, observation time and admissible mixture weight. -/
theorem varSup_active_gap {α κ : ℝ} (hα : 2 < α ∧ α < 3) (hκ : 0 < κ+1)
    (L H E S c F D : ℝ) (d : VarSupDirections)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hc : 0 < c) (hF : 0 < F) (hD : 1 ≤ D) :
    ∃ T ∈ Ioc 0 (κ+1), ∃ l C b : ℝ, 0 < l ∧ 0 < C ∧ 0 < b ∧ ∃ m₀ : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
    (varSupDim m:ℝ) ≤ C * (m:ℝ)^6 ∧
    ∀ {a : ℝ} {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ},
    0 < a → VarSupActiveFamily α κ L H E S c F D d m a g →
    ∀ P : ParameterizedLaw (varSupDim m), P.f0 = (fun η => g η 0) →
    ∀ t ∈ Icc (T/2) T,
    ∀ W : Phase → ℝ, IsPositiveProbabilityDensity W → Measurable W →
    ∀ δ ∈ Icc (0:ℝ) 1, δ ≤ (N:ℝ)⁻¹ →
    P.qt N t = (fun η z => (1-δ)*g η t z + δ*W z) →
    FisherSpectralBounds P a N t l C ∧ PosteriorDerivativeBounds P a N t m ((6*D)^3) ∧
      PosteriorDensityAssumptions P a N t ∧
      ∀ η ∈ doubledParameterBox a _, b*(m:ℝ)^(2*(α-2)) ≤ posteriorFullHSSq P a N t η := by
  obtain ⟨u,hu,hgap⟩ := varSup_grid_gap hα hκ L H E S hL hH hE hS
  obtain ⟨v,hv,hwin⟩ := varSup_local_window (α := α) hκ d L H E S c F hL hE hS hc hF
  let T := min u v
  have ht0 : 0 < T := lt_min hu.1 hv.1
  have htκ : T ≤ κ+1 := (min_le_left _ _).trans hu.2
  obtain ⟨l,C,b,hl,hC,hb,m₀,hg⟩ := hgap d 2 c F T (2*((6*D)^3)^2) (by norm_num)
    hc hF ⟨ht0,min_le_left _ _⟩ (by positivity)
  let C' := max C ((2*10+5:ℝ)^6)
  refine ⟨T,⟨ht0,htκ⟩,l,C',b,hl,hC.trans_le (le_max_left _ _),hb,m₀,?_⟩
  filter_upwards [hg,eventually_gt_atTop 0] with N hN hn
  intro m hm hm1 hmN
  refine ⟨(varSup_sites_spec hm1).2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),?_⟩
  intro a g ha h P h0 t ht W hW hmW δ hδ hδN he
  have ht' : t ∈ Ioc 0 v := ⟨by linarith [ht.1],ht.2.trans (min_le_right _ _)⟩
  have htk : t ∈ profileTimeInterval κ := ⟨ht'.1.le,ht.2.trans htκ⟩
  obtain ⟨hdens,hpost,herr⟩ := varSup_active_reference h ha hD P h0 hn htk W hW hmW δ hδ hδN he
  have hboth (η) (hη : η ∈ doubledParameterBox a (varSupDim m)) :
      matrixSpectralBounds l C' (fisherInitial P a η) ∧
      matrixSpectralBounds l C' (fisherTime P a N t η) ∧
      b*(m:ℝ)^(2*(α-2)) ≤ posteriorFullHSSq P a N t η := by
    have hp := h.inner ha hη
    let _ := hp.ctrl.prob
    obtain ⟨U⟩ := hp.propagator hα
    have hw := hwin hp.ctrl U.frame (fun s hs => (hp.smooth s hs).continuous.measurable)
      (fun s hs z hz => hp.low s hs z (by linarith)) hp.high hp.osc t ht'
    obtain ⟨hi,htg⟩ := varSup_active_gram hα hκ h ha (by linarith) hH hS hη U htk
    have he' := herr η hη
    rw [htg] at he'
    have hz : (0:ℝ) ∈ profileTimeInterval κ := ⟨le_rfl,hκ.le⟩
    have hlo : ∀ z ∈ closedBall (0 : Phase) (2*10+7), c ≤ g η 0 z := by
      intro z hz'
      apply hp.low 0 hz z
      simpa only [mem_closedBall, dist_zero_right, show (2*10+7:ℝ) = 27 by norm_num] using hz'
    obtain ⟨h₁,h₂,h₃⟩ := hN m hm hm1 hmN U hp.ctrl t ht hw hlo (fisherTime P a N t η) he'
    unfold posteriorFullHSSq fisherInitial
    rw [h0,hi]
    exact ⟨varSup_spectral_widen h₁ le_rfl (le_max_left _ _),
      varSup_spectral_widen h₂ le_rfl (le_max_left _ _),h₃⟩
  exact ⟨fun η hη => ⟨(hboth η hη).1,(hboth η hη).2.1⟩,hdens,hpost,
    fun η hη => (hboth η hη).2.2⟩

end RieszChaos.ProofsB
