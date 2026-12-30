module

public import RieszChaos.Setting.Linearised
public import CoulombCutoff.Infra.Flow.TimeDependent

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

private theorem picard_transport {g : Phase → Phase}
    (hg : MeasurePreserving g volume volume) {p q : Phase → ℝ}
    (hp : Measurable p) (hpq : ∀ z, q z = p (g z)) :
    MeasurePreserving g (volume.withDensity (fun z => ENNReal.ofReal (q z)))
      (volume.withDensity (fun z => ENNReal.ofReal (p z))) := by
  refine ⟨hg.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hg.measurable hS, withDensity_apply _ (hg.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (hg.measurable hS), ← lintegral_indicator hS]
  calc
    _ = ∫⁻ z, S.indicator (fun w => ENNReal.ofReal (p w)) (g z) := by
      refine lintegral_congr fun z => ?_
      by_cases hz : g z ∈ S <;> simp [Set.indicator, hz, hpq]
    _ = _ := hg.lintegral_comp (hp.ennreal_ofReal.indicator hS)

set_option maxHeartbeats 100000 in
/-- A volume-preserving characteristic flow with joint `C¹` regularity and the
transport identity gives the forward and backward Vlasov measures. -/
theorem varSup_picard_frame {α κ : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {K : NNReal} (hκ : 0 < κ + 1)
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (rieszField α f)) φ)
    (hm : ∀ s t, MeasurePreserving (φ s t) volume volume)
    (_hc : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2))
    (htr : ∀ t ∈ profileTimeInterval κ, ∀ z, f t z = f 0 (φ 0 t z))
    (hf : ∀ t ∈ profileTimeInterval κ, Measurable (f t))
    (hh : ∀ t, LipschitzWith K (rieszField α f t))
    (hforward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (profileTimeInterval κ ×ˢ (univ : Set Phase)))
    (hbackward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (profileTimeInterval κ ×ˢ (univ : Set Phase))) :
    IsVlasovFrame α κ f φ := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval κ := ⟨le_rfl, hκ.le⟩
  have hcomp (t s r : ℝ) (z : Phase) : φ t s (φ s r z) = φ t r z := by
    have he := CoulombCutoff.timedep_ode_unique (CoulombCutoff.lipschitzWith_vlasovField hh)
      (f := fun u => φ u s (φ s r z)) (g := fun u => φ u r z)
      (fun u => hφ.deriv s (φ s r z) u) (fun u => hφ.deriv r z u)
      (a := s) (hφ.self s (φ s r z))
    exact congrFun he t
  refine ⟨⟨fun s _ => hφ.self s, fun t _ s _ r _ => hcomp t s r, hforward, hbackward,
    fun t _ s _ z => (hφ.deriv s z t).hasDerivWithinAt⟩, ?_, ?_⟩
  · intro t ht
    apply picard_transport (hm t 0) (hf t ht)
    intro z
    rw [htr t ht, hcomp 0 t 0, hφ.self]
  · intro t ht
    exact picard_transport (hm 0 t) (hf 0 h0) (htr t ht)

end RieszChaos.ProofsB
