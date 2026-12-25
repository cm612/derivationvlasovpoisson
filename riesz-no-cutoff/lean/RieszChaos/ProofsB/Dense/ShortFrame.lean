module

public import RieszChaos.ProofsB.InfoData.PerturbLocal
public import RieszChaos.Setting.Linearised

/-! # A characteristic frame on the actual short-time window -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Restricted characteristic interface; no global classical solution
or artificial extension of the smooth profile through T+1 is needed. -/
structure DenseShortFrame (α T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop where
  identity : ∀ s ∈ fixedTimeInterval T, ∀ z : Phase, Φ s s z = z
  composition : ∀ t ∈ fixedTimeInterval T, ∀ s ∈ fixedTimeInterval T,
    ∀ r ∈ fixedTimeInterval T, ∀ z : Phase, Φ t s (Φ s r z) = Φ t r z
  deriv : ∀ s ∈ fixedTimeInterval T, ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
    HasDerivWithinAt (fun q => Φ q t z)
      (velocity (Φ s t z), rieszField α f s (position (Φ s t z))) (fixedTimeInterval T) s

theorem dense_short_frame_of_vlasov_frame {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : IsVlasovFrame α T f Φ) : DenseShortFrame α T f Φ := by
  have hI : fixedTimeInterval T ⊆ profileTimeInterval T := fun _ h => ⟨h.1,by linarith [h.2]⟩
  exact ⟨fun s hs=>h.characteristics.identity s (hI hs),
    fun t ht s hs r hr=>h.characteristics.composition t (hI ht) s (hI hs) r (hI hr),
    fun s hs t ht z=>(h.characteristics.deriv s (hI hs) t (hI ht) z).mono hI⟩

/-- W1 constructs a global auxiliary flow with clamped field. Agreement
of its vector field on the short window suffices; nothing is inferred
about its agreement outside that window. -/
theorem dense_short_frame_of_clamped_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {G : ℝ → Phase → Phase} {K : NNReal}
    (hc : Continuous (Function.uncurry G)) (hLip : ∀ t, LipschitzWith K (G t))
    (hφ : CoulombCutoff.IsTimeDepFlow G Φ)
    (he : ∀ t∈fixedTimeInterval T, ∀ z, G t z = vlasovField α f t z) :
    DenseShortFrame α T f Φ where
  identity := fun s _ => hφ.self s
  composition := fun t _ s _ r _ z => (CoulombCutoff.timedepFlow_comp hc hLip hφ t s r z).symm
  deriv := fun s hs t _ z => by
    have H := hφ.deriv t z s
    rw [he s hs] at H
    exact H.hasDerivWithinAt

end RieszChaos.ProofsB
