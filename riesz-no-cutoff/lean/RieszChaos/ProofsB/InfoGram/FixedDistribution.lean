module

public import RieszChaos.ProofsB.InfoGram.FixedEvent

/-! # Averaged full-likelihood bound for the constructed smooth data law -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory

/-- Given the averaged affinity estimate on the same smooth data law at
each observation time, the likelihood event has the claimed upper bound
throughout the window. Only the averaged affinity is an input. -/
theorem infoGram_fixed_distribution_of_average
    (hA : ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ choice : FixedQChoice, ∀ t ∈ fixedMidTimeInterval T,
        let h := fun ω => fixedAffinity N choice (L.flows ω N) (L.profile ω) t
        Integrable h L.μ ∧ (∫ ω, h ω ∂L.μ) ≤ C * Real.exp (-(3*c/2)*fixedLN N)) :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
          C * Real.exp (-(c * fixedLN N)) := by
  obtain ⟨T,L,c,C,N₀,hT,hc,hC,hN₀,H⟩ := hA
  refine ⟨T,L,c,C,N₀,hT,hc,hC,hN₀,?_⟩
  intro N hN choice
  letI : MeasurableSpace L.Ω := L.mΩ
  unfold fixedAveragedEventSupProbability
  obtain ⟨u,hu⟩ := fixedMidTimeInterval_nonempty hT.le
  refine csSup_le ⟨_,⟨⟨u,hu⟩,rfl⟩⟩ ?_
  rintro y ⟨t,rfl⟩
  have ht := fixedMidTimeInterval_subset_timeInterval hT.le t.2
  obtain ⟨hi,hbound⟩ := H N hN choice t.1 t.2
  change fixedAveragedEventProbability L N choice t.1 (c*fixedLN N) ≤ _
  rw [fixedAveragedEventProbability_eq_integral]
  have hcmp : ∀ᵐ ω ∂L.μ,
      fixedEventProbability N choice (L.flows ω N) (L.profile ω) t.1 (c*fixedLN N) ≤
        Real.exp ((c*fixedLN N)/2) * fixedAffinity N choice (L.flows ω N) (L.profile ω) t.1 := by
    filter_upwards [L.datum_ae] with ω hω
    exact infoGram_fixed_event (hω.toFinite 6) (by omega) choice ht _
  refine (integral_mono_ae (L.integrable_eventProbability N choice t.1 (c*fixedLN N))
    (hi.const_mul _) hcmp).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq ?_
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  congr 2
  ring

end RieszChaos
