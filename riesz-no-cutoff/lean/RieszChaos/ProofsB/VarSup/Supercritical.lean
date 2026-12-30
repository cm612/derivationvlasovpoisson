module

public import RieszChaos.ProofsB.VarSup.Uncut

/-! # The fixed supercritical exponent without a cutoff -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set VarSupPicard

/-- The same smooth profile is selected before either the population or
the reference law is chosen. The two bounds use the actual event of the
full particle configuration. The auxiliary density may be any positive,
measurable probability density. -/
theorem varSup_supercritical {α : ℝ} (hα : 2 < α ∧ α < 3)
    (W : Phase → ℝ) (hw : IsPositiveProbabilityDensity W) (hm : Measurable W) :
    ∃ (κ c C : ℝ) (f : Profile) (S : Flow) (N₀ : ℕ), Certificate α κ f S ∧
      0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      (∀ N, N₀ ≤ N → event (κ+1) S f f N (varSupThreshold c N) ≤
        C * Real.exp (-varSupThreshold c N)) ∧
      (∀ N, N₀ ≤ N → event (κ+1) S f
        (fun t z => (1-(N:ℝ)⁻¹)*f t z + (N:ℝ)⁻¹*W z) N (varSupThreshold c N) ≤
          C * Real.exp (-varSupThreshold c N)) := by
  obtain ⟨s⟩ := uncut_select hα 40
  have hα' : IsRieszExponent α := ⟨by linarith [hα.1],hα.2⟩
  choose S hS using exists_rieszParticleFlow α hα'
  obtain ⟨κ,c,C,f,N₀,h,hc,hC,hn,H⟩ := s.outcome hα W hw hm S (fun N _ => hS N)
  refine ⟨κ,c,C,f,S,N₀,h,hc,hC,hn,?_,fun N hN => H N hN true⟩
  intro N hN
  simpa only [weight,Bool.false_eq_true,ite_false,sub_zero,one_mul,zero_mul,add_zero]
    using H N hN false

/-- Elimination form for the bundled datum and the two reference constructors
in the manuscript statement. -/
theorem varSup_supercritical_elim {α : ℝ} (hα : 2 < α ∧ α < 3)
    (W : Phase → ℝ) (hw : IsPositiveProbabilityDensity W) (hm : Measurable W)
    {Out : Prop}
    (finish : ∀ (κ c C : ℝ) (f : Profile) (S : Flow) (N₀ : ℕ), Certificate α κ f S →
      0 < c → 0 < C → 2 ≤ N₀ →
      (∀ N, N₀ ≤ N → event (κ+1) S f f N (varSupThreshold c N) ≤
        C * Real.exp (-varSupThreshold c N)) →
      (∀ N, N₀ ≤ N → event (κ+1) S f
        (fun t z => (1-(N:ℝ)⁻¹)*f t z + (N:ℝ)⁻¹*W z) N (varSupThreshold c N) ≤
          C * Real.exp (-varSupThreshold c N)) → Out) : Out := by
  obtain ⟨κ,c,C,f,S,N₀,h,hc,hC,hn,hp,hq⟩ := varSup_supercritical hα W hw hm
  exact finish κ c C f S N₀ h hc hC hn hp hq

end RieszChaos.ProofsB
