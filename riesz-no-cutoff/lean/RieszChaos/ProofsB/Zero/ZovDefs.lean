module

public import RieszChaos.ProofsB.Zero.ZplTransport
public import RieszChaos.ProofsB.Zero.ZplSource
public import RieszChaos.ProofsB.VarSup.OverlapData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

/-- One density `F` with a given field `E`: the transport equation of `E`, unit mass on
the observation interval, and the time horizon. This is the replacement for
`BaseProfile` in the overlap chain (only the fields the chain uses). -/
structure ZovLevel (T : ℝ) (F : ℝ → Phase → ℝ) (E : ℝ → Pos → Pos) : Prop where
  hT : 0 < T
  trans : ZplTransported 2 T F E
  mass : ∀ t ∈ profileTimeInterval T, ∫ z : Phase, F t z = 1

/-- Uniform family indexed by the particle number `N ≥ 1`, all solving the transport
equation of the same field `E`. -/
structure ZovFamily (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) (E : ℝ → Pos → Pos) : Prop where
  hT : 0 < T
  level : ∀ N : ℕ, 1 ≤ N → ZovLevel T (F N) E
  decay : ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    (1 + ‖z‖) ^ (28 : ℕ) * F N t z ≤ A
  score : ∀ lam : ℝ, 0 < lam → lam < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore (F N) t z‖ ≤ C * F N t z ^ (-lam)
  score_meas : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Measurable (fun z : Phase => velocityScore (F N) t z)
  field_meas : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
    Measurable (fun x : Pos => rieszField 2 (F N) t x)
  E_meas : ∀ t ∈ profileTimeInterval T, Measurable (fun x : Pos => E t x)
  field : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
    ‖rieszField 2 (F N) t x‖ ≤ C ∧ ‖E t x - rieszField 2 (F N) t x‖ ≤ C * (N : ℝ) ^ (-2 : ℝ)

/-- The self term of the chain: the one-particle term of `varSupSelfField`, plus the
extra sum `∑ᵢ ⟪ψᵢ, E - R⟫` produced by the given field `E` (`zpl_source`). -/
noncomputable def zovSelf (E : ℝ → Pos → Pos) (F : ℝ → Phase → ℝ) {N : ℕ} (s : ℝ)
    (Z : Config N) : ℝ :=
  varSupSelfField F s Z + ∑ i : Fin N,
    inner ℝ (velocityScore F s (Z i)) (E s (position (Z i)) - rieszField 2 F s (position (Z i)))

/-- The corrected derivative with the self term `zovSelf` (replaces `varSupCorrectedDeriv`). -/
noncomputable def zovCorrectedDeriv (T : ℝ) (E : ℝ → Pos → Pos) (F : ℝ → Phase → ℝ)
    {N : ℕ} (S : ℝ → Config N → Config N) (P : ℝ → Config N → ℝ) (r : ℝ) (Z : Config N) : ℝ :=
  varSupCorrected F S P r Z * (varSupResidualAt T F S P r (S r Z) - zovSelf E F r (S r Z))

theorem zov_cont_slice {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovLevel T F E) {t : ℝ} (ht : t ∈ profileTimeInterval T) : Continuous (F t) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    h.trans.contDiffOn.continuousOn
  have hmap : MapsTo (fun z : Phase => (t, z)) (Set.univ : Set Phase)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ z⟩
  have hcomp : ContinuousOn (fun z : Phase => F t z) (Set.univ : Set Phase) :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) hmap
  exact continuousOn_univ.mp hcomp

theorem zov_pos {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovLevel T F E) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    0 < F t z :=
  h.trans.positive t ht z

theorem zov_isProb_oneParticle {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovLevel T F E) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (oneParticleMeasure (F t)) := by
  apply isProbabilityMeasure_oneParticleMeasure
  · by_contra hn
    have h0 := integral_undef hn
    rw [h.mass t ht] at h0
    norm_num at h0
  · exact fun z => (zov_pos h ht z).le
  · exact h.mass t ht

theorem zov_isProb_productLaw {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovLevel T F E) {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    IsProbabilityMeasure (productLaw F t N) := by
  haveI := zov_isProb_oneParticle h ht
  exact isProbabilityMeasure_productLaw inferInstance

end RieszChaos.ProofsB
