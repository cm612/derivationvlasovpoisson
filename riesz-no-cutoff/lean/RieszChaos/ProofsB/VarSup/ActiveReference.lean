module

public import RieszChaos.ProofsB.VarSup.ActiveFamily
public import RieszChaos.ProofsB.VarSup.ScoreRestrict
public import RieszChaos.ProofsB.VarSup.ScoreDirection
public import RieszChaos.ProofsB.VarSup.ScoreErrors

/-! # Posterior estimates on a resampled family -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {α κ L H E S c F D a : ℝ} {d : VarSupDirections} {m : ℕ}
  {g : ParameterSpace (varSupDim m) → ℝ → Phase → ℝ}

theorem VarSupActiveFamily.inner (h : VarSupActiveFamily α κ L H E S c F D d m a g)
    (ha : 0 < a) {η} (hη : η ∈ doubledParameterBox a (varSupDim m)) :
    VarSupPhysical α κ L H E S c F d (g η) :=
  h.phys η (interior_subset (varSup_smaller_box_interior (show a < 2*a by linarith) _ hη))

theorem VarSupActiveFamily.slice (h : VarSupActiveFamily α κ L H E S c F D d m a g)
    (ha : 0 < a) {t : ℝ} (ht : t ∈ profileTimeInterval κ) :
    VarSupLogJets (fun η => g η t) a (D*(m:ℝ)^9) ∧
    JointMeasurableOnDoubledBox (fun η => g η t) a ∧
      ∀ η ∈ doubledParameterBox a _, IsPositiveProbabilityDensity (g η t) := by
  have hj := varSup_jet_restrict ha (show a < 2*a by linarith) (h.jets t ht)
  exact ⟨hj,varSup_joint_of_jets hj (fun _ hη => (h.inner ha hη).ctrl.pos t ht)
    (fun _ hη => ((h.inner ha hη).smooth t ht).continuous.measurable),
    fun _ hη => (h.inner ha hη).density t ht⟩

theorem varSup_active_reference (h : VarSupActiveFamily α κ L H E S c F D d m a g)
    (ha : 0 < a) (hD : 1 ≤ D) (P : ParameterizedLaw (varSupDim m))
    (h0 : P.f0 = fun η => g η 0)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ profileTimeInterval κ)
    (W : Phase → ℝ) (hW : IsPositiveProbabilityDensity W) (hmW : Measurable W)
    (δ : ℝ) (hδ : δ ∈ Icc 0 1) (hδN : δ ≤ (N:ℝ)⁻¹)
    (he : P.qt N t = fun η z => (1-δ)*g η t z + δ*W z) :
    PosteriorDerivativeBounds P a N t m ((6*D)^3) ∧ PosteriorDensityAssumptions P a N t ∧
      ∀ η ∈ doubledParameterBox a _, ∀ i j,
        |fisherTime P a N t η i j - fisherMatrix (fun ξ => g ξ t) a η i j| ≤
          (2*((6*D)^3)^2)*(m:ℝ)^18/N := by
  obtain ⟨hj₀,hm₀,hp₀⟩ := h.slice ha (t := 0) ⟨le_rfl,ht.1.trans ht.2⟩
  obtain ⟨hj,hm,hp⟩ := h.slice ha ht
  exact varSup_reference_error ha hD P t (fun ξ => g ξ t) W hW hmW δ hδ hN hδN he
    (by rw [h0]; exact hp₀) hp (by rw [h0]; exact hm₀) hm (by rw [h0]; exact hj₀) hj

end RieszChaos.ProofsB
