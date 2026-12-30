module

public import RieszChaos.ProofsB.Cut.ScoreFamily
public import RieszChaos.ProofsB.Zero.ZovZero
public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.ZeroSub.ZsbLayers

/-! # The two score-family interfaces of cut_micro_mixture -/
@[expose] public section

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g0 : Phase → ℝ}

noncomputable def zsbF (hα : IsRieszExponent α) (hf : FlatProfile α T f) (g : Phase → ℝ)
    (N : ℕ) := zlgF hα hf g (zovEta N)

theorem zsb_cut_mixture (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hE : ZlgEnvelope f g0) :
    CutMixture α T f (zlgPhi hα hf) (zsbF hα hf g0) :=
  ⟨hf.nonnegative, hf.classical, hf.schwartz, hf.initial_mass_one, hf.flat,
    g0, hE.pos, hE.smooth, hE.integrable, hE.mass, hE.decay, hE.logDeriv, hE.dom,
    fun _ _ _ _ => rfl⟩

theorem zsb_cut_score (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hE : ZlgEnvelope f g0) : cut_score_family α T (zsbF hα hf g0) :=
  Or.inr ⟨hf.hT, f, zlgPhi hα hf, zsb_cut_mixture hα hf hE, (zlgPhi_spec hα hf).2⟩

/-- The Coulomb half of the conclusion of Team C's mixture theorem. -/
def ZsbCutCoulomb : Prop :=
  ∀ {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}, cut_score_family 2 T F → cut_zov T F

theorem zsb_overlap (hc : ZsbCutCoulomb) (hf : FlatProfile 2 T f) :
    ZeroOverlapEstimate T f := by
  obtain ⟨g, hg⟩ := zsb_envelope hf
  exact zov_corollary hf g hg (hc (zsb_cut_score zov_riesz_two hf hg))

theorem zsb_upper (hu : cut_upper_family) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) (hE : ZlgEnvelope f g0)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N)) (ha : shortProofThreshold ≤ α) :
    ZsbMicro α T (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g0) S :=
  fun χ hχ => hu h1 hm (zsb_cut_score
    (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hE) χ hχ S hS ha

#print axioms zsb_cut_mixture
#print axioms zsb_cut_score
#print axioms zsb_overlap
#print axioms zsb_upper

end RieszChaos.ProofsB
