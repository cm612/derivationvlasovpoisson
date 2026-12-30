module

public import RieszChaos.ProofsB.ZeroSub.ZsbKernel
public import RieszChaos.ProofsB.ZeroSub.ZsbBackward
public import RieszChaos.ProofsB.ZeroSub.ZscCanonicalCLT
public import RieszChaos.ProofsB.ZeroSub.ZstClose
public import RieszChaos.ProofsB.ShellSum

/-! # Reducing the three subcritical conclusions to the pair and microscopic estimates -/
@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_clt_of_reference (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hA : ∀ χ : ℝ → ℝ, SmoothCutoff χ → Nonempty (ZsbReference D χ)) :
    ZsbCLT hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg)
      S hS D W := by
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have ha := lt_two_of_le_maxSubcriticalAlpha hm
  refine zsc_canonical_clt h1 hm hf hg S hS D W (zsb_flat_covariance hα ha hf D) ?_
  intro _ χ hχ P hP _
  obtain ⟨A⟩ := hA χ hχ
  exact ⟨zsb_clt_data hα ha hf hg hχ hP A⟩

theorem zsb_subcritical_of_reference (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hA : ∀ χ : ℝ → ℝ, SmoothCutoff χ → Nonempty (ZsbReference D χ))
    (hP : ∀ g : Phase → ℝ, ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S)
    (hu : ZsbCutSubcritical) :
    ZeroSubcriticalConclusion hf S hS φ D B W L ψ := by
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have ha := lt_two_of_le_maxSubcriticalAlpha hm
  obtain ⟨g,hg⟩ := zsb_envelope hf
  have H := zsb_family hα hf hg
  have hb := zsb_backward hα hf hg D
  have hk := zsb_kernel_of_reference hα ha hf hg D hA
  have hap := hP g hg hb (zsb_upper hu h1 hm hf hg S hS)
  obtain ⟨stopped,project⟩ := zst_projection_mixture h1 hm hf hg D S hS B W
  have joint := zsb_clt_of_reference h1 hm hf hg S hS D W hA hk hb hap stopped
  have contig := zsb_joint_contiguity hf H S hS D W joint
  have resid := zsb_residual_of_stopped hf H S hS φ D W L ψ joint stopped
  exact ⟨zsb_remove_tv hf H hS D B (project joint), zsb_remove_contiguity hf H hS D contig,
    zsb_remove_empirical hf H hS φ D W L ψ
      (zsb_joint_empirical hf H S hS φ D W L ψ joint resid)⟩

#print axioms zsb_clt_of_reference
#print axioms zsb_subcritical_of_reference

end RieszChaos.ProofsB

