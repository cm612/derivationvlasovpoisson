module

public import RieszChaos.ProofsB.ZeroSub.ZsbReduction
public import RieszChaos.ProofsB.ZeroSub.ZstReference

/-! # Corollary on flat densities, conditional only on the external estimates

The limiting linearised data, Gaussian law and empirical tests always
refer to f. The microscopic input for α = 2 is independent of the three
subcritical conclusions. -/
@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zsb_kernel_limit (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (D : LinearisedData α T f) : ZsbKernelLimit D (zsbF hα hf g) :=
  zsb_kernel_of_reference hα ha hf hg D (fun _ => zst_reference hα ha hf D)

theorem zsb_clt (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) :
    ZsbCLT hf (zsb_family (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf hg)
      S hS D W :=
  zsb_clt_of_reference h1 hm hf hg S hS D W (fun _ => zst_reference
    (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) (lt_two_of_le_maxSubcriticalAlpha hm) hf D)

theorem zsb_subcritical (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))) (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k, AdjointRepresentative D (φ k))
    (hP : ∀ g : Phase → ℝ, ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S)
    (hu : ZsbCutSubcritical) :
    ZeroSubcriticalConclusion hf S hS φ D B W L ψ :=
  zsb_subcritical_of_reference h1 hm hf S hS φ D B W L ψ (fun _ => zst_reference
    (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) (lt_two_of_le_maxSubcriticalAlpha hm) hf D)
    hP hu

theorem zsb_tv_contiguity (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (hP : ∀ g : Phase → ℝ, ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S)
    (hu : ZsbCutSubcritical) : ZeroTVFormula D B S ∧ ZeroMutualContiguity T f S := by
  obtain ⟨W⟩ := exists_isonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  let φ : Fin 0 → ProcessTest f T := Fin.elim0
  obtain ⟨L⟩ := exists_zeroEmpiricalLimitModel D W φ
  have h := zsb_subcritical h1 hm hf S hS φ D B W L (fun k => Fin.elim0 k) hP hu
  exact ⟨h.1, h.2.1⟩

theorem zsb_corollary_zero_tv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f)
    (B : @CountableCentredBasis _ _ (vlasovMeasure f 0) D.finiteMeasure)
    (hP : ∀ g : Phase → ℝ, ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax) hf g) S)
    (hu : ZsbCutSubcritical) :
    ZeroTVFormula D B S :=
  (zsb_tv_contiguity hα1 hαmax hf S hS D B hP hu).1

theorem zsb_corollary_zero_contiguity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (hP : ∀ (D : LinearisedData α T f) (g : Phase → ℝ), ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax) hf g) S)
    (hu : ZsbCutSubcritical) : ZeroMutualContiguity T f S :=
  by
    obtain ⟨D⟩ := exists_linearisedData_zero hα1 hαmax hf
    obtain ⟨B⟩ := exists_countableCentredBasis_zero hf
    exact (zsb_tv_contiguity hα1 hαmax hf S hS D B (hP D) hu).2

theorem zsb_corollary_zero_process {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (L : ZeroEmpiricalLimitModel D W φ)
    (ψ : ∀ k : Fin m, AdjointRepresentative D (φ k))
    (hP : ∀ g : Phase → ℝ, ZlgEnvelope f g →
      ZsbPairs D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax) hf g) S)
    (hu : ZsbCutSubcritical) :
    ZeroEmpiricalConclusion hf S hS φ D W L ψ :=
  by
    obtain ⟨B⟩ := exists_countableCentredBasis_zero hf
    exact (zsb_subcritical hα1 hαmax hf S hS φ D B W L ψ hP hu).2.2

theorem zsb_corollary_zero_overlap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f)
    (hc : ZsbCutCoulomb) : ZeroOverlapEstimate T f :=
  zsb_overlap hc hf

#print axioms zsb_kernel_limit
#print axioms zsb_clt
#print axioms zsb_subcritical
#print axioms zsb_tv_contiguity
#print axioms zsb_corollary_zero_tv
#print axioms zsb_corollary_zero_contiguity
#print axioms zsb_corollary_zero_process
#print axioms zsb_corollary_zero_overlap

end RieszChaos.ProofsB

