module

public import RieszChaos.ProofsB.InfoGram.WithinIntegralDerivative
public import RieszChaos.ProofsB.InfoGram.ShortFieldParameter

/-! # The true uncut Coulomb derivative on a closed parameter segment -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem infoGram_within_field_parameter {T t a : ℝ} (ht : t∈softTimeInterval T)
    (x : Pos) (g : ℝ→ℝ→Phase→ℝ) (g' : ℝ→Phase→ℝ)
    {U : Set ℝ} (hU : Convex ℝ U) (ha : a∈U) (hg : ∀ η∈U,SoftProfileCoulomb T (g η))
    (hD : ∀ᵐ p : Phase ∂volume,∀ η∈U,HasDerivWithinAt (fun ξ=>g ξ t p) (g' η p) U η)
    (B : Phase→ℝ) (hB : Integrable B)
    (hBound : ∀ᵐ p : Phase ∂volume,∀ η∈U,
      |g' η p| * ‖rieszKernel 2 (x-p.1)‖ ≤ B p) :
    HasDerivWithinAt (fun η=>rieszField 2 (g η) t x)
      (∫ p : Phase,g' a p • rieszKernel 2 (x-p.1)) U a := by
  let K (p : Phase) := rieszKernel 2 (x-p.1)
  let F (η : ℝ) (p : Phase) := g η t p • K p
  let F' (η : ℝ) (p : Phase) := g' η p • K p
  have hI (η : ℝ) (hη : η∈U) : Integrable (F η) :=
    soft_phase_riesz_kernel_integrable (hg η hη) ht x
  have hD' : ∀ᵐ p : Phase ∂volume,∀ η∈U,HasDerivWithinAt (fun ξ=>F ξ p) (F' η p) U η :=
    hD.mono fun p hp η hη=>(hp η hη).smul_const (K p)
  have hb : ∀ᵐ p : Phase ∂volume,∀ η∈U,‖F' η p‖ ≤ B p :=
    hBound.mono fun p hp η hη=>by simpa only [F',K,norm_smul,Real.norm_eq_abs] using hp η hη
  have H := infoGram_within_integral_derivative volume hU ha F F' B hB hI hD' hb
  exact H.congr_of_mem (fun η hη=>(soft_phase_fubini_riesz_field (hg η hη) ht x).symm) ha

end RieszChaos.ProofsB
