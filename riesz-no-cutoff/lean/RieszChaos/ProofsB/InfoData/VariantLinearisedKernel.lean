module
public import RieszChaos.ProofsB.InfoData.VariantForceRow
public import RieszChaos.Setting.Linearised

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- The exact physical kernel for the linearized variant equation.
In particular the centering term uses the same K_N as its singular term. -/
noncomputable def w1VariantLinearisedKernel (α ρ : ℝ) (χ : ℝ→ℝ)
    (f : ℝ→Phase→ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (velocityScore f t z) (variantKernel α ρ χ (position z-position z')-
    variantRieszField α ρ χ f t (position z))

noncomputable def w1VariantPulledKernel (α ρ : ℝ) (χ : ℝ→ℝ)
    (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  w1VariantLinearisedKernel α ρ χ f t (φ t 0 z) (φ t 0 z')

theorem w1_variant_linearised_zero {α : ℝ} {χ : ℝ→ℝ} (f : ℝ→Phase→ℝ) (t : ℝ) (z z' : Phase) :
    w1VariantLinearisedKernel α 0 χ f t z z'=linearisedKernel α f t z z' := by
  unfold w1VariantLinearisedKernel linearisedKernel linearisedForceKernel
  rw [variantKernel_of_zero_cutoff,variantRieszField_zero_cutoff]

/-- Uniform domination of the actual physical linearized kernel for
all α≤2 and every nonnegative cutoff radius. -/
theorem w1_variant_linearised_dom {α ρ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (f : ℝ→Phase→ℝ) (t B E : ℝ) (hB : 0≤B) (hE : 0≤E)
    (hscore : ∀ z,‖velocityScore f t z‖≤B)
    (hfield : ∀ x,‖variantRieszField α ρ χ f t x‖≤E)
    (z z' : Phase) :
    |w1VariantLinearisedKernel α ρ χ f t z z'|≤
      B*(1+E)*(‖z.1-z'.1‖^(-(2:ℝ))+1) := by
  have hkn (x : Pos) : ‖rieszKernel 2 x‖=‖x‖^(-(2:ℝ)) := by
    by_cases hx : x=0
    · simp [hx,rieszKernel_zero,Real.zero_rpow (by norm_num : -(2:ℝ)≠0)]
    · exact norm_rieszKernel 2 hx
  unfold w1VariantLinearisedKernel position
  have H := abs_real_inner_le_norm (velocityScore f t z)
    (variantKernel α ρ χ (z.1-z'.1)-variantRieszField α ρ χ f t z.1)
  have hforce := (norm_sub_le (variantKernel α ρ χ (z.1-z'.1)) (variantRieszField α ρ χ f t z.1)).trans
    (add_le_add (w1_variant_kernel_dom α ρ χ hχ hα hρ _) (hfield _))
  rw [hkn] at hforce
  have hpow := Real.rpow_nonneg (norm_nonneg (z.1-z'.1)) (-(2:ℝ))
  calc
    _≤B*(‖z.1-z'.1‖^(-(2:ℝ))+1+E) := H.trans (mul_le_mul (hscore z) hforce (norm_nonneg _) hB)
    _≤_ := by nlinarith only [mul_nonneg hB (mul_nonneg hE hpow)]

end RieszChaos.ProofsB
