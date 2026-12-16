module

public import CoulombCutoff.Setting.VlasovPoisson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Classical solutions on a time interval

Auxiliary to infrastructure I5 (A.I5.2--A.I5.5), not a numbered paper item: the paper solves for
`t ≥ 0` (Grass, Thm 4.2.1) and extends by time reversal; to build a solution on all of `ℝ`
(`IsClassicalVPSolution`, deviation D1) one needs solutions on open time intervals, their uniqueness
and gluing. `IsClassicalVPSolutionOn ω J f` is `IsClassicalVPSolution` with `t` restricted to the
open interval `J`.

Main declarations: `IsClassicalVPSolutionOn`, `isClassicalVPSolution_iff_on_univ`,
`vp_solution_unique_on`, `exists_vpSolution_on_union`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Classical solution of the Vlasov--Poisson equation for times in an open interval `J`
(auxiliary to A.I5; local version of A.Set.10; the field conditions are those of
`IsClassicalVPSolution`, REVIEW_FINDINGS F7). -/
structure IsClassicalVPSolutionOn (ω : ℝ) (J : Set ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- `J` is open. -/
  isOpen : IsOpen J
  /-- `J` is an interval. -/
  ordConnected : J.OrdConnected
  /-- Joint `C¹` regularity on `J × Phase`. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (J ×ˢ Set.univ)
  /-- Nonnegativity. -/
  nonneg : ∀ t ∈ J, ∀ z, 0 ≤ f t z
  /-- Integrability in phase space. -/
  integrable : ∀ t ∈ J, Integrable (f t)
  /-- The self field is jointly continuous on `J × ℝ³`. -/
  field_continuous : ContinuousOn (fun p : ℝ × Pos => selfField ω f p.1 p.2) (J ×ˢ Set.univ)
  /-- The self field is differentiable in `x` for `t ∈ J`. -/
  field_differentiable : ∀ t ∈ J, Differentiable ℝ (selfField ω f t)
  /-- `∇ₓE` is jointly continuous on `J × ℝ³`. -/
  field_fderiv_continuous :
    ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) (J ×ˢ Set.univ)
  /-- The self field is bounded on `[a, b] × ℝ³` for compact subintervals `[a, b] ⊆ J`. -/
  field_bounded : ∀ a ∈ J, ∀ b ∈ J, ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x, ‖selfField ω f t x‖ ≤ C
  /-- The equation, pointwise, for `t ∈ J`. -/
  equation : ∀ t ∈ J, ∀ x v, fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, (x, v))
    (1, (v, selfField ω f t x)) = 0

/-- A global classical solution is a solution on `J = ℝ` (A.Set.10 versus the local notion). -/
theorem isClassicalVPSolution_iff_on_univ (ω : ℝ) (f : ℝ → Phase → ℝ) :
    IsClassicalVPSolution ω f ↔ IsClassicalVPSolutionOn ω Set.univ f := by
  constructor
  · intro h
    refine ⟨isOpen_univ, Set.ordConnected_univ, h.contDiff.contDiffOn, fun t _ => h.nonneg t,
      fun t _ => h.integrable t, h.field_continuous.continuousOn, fun t _ => h.field_differentiable t,
      h.field_fderiv_continuous.continuousOn, fun a _ b _ => ?_, fun t _ => h.equation t⟩
    obtain ⟨C, hC⟩ := h.field_bounded (max |a| |b|)
    refine ⟨C, fun t ht x => hC t ⟨?_, ?_⟩ x⟩
    · have := neg_abs_le a; have := le_max_left |a| |b|; linarith [ht.1]
    · have := le_abs_self b; have := le_max_right |a| |b|; linarith [ht.2]
  · intro h
    have huniv : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set Phase) = Set.univ := Set.univ_prod_univ
    have huniv' : (Set.univ : Set ℝ) ×ˢ (Set.univ : Set Pos) = Set.univ := Set.univ_prod_univ
    refine ⟨?_, fun t => h.nonneg t trivial, fun t => h.integrable t trivial, ?_,
      fun t => h.field_differentiable t trivial, ?_, fun T => ?_, fun t => h.equation t trivial⟩
    · have := h.contDiffOn; rw [huniv] at this; exact contDiffOn_univ.1 this
    · have := h.field_continuous; rw [huniv'] at this; exact continuousOn_univ.1 this
    · have := h.field_fderiv_continuous; rw [huniv'] at this; exact continuousOn_univ.1 this
    · exact h.field_bounded (-T) trivial T trivial

/-- Uniqueness of classical solutions (`C¹` bounded field; Loeper-type stability; used in the
gluing of A.I5.5): two solutions on `J` that agree at one time `t₀ ∈ J` agree on `J`. -/
theorem vp_solution_unique_on {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {J : Set ℝ} {f g : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (hg : IsClassicalVPSolutionOn ω J g) {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (h0 : f t₀ = g t₀) : ∀ t ∈ J, f t = g t := by
  sorry

/-- Gluing (A.I5.5 assembly): solutions on two open intervals with a common time where they agree
combine to a solution on the union, restricting to both. -/
theorem exists_vpSolution_on_union {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {J₁ J₂ : Set ℝ}
    {f₁ f₂ : ℝ → Phase → ℝ} (h₁ : IsClassicalVPSolutionOn ω J₁ f₁)
    (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ} (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂)
    (h0 : f₁ t₀ = f₂ t₀) :
    ∃ f, IsClassicalVPSolutionOn ω (J₁ ∪ J₂) f ∧ (∀ t ∈ J₁, f t = f₁ t) ∧ ∀ t ∈ J₂, f t = f₂ t := by
  sorry

end CoulombCutoff
