module

public import CoulombCutoff.Setting.VlasovPoisson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Classical solutions on a time interval

Auxiliary to infrastructure I5 (A.I5.2--A.I5.5), not a numbered paper item: the paper solves for
`t ≥ 0` (Grass, Thm 4.2.1) and extends by time reversal; to build a solution on all of `ℝ`
(`IsClassicalVPSolution`, deviation D1) one needs solutions on open time intervals; their gluing is
in `Infra/VP/Glue.lean`. `IsClassicalVPSolutionOn ω J f` is `IsClassicalVPSolution` with `t` restricted to the
open interval `J`.

Main declarations: `IsClassicalVPSolutionOn`, `isClassicalVPSolution_iff_on_univ`,
`IsClassicalVPSolutionOn.mono`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Topology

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

/-- `E_t` depends on `f` only through `f_t`. -/
theorem selfField_congr_time {ω : ℝ} {f g : ℝ → Phase → ℝ} {t : ℝ} (h : f t = g t) :
    selfField ω f t = selfField ω g t := by
  funext x; unfold selfField spatialDensity; rw [h]

/-- Restriction of a solution to an open subinterval. -/
theorem IsClassicalVPSolutionOn.mono {ω : ℝ} {J J' : Set ℝ} {f : ℝ → Phase → ℝ}
    (h : IsClassicalVPSolutionOn ω J f) (hJ' : IsOpen J') (hc : J'.OrdConnected)
    (hsub : J' ⊆ J) : IsClassicalVPSolutionOn ω J' f where
  isOpen := hJ'
  ordConnected := hc
  contDiffOn := h.contDiffOn.mono (Set.prod_mono hsub subset_rfl)
  nonneg := fun t ht => h.nonneg t (hsub ht)
  integrable := fun t ht => h.integrable t (hsub ht)
  field_continuous := h.field_continuous.mono (Set.prod_mono hsub subset_rfl)
  field_differentiable := fun t ht => h.field_differentiable t (hsub ht)
  field_fderiv_continuous := h.field_fderiv_continuous.mono (Set.prod_mono hsub subset_rfl)
  field_bounded := fun a ha b hb => h.field_bounded a (hsub ha) b (hsub hb)
  equation := fun t ht => h.equation t (hsub ht)

end CoulombCutoff
