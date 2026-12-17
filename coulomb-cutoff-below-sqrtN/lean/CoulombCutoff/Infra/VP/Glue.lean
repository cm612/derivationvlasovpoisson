module

public import CoulombCutoff.Infra.VP.SolutionOn
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Gluing classical solutions at a single time, time shifts, exhaustion

Auxiliary to infrastructure I5 (A.I5.3, A.I5.5; route in `harness/notes/A.I5.md`), not a numbered
paper item. The paper (rev4 L277--279) solves forward in time (Grass, Thm 4.2.1) and uses time
reversal for `t < 0`; it needs no uniqueness. Here two classical solutions that agree at one time
`t₀` are glued *at that time only* (`glueAt`): both are `C¹` and the equation fixes `∂ₜf(t₀)` from
`f(t₀)` and `E(t₀)`, so the full derivatives agree at `t₀` and the piecewise function is `C¹`.
This replaces the uniqueness theorem `vp_solution_unique_on` (now unused) in the assembly of
A.I5.5 and in the continuation argument of A.I5.3.

Main declarations: `glueAt`, `IsClassicalVPSolutionOn.glue`, `IsClassicalVPSolutionOn.timeShift`,
`IsClassicalVPSolutionOn.of_iUnion`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Topology

/-- The function equal to `f₁` up to time `t₀` and to `f₂` after `t₀`. -/
noncomputable def glueAt (t₀ : ℝ) (f₁ f₂ : ℝ → Phase → ℝ) : ℝ → Phase → ℝ :=
  fun t => if t ≤ t₀ then f₁ t else f₂ t

/-- `glueAt t₀ f₁ f₂ = f₁` up to `t₀`. -/
theorem glueAt_of_le {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (h : t ≤ t₀) :
    glueAt t₀ f₁ f₂ t = f₁ t := by simp [glueAt, h]

/-- `glueAt t₀ f₁ f₂ = f₂` from `t₀` on, if `f₁ t₀ = f₂ t₀`. -/
theorem glueAt_of_ge {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (h0 : f₁ t₀ = f₂ t₀) (h : t₀ ≤ t) :
    glueAt t₀ f₁ f₂ t = f₂ t := by
  unfold glueAt
  split_ifs with h'
  · rw [le_antisymm h' h, h0]
  · rfl

/-- A classical solution is differentiable (jointly in `(t, z)`) at every time of its interval. -/
theorem IsClassicalVPSolutionOn.differentiableAt {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    (h : IsClassicalVPSolutionOn ω J f) {t : ℝ} (ht : t ∈ J) (z : Phase) :
    DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    ((h.isOpen.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ z⟩)

/-- At a time where two classical solutions agree, their joint derivatives agree (G1; M).
Hint: write `D = fderiv ℝ (↿fᵢ) (t₀, z)`; on `(0, ζ)` it is the derivative of the slice
`z ↦ fᵢ t₀ z` (`HasFDerivAt.comp` with `fun z => (t₀, z)`), equal for `i = 1, 2` since
`f₁ t₀ = f₂ t₀`; on `(1, 0)` use `equation`: `D (1, 0) = - D (0, (v, E_t₀ x))`, and
`selfField ω f₁ t₀ = selfField ω f₂ t₀` (`selfField_congr_time`); conclude with
`ContinuousLinearMap.ext` and `(τ, ζ) = τ • (1, 0) + (0, ζ)`. Differentiability of `↿fᵢ` at
`(t₀, z)` from `contDiffOn` on the open set `Jᵢ ×ˢ univ`. -/
theorem IsClassicalVPSolutionOn.fderiv_eq_of_eq {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z) =
      fderiv ℝ (fun p : ℝ × Phase => f₂ p.1 p.2) (t₀, z) := by
  set F₁ : ℝ × Phase → ℝ := fun p => f₁ p.1 p.2 with hF₁
  set F₂ : ℝ × Phase → ℝ := fun p => f₂ p.1 p.2 with hF₂
  have hd₁ : DifferentiableAt ℝ F₁ (t₀, z) := h₁.differentiableAt ht₁ z
  have hd₂ : DifferentiableAt ℝ F₂ (t₀, z) := h₂.differentiableAt ht₂ z
  -- the derivative in the `z`-direction is that of the slice at `t₀`
  have hslice : ∀ F : ℝ × Phase → ℝ, DifferentiableAt ℝ F (t₀, z) → ∀ ζ : Phase,
      fderiv ℝ F (t₀, z) (0, ζ) = fderiv ℝ (fun w => F (t₀, w)) z ζ := by
    intro F hF ζ
    have hi : HasFDerivAt (fun w : Phase => ((t₀, w) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) z :=
      (hasFDerivAt_const t₀ z).prodMk (hasFDerivAt_id z)
    rw [show (fun w => F (t₀, w)) = F ∘ fun w => ((t₀, w) : ℝ × Phase) from rfl,
      (hF.hasFDerivAt.comp z hi).fderiv]
    rfl
  have hsl : (fun w => F₁ (t₀, w)) = fun w => F₂ (t₀, w) := by
    funext w; simp only [hF₁, hF₂, h0]
  have hz : ∀ ζ : Phase, fderiv ℝ F₁ (t₀, z) (0, ζ) = fderiv ℝ F₂ (t₀, z) (0, ζ) := by
    intro ζ; rw [hslice F₁ hd₁, hslice F₂ hd₂, hsl]
  -- the time derivative is fixed by the equation
  have hsplit : ∀ (D : ℝ × Phase →L[ℝ] ℝ) (τ : ℝ) (ζ : Phase), D (τ, ζ) = τ • D (1, 0) + D (0, ζ) := by
    intro D τ ζ
    rw [← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hE : selfField ω f₁ t₀ = selfField ω f₂ t₀ := selfField_congr_time h0
  have e₁ := h₁.equation t₀ ht₁ z.1 z.2
  have e₂ := h₂.equation t₀ ht₂ z.1 z.2
  simp only [Prod.mk.eta] at e₁ e₂
  rw [hsplit _ 1, one_smul] at e₁ e₂
  have ht : fderiv ℝ F₁ (t₀, z) (1, 0) = fderiv ℝ F₂ (t₀, z) (1, 0) := by
    rw [hE] at e₁
    have := hz (z.2, selfField ω f₂ t₀ z.1)
    linarith
  refine ContinuousLinearMap.ext fun p => ?_
  obtain ⟨τ, ζ⟩ := p
  rw [hsplit _ τ, hsplit _ τ, ht, hz]

/-- The glued function is differentiable at `(t₀, z)` with the common derivative (G2; L-M).
Hint: `HasFDerivWithinAt` on `{p | p.1 ≤ t₀}` from `↿f₁` (they agree there; `.congr`), on
`{p | t₀ ≤ p.1}` from `↿f₂` and `fderiv_eq_of_eq`; `HasFDerivWithinAt.union`, the union is
`univ` (`hasFDerivWithinAt_univ`). -/
theorem IsClassicalVPSolutionOn.hasFDerivAt_glueAt {ω : ℝ} {J₁ J₂ : Set ℝ}
    {f₁ f₂ : ℝ → Phase → ℝ} (h₁ : IsClassicalVPSolutionOn ω J₁ f₁)
    (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ} (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂)
    (h0 : f₁ t₀ = f₂ t₀) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => glueAt t₀ f₁ f₂ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z)) (t₀, z) := by
  set G : ℝ × Phase → ℝ := fun p => glueAt t₀ f₁ f₂ p.1 p.2 with hG
  have hle : HasFDerivWithinAt G (fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z))
      {p | p.1 ≤ t₀} (t₀, z) :=
    (h₁.differentiableAt ht₁ z).hasFDerivAt.hasFDerivWithinAt.congr
      (fun p hp => by simp only [hG, glueAt_of_le (show p.1 ≤ t₀ from hp)])
      (by simp only [hG, glueAt_of_le le_rfl])
  have hge : HasFDerivWithinAt G (fderiv ℝ (fun p : ℝ × Phase => f₁ p.1 p.2) (t₀, z))
      {p | t₀ ≤ p.1} (t₀, z) := by
    rw [h₁.fderiv_eq_of_eq h₂ ht₁ ht₂ h0 z]
    exact (h₂.differentiableAt ht₂ z).hasFDerivAt.hasFDerivWithinAt.congr
      (fun p hp => by simp only [hG, glueAt_of_ge h0 (show t₀ ≤ p.1 from hp)])
      (by simp only [hG, glueAt_of_ge h0 le_rfl])
  have hu : {p : ℝ × Phase | p.1 ≤ t₀} ∪ {p | t₀ ≤ p.1} = univ := by
    ext p; simp [le_total]
  have := hle.union hge
  rwa [hu, hasFDerivWithinAt_univ] at this

/-- Before `t₀`, the glued function agrees with `f₁` near `(t, z)`. -/
theorem glueAt_eventuallyEq_left {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (ht : t < t₀) (z : Phase) :
    (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) =ᶠ[𝓝 (t, z)] fun q => f₁ q.1 q.2 := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
    (show (t, z) ∈ {q : ℝ × Phase | q.1 < t₀} from ht)] with q hq
  rw [glueAt_of_le (le_of_lt hq)]

/-- After `t₀`, the glued function agrees with `f₂` near `(t, z)`. -/
theorem glueAt_eventuallyEq_right {t₀ t : ℝ} {f₁ f₂ : ℝ → Phase → ℝ} (h0 : f₁ t₀ = f₂ t₀)
    (ht : t₀ < t) (z : Phase) :
    (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) =ᶠ[𝓝 (t, z)] fun q => f₂ q.1 q.2 := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (t, z) ∈ {q : ℝ × Phase | t₀ < q.1} from ht)] with q hq
  rw [glueAt_of_ge h0 (le_of_lt hq)]

/-- The derivative of the glued function is that of `f₁` for `t ≤ t₀` and that of `f₂` for
`t ≥ t₀` (G3; L). Hint: for `t < t₀` (resp. `t > t₀`) the functions agree near `(t, z)`
(`Filter.EventuallyEq.fderiv_eq`, as `loc` in `exists_vpSolution_on_union`); at `t = t₀` use
`hasFDerivAt_glueAt` and `fderiv_eq_of_eq`. -/
theorem IsClassicalVPSolutionOn.fderiv_glueAt {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) (p : ℝ × Phase) :
    (p.1 ≤ t₀ → p.1 ∈ J₁ → fderiv ℝ (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) p =
        fderiv ℝ (fun q : ℝ × Phase => f₁ q.1 q.2) p) ∧
      (t₀ ≤ p.1 → p.1 ∈ J₂ → fderiv ℝ (fun q : ℝ × Phase => glueAt t₀ f₁ f₂ q.1 q.2) p =
        fderiv ℝ (fun q : ℝ × Phase => f₂ q.1 q.2) p) := by
  obtain ⟨t, z⟩ := p
  refine ⟨fun hle _ => ?_, fun hge _ => ?_⟩
  · rcases hle.lt_or_eq with hlt | rfl
    · exact (glueAt_eventuallyEq_left hlt z).fderiv_eq
    · exact (h₁.hasFDerivAt_glueAt h₂ ht₁ ht₂ h0 z).fderiv
  · rcases hge.lt_or_eq with hlt | rfl
    · exact (glueAt_eventuallyEq_right h0 hlt z).fderiv_eq
    · rw [(h₁.hasFDerivAt_glueAt h₂ ht₁ ht₂ h0 z).fderiv, h₁.fderiv_eq_of_eq h₂ ht₁ ht₂ h0 z]

/-- A function on `ℝ × X` that is continuous on the parts `t ≤ t₀` and `t₀ ≤ t` of `s`, through
functions continuous there, is continuous on `s` (both halves are relatively closed). -/
theorem continuousOn_of_le_ge {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set (ℝ × X)} {t₀ : ℝ} {g g₁ g₂ : ℝ × X → Y}
    (h₁ : ContinuousOn g₁ (s ∩ {q | q.1 ≤ t₀})) (h₂ : ContinuousOn g₂ (s ∩ {q | t₀ ≤ q.1}))
    (e₁ : ∀ q ∈ s, q.1 ≤ t₀ → g q = g₁ q) (e₂ : ∀ q ∈ s, t₀ ≤ q.1 → g q = g₂ q) :
    ContinuousOn g s := by
  classical
  have hc : ContinuousOn (fun q => if q.1 ≤ t₀ then g₁ q else g₂ q) s := by
    refine ContinuousOn.if (fun q hq => ?_) (h₁.mono ?_) (h₂.mono ?_)
    · have : q.1 = t₀ := frontier_le_subset_eq continuous_fst continuous_const hq.2
      rw [← e₁ q hq.1 this.le, e₂ q hq.1 this.ge]
    · rw [(isClosed_le continuous_fst continuous_const).closure_eq]
    · refine inter_subset_inter_right _ ?_
      simp only [not_le]
      exact closure_lt_subset_le continuous_const continuous_fst
  refine hc.congr fun q hq => ?_
  dsimp only
  split_ifs with h
  · exact e₁ q hq h
  · exact e₂ q hq (le_of_lt (not_le.1 h))

/-- Gluing at a single time (A.I5.3/A.I5.5 assembly; M, ~200 lines): two classical solutions on
open intervals `J₁, J₂ ∋ t₀` with `f₁ t₀ = f₂ t₀` give the classical solution `glueAt t₀ f₁ f₂`
on `(J₁ ∩ (-∞, t₀]) ∪ (J₂ ∩ [t₀, ∞))`. Hint: the domain is an open interval (`t₀` in both);
`C¹`: `contDiffOn_succ_iff_fderiv_of_isOpen`, differentiability from `fderiv_glueAt` /
`hasFDerivAt_glueAt`, continuity of `fderiv` by `ContinuousOn.union_of_isClosed` on the two
relatively closed halves (`fderiv_glueAt`); the field is `E[f₁]` for `t ≤ t₀` and `E[f₂]` for
`t ≥ t₀` (`selfField_congr_time`), so its continuity, that of `∇ₓE`, differentiability and the
equation follow piecewise; `field_bounded` split at `t₀` as in `exists_vpSolution_on_union`. -/
theorem IsClassicalVPSolutionOn.glue {ω : ℝ} {J₁ J₂ : Set ℝ} {f₁ f₂ : ℝ → Phase → ℝ}
    (h₁ : IsClassicalVPSolutionOn ω J₁ f₁) (h₂ : IsClassicalVPSolutionOn ω J₂ f₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ J₁) (ht₂ : t₀ ∈ J₂) (h0 : f₁ t₀ = f₂ t₀) :
    IsClassicalVPSolutionOn ω ((J₁ ∩ Iic t₀) ∪ (J₂ ∩ Ici t₀)) (glueAt t₀ f₁ f₂) := by
  set J : Set ℝ := (J₁ ∩ Iic t₀) ∪ (J₂ ∩ Ici t₀) with hJ
  have mem₁ : ∀ t ∈ J, t ≤ t₀ → t ∈ J₁ := by
    rintro t (h | h) hle
    · exact h.1
    · rw [le_antisymm hle h.2]; exact ht₁
  have mem₂ : ∀ t ∈ J, t₀ ≤ t → t ∈ J₂ := by
    rintro t (h | h) hge
    · rw [le_antisymm h.2 hge]; exact ht₂
    · exact h.1
  have memJ : ∀ t, (t ≤ t₀ → t ∈ J₁) → (t₀ ≤ t → t ∈ J₂) → t ∈ J := by
    intro t h1 h2
    rcases le_total t t₀ with h | h
    · exact Or.inl ⟨h1 h, h⟩
    · exact Or.inr ⟨h2 h, h⟩
  have E₁ : ∀ t, t ≤ t₀ → selfField ω (glueAt t₀ f₁ f₂) t = selfField ω f₁ t :=
    fun t h => selfField_congr_time (glueAt_of_le h)
  have E₂ : ∀ t, t₀ ≤ t → selfField ω (glueAt t₀ f₁ f₂) t = selfField ω f₂ t :=
    fun t h => selfField_congr_time (glueAt_of_ge h0 h)
  have hopen : IsOpen J := by
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    rcases lt_trichotomy t t₀ with h | h | h
    · exact ⟨J₁ ∩ Iio t₀, fun s hs => Or.inl ⟨hs.1, le_of_lt hs.2⟩,
        h₁.isOpen.inter isOpen_Iio, mem₁ t ht h.le, h⟩
    · refine ⟨J₁ ∩ J₂, fun s hs => memJ s (fun _ => hs.1) (fun _ => hs.2),
        h₁.isOpen.inter h₂.isOpen, ?_, ?_⟩
      · rw [h]; exact ht₁
      · rw [h]; exact ht₂
    · exact ⟨J₂ ∩ Ioi t₀, fun s hs => Or.inr ⟨hs.1, le_of_lt hs.2⟩,
        h₂.isOpen.inter isOpen_Ioi, mem₂ t ht h.le, h⟩
  have hconn : J.OrdConnected := by
    refine ⟨fun x hx y hy s hs => memJ s (fun hle => ?_) (fun hge => ?_)⟩
    · exact h₁.ordConnected.out (mem₁ x hx (hs.1.trans hle)) ht₁ ⟨hs.1, hle⟩
    · exact h₂.ordConnected.out ht₂ (mem₂ y hy (hge.trans hs.2)) ⟨hge, hs.2⟩
  have sub₁ : ∀ {X : Type} (q : ℝ × X), q ∈ J ×ˢ (univ : Set X) ∩ {q | q.1 ≤ t₀} →
      q ∈ J₁ ×ˢ (univ : Set X) := fun q hq => ⟨mem₁ q.1 hq.1.1 hq.2, trivial⟩
  have sub₂ : ∀ {X : Type} (q : ℝ × X), q ∈ J ×ˢ (univ : Set X) ∩ {q | t₀ ≤ q.1} →
      q ∈ J₂ ×ˢ (univ : Set X) := fun q hq => ⟨mem₂ q.1 hq.1.1 hq.2, trivial⟩
  refine ⟨hopen, hconn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C¹`
    have hdiff : DifferentiableOn ℝ (fun p : ℝ × Phase => glueAt t₀ f₁ f₂ p.1 p.2)
        (J ×ˢ univ) := by
      rintro ⟨t, z⟩ hq
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases lt_trichotomy t t₀ with h | h | h
      · exact (h₁.differentiableAt (mem₁ t hq.1 h.le) z).congr_of_eventuallyEq
          (glueAt_eventuallyEq_left h z)
      · rw [h]; exact (h₁.hasFDerivAt_glueAt h₂ ht₁ ht₂ h0 z).differentiableAt
      · exact (h₂.differentiableAt (mem₂ t hq.1 h.le) z).congr_of_eventuallyEq
          (glueAt_eventuallyEq_right h0 h z)
    have hfd₁ := h₁.contDiffOn.continuousOn_fderiv_of_isOpen (h₁.isOpen.prod isOpen_univ) le_rfl
    have hfd₂ := h₂.contDiffOn.continuousOn_fderiv_of_isOpen (h₂.isOpen.prod isOpen_univ) le_rfl
    have hcont : ContinuousOn (fderiv ℝ (fun p : ℝ × Phase => glueAt t₀ f₁ f₂ p.1 p.2))
        (J ×ˢ univ) :=
      continuousOn_of_le_ge (hfd₁.mono (sub₁ ·)) (hfd₂.mono (sub₂ ·))
        (fun q hq h => (h₁.fderiv_glueAt h₂ ht₁ ht₂ h0 q).1 h (mem₁ q.1 hq.1 h))
        (fun q hq h => (h₁.fderiv_glueAt h₂ ht₁ ht₂ h0 q).2 h (mem₂ q.1 hq.1 h))
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (hopen.prod isOpen_univ)).2
      ⟨hdiff, by simp, contDiffOn_zero.2 hcont⟩
  · intro t ht z
    rcases le_total t t₀ with h | h
    · rw [glueAt_of_le h]; exact h₁.nonneg t (mem₁ t ht h) z
    · rw [glueAt_of_ge h0 h]; exact h₂.nonneg t (mem₂ t ht h) z
  · intro t ht
    rcases le_total t t₀ with h | h
    · rw [glueAt_of_le h]; exact h₁.integrable t (mem₁ t ht h)
    · rw [glueAt_of_ge h0 h]; exact h₂.integrable t (mem₂ t ht h)
  · exact continuousOn_of_le_ge (h₁.field_continuous.mono (sub₁ ·))
      (h₂.field_continuous.mono (sub₂ ·)) (fun q _ h => by simp only [E₁ q.1 h])
      (fun q _ h => by simp only [E₂ q.1 h])
  · intro t ht
    rcases le_total t t₀ with h | h
    · rw [E₁ t h]; exact h₁.field_differentiable t (mem₁ t ht h)
    · rw [E₂ t h]; exact h₂.field_differentiable t (mem₂ t ht h)
  · exact continuousOn_of_le_ge (h₁.field_fderiv_continuous.mono (sub₁ ·))
      (h₂.field_fderiv_continuous.mono (sub₂ ·)) (fun q _ h => by simp only [E₁ q.1 h])
      (fun q _ h => by simp only [E₂ q.1 h])
  · intro a ha b hb
    have ha' : min a t₀ ∈ J₁ := by
      rcases le_total a t₀ with h | h
      · rw [min_eq_left h]; exact mem₁ a ha h
      · rw [min_eq_right h]; exact ht₁
    have hb' : max b t₀ ∈ J₂ := by
      rcases le_total b t₀ with h | h
      · rw [max_eq_right h]; exact ht₂
      · rw [max_eq_left h]; exact mem₂ b hb h
    obtain ⟨C₁, hC₁⟩ := h₁.field_bounded _ ha' t₀ ht₁
    obtain ⟨C₂, hC₂⟩ := h₂.field_bounded t₀ ht₂ _ hb'
    refine ⟨max C₁ C₂, fun t ht x => ?_⟩
    rcases le_total t t₀ with h | h
    · rw [E₁ t h]
      exact (hC₁ t ⟨(min_le_left a t₀).trans ht.1, h⟩ x).trans (le_max_left _ _)
    · rw [E₂ t h]
      exact (hC₂ t ⟨h, ht.2.trans (le_max_left b t₀)⟩ x).trans (le_max_right _ _)
  · intro t ht x v
    rcases le_total t t₀ with h | h
    · rw [(h₁.fderiv_glueAt h₂ ht₁ ht₂ h0 (t, (x, v))).1 h (mem₁ t ht h), E₁ t h]
      exact h₁.equation t (mem₁ t ht h) x v
    · rw [(h₁.fderiv_glueAt h₂ ht₁ ht₂ h0 (t, (x, v))).2 h (mem₂ t ht h), E₂ t h]
      exact h₂.equation t (mem₂ t ht h) x v

/-- Time shift (L, ~60 lines): the system is autonomous, so `t ↦ f (t - τ)` solves on `J + τ`.
Hint: as `IsClassicalVPSolutionOn.timeReverse`, with the affine map `(t, z) ↦ (t - τ, z)`
(`selfField` at time `t` of the shifted function is `selfField ω f (t - τ)`, by `rfl`). -/
theorem IsClassicalVPSolutionOn.timeShift {ω : ℝ} {J : Set ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolutionOn ω J f) (τ : ℝ) :
    IsClassicalVPSolutionOn ω ((fun t : ℝ => t - τ) ⁻¹' J) (fun t => f (t - τ)) := by
  set c : ℝ × Phase := (-τ, 0) with hc
  have hadd : ∀ p : ℝ × Phase, p + c = (p.1 - τ, p.2) := fun p => by
    rw [hc]; ext <;> simp [sub_eq_add_neg]
  have hG : (fun p : ℝ × Phase => f (p.1 - τ) p.2) =
      fun p => (fun q : ℝ × Phase => f q.1 q.2) (p + c) := by
    funext p; rw [hadd]
  have hmaps : MapsTo (fun p : ℝ × Phase => p + c) (((fun t : ℝ => t - τ) ⁻¹' J) ×ˢ univ)
      (J ×ˢ univ) := fun p hp => ⟨by show (p + c).1 ∈ J; rw [hadd]; exact hp.1, trivial⟩
  have hsh : Continuous (fun p : ℝ × Pos => (p.1 - τ, p.2)) := by fun_prop
  have hsh_maps : MapsTo (fun p : ℝ × Pos => (p.1 - τ, p.2))
      (((fun t : ℝ => t - τ) ⁻¹' J) ×ˢ univ) (J ×ˢ univ) := fun p hp => ⟨hp.1, trivial⟩
  refine ⟨hf.isOpen.preimage (continuous_sub_right τ), ⟨fun a ha b hb t ht => ?_⟩, ?_,
    fun t ht z => hf.nonneg (t - τ) ht z, fun t ht => hf.integrable (t - τ) ht, ?_,
    fun t ht => hf.field_differentiable (t - τ) ht, ?_, fun a ha b hb => ?_, ?_⟩
  · exact hf.ordConnected.out ha hb ⟨sub_le_sub_right ht.1 τ, sub_le_sub_right ht.2 τ⟩
  · show ContDiffOn ℝ 1 (fun p : ℝ × Phase => f (p.1 - τ) p.2) _
    rw [hG]
    have hS : ContDiffOn ℝ 1 (fun p : ℝ × Phase => p + c) univ := by fun_prop
    exact hf.contDiffOn.comp (hS.mono (subset_univ _)) hmaps
  · exact hf.field_continuous.comp hsh.continuousOn hsh_maps
  · exact hf.field_fderiv_continuous.comp hsh.continuousOn hsh_maps
  · obtain ⟨C, hC⟩ := hf.field_bounded (a - τ) ha (b - τ) hb
    exact ⟨C, fun t ht x => hC (t - τ) ⟨sub_le_sub_right ht.1 τ, sub_le_sub_right ht.2 τ⟩ x⟩
  · intro t ht x v
    show fderiv ℝ (fun p : ℝ × Phase => f (p.1 - τ) p.2) (t, (x, v))
      (1, (v, selfField ω f (t - τ) x)) = 0
    rw [hG, fderiv_comp_add_right (f := fun q : ℝ × Phase => f q.1 q.2), hadd]
    exact hf.equation (t - τ) ht x v

/-- Exhaustion (L-M, ~100 lines): if `f` agrees on each `J n` (increasing) with a classical
solution `F n` on `J n`, then `f` is a classical solution on `⋃ n, J n`. Hint: every property but
`field_bounded` is local in `t` (copy the `loc` argument of `exists_vpSolution_on_union`); for
`[a, b]` with `a ∈ J n`, `b ∈ J m`, both lie in `J (max n m)` (monotone), so `[a, b] ⊆ J (max n m)`
(`ordConnected`) and the bound of `F (max n m)` applies; `isOpen_iUnion`, and the union of an
increasing family of intervals is an interval. -/
theorem IsClassicalVPSolutionOn.of_iUnion {ω : ℝ} {J : ℕ → Set ℝ} (hJ : Monotone J)
    {F : ℕ → ℝ → Phase → ℝ} (hF : ∀ n, IsClassicalVPSolutionOn ω (J n) (F n))
    {f : ℝ → Phase → ℝ} (hf : ∀ n, ∀ t ∈ J n, f t = F n t) :
    IsClassicalVPSolutionOn ω (⋃ n, J n) f := by
  have E : ∀ n, ∀ t ∈ J n, selfField ω f t = selfField ω (F n) t :=
    fun n t ht => selfField_congr_time (hf n t ht)
  have loc : ∀ n, ∀ p : ℝ × Phase, p.1 ∈ J n →
      (fun q : ℝ × Phase => f q.1 q.2) =ᶠ[𝓝 p] fun q => F n q.1 q.2 := by
    intro n p hp
    filter_upwards [((hF n).isOpen.prod isOpen_univ).mem_nhds (mk_mem_prod hp (mem_univ p.2))]
      with q hq
    rw [hf n q.1 hq.1]
  have nbhd : ∀ {X : Type} [TopologicalSpace X] (p : ℝ × X), p ∈ (⋃ n, J n) ×ˢ (univ : Set X) →
      ∃ n, IsOpen (J n ×ˢ (univ : Set X)) ∧ p ∈ J n ×ˢ (univ : Set X) := by
    intro X _ p hp
    obtain ⟨n, hn⟩ := mem_iUnion.1 hp.1
    exact ⟨n, (hF n).isOpen.prod isOpen_univ, hn, mem_univ _⟩
  refine ⟨isOpen_iUnion fun n => (hF n).isOpen, ⟨fun a ha b hb t ht => ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    obtain ⟨m, hm⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨max n m, (hF (max n m)).ordConnected.out (hJ (le_max_left n m) hn)
      (hJ (le_max_right n m) hm) ht⟩
  · refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨n, hno, hn⟩ := nbhd p hp
    refine ⟨_, hno, hn, ((hF n).contDiffOn.mono inter_subset_right).congr fun q hq => ?_⟩
    exact congrFun (hf n q.1 hq.2.1) q.2
  · intro t ht z
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    rw [hf n t hn]; exact (hF n).nonneg t hn z
  · intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    rw [hf n t hn]; exact (hF n).integrable t hn
  · refine continuousOn_of_locally_continuousOn fun p hp => ?_
    obtain ⟨n, hno, hn⟩ := nbhd p hp
    refine ⟨_, hno, hn, ((hF n).field_continuous.mono inter_subset_right).congr fun q hq => ?_⟩
    rw [E n q.1 hq.2.1]
  · intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    rw [E n t hn]; exact (hF n).field_differentiable t hn
  · refine continuousOn_of_locally_continuousOn fun p hp => ?_
    obtain ⟨n, hno, hn⟩ := nbhd p hp
    refine ⟨_, hno, hn,
      ((hF n).field_fderiv_continuous.mono inter_subset_right).congr fun q hq => ?_⟩
    rw [E n q.1 hq.2.1]
  · intro a ha b hb
    obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    obtain ⟨m, hm⟩ := mem_iUnion.1 hb
    have ha' := hJ (le_max_left n m) hn
    have hb' := hJ (le_max_right n m) hm
    obtain ⟨C, hC⟩ := (hF (max n m)).field_bounded a ha' b hb'
    refine ⟨C, fun t ht x => ?_⟩
    rw [E (max n m) t ((hF (max n m)).ordConnected.out ha' hb' ht)]
    exact hC t ht x
  · intro t ht x v
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    rw [(loc n (t, (x, v)) hn).fderiv_eq, E n t hn]
    exact (hF n).equation t hn x v

end CoulombCutoff
