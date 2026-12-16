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
  classical
  have hagree : ∀ t ∈ J₁ ∩ J₂, f₁ t = f₂ t :=
    vp_solution_unique_on hω
      (h₁.mono (h₁.isOpen.inter h₂.isOpen) (h₁.ordConnected.inter h₂.ordConnected)
        Set.inter_subset_left)
      (h₂.mono (h₁.isOpen.inter h₂.isOpen) (h₁.ordConnected.inter h₂.ordConnected)
        Set.inter_subset_right) ⟨ht₁, ht₂⟩ h0
  set f : ℝ → Phase → ℝ := fun t => if t ∈ J₁ then f₁ t else f₂ t with hfdef
  have e1 : ∀ t ∈ J₁, f t = f₁ t := fun t ht => by simp [hfdef, ht]
  have e2 : ∀ t ∈ J₂, f t = f₂ t := fun t ht => by
    by_cases h : t ∈ J₁
    · rw [e1 t h]; exact hagree t ⟨h, ht⟩
    · simp [hfdef, h]
  -- local agreement in `(t, z)`
  have loc : ∀ (J : Set ℝ) (g : ℝ → Phase → ℝ), IsOpen J → (∀ t ∈ J, f t = g t) →
      ∀ p : ℝ × Phase, p.1 ∈ J →
        (fun q : ℝ × Phase => f q.1 q.2) =ᶠ[𝓝 p] fun q => g q.1 q.2 := by
    intro J g hJ he p hp
    filter_upwards [(hJ.prod isOpen_univ).mem_nhds (Set.mk_mem_prod hp (Set.mem_univ p.2))]
      with q hq
    rw [he q.1 hq.1]
  have hopen : IsOpen (J₁ ∪ J₂) := h₁.isOpen.union h₂.isOpen
  have hconn : (J₁ ∪ J₂).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hseg : ∀ {J : Set ℝ}, J.OrdConnected → t₀ ∈ J → ∀ x ∈ J, ∀ z, x ≤ z → z ≤ t₀ → z ∈ J :=
      fun hJ ht x hx z h1 h2 => hJ.out hx ht ⟨h1, h2⟩
    have hseg' : ∀ {J : Set ℝ}, J.OrdConnected → t₀ ∈ J → ∀ y ∈ J, ∀ z, t₀ ≤ z → z ≤ y → z ∈ J :=
      fun hJ ht y hy z h1 h2 => hJ.out ht hy ⟨h1, h2⟩
    rcases le_total z t₀ with hz0 | hz0
    · rcases hx with hx | hx
      · exact Or.inl (hseg h₁.ordConnected ht₁ x hx z hz.1 hz0)
      · exact Or.inr (hseg h₂.ordConnected ht₂ x hx z hz.1 hz0)
    · rcases hy with hy | hy
      · exact Or.inl (hseg' h₁.ordConnected ht₁ y hy z hz0 hz.2)
      · exact Or.inr (hseg' h₂.ordConnected ht₂ y hy z hz0 hz.2)
  -- the selfield on each piece
  have E1 : ∀ t ∈ J₁, selfField ω f t = selfField ω f₁ t := fun t ht => selfField_congr_time (e1 t ht)
  have E2 : ∀ t ∈ J₂, selfField ω f t = selfField ω f₂ t := fun t ht => selfField_congr_time (e2 t ht)
  refine ⟨f, ⟨hopen, hconn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, e1, e2⟩
  · -- C¹
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    rcases hp.1 with h | h
    · refine ⟨J₁ ×ˢ Set.univ, h₁.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₁.contDiffOn.mono Set.inter_subset_right).congr fun q hq => ?_
      exact congrFun (e1 q.1 hq.2.1) q.2
    · refine ⟨J₂ ×ˢ Set.univ, h₂.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₂.contDiffOn.mono Set.inter_subset_right).congr fun q hq => ?_
      exact congrFun (e2 q.1 hq.2.1) q.2
  · intro t ht z
    rcases ht with h | h
    · rw [e1 t h]; exact h₁.nonneg t h z
    · rw [e2 t h]; exact h₂.nonneg t h z
  · intro t ht
    rcases ht with h | h
    · rw [e1 t h]; exact h₁.integrable t h
    · rw [e2 t h]; exact h₂.integrable t h
  · refine continuousOn_of_locally_continuousOn fun p hp => ?_
    rcases hp.1 with h | h
    · refine ⟨J₁ ×ˢ Set.univ, h₁.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₁.field_continuous.mono Set.inter_subset_right).congr fun q hq => ?_
      rw [E1 q.1 hq.2.1]
    · refine ⟨J₂ ×ˢ Set.univ, h₂.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₂.field_continuous.mono Set.inter_subset_right).congr fun q hq => ?_
      rw [E2 q.1 hq.2.1]
  · intro t ht
    rcases ht with h | h
    · rw [E1 t h]; exact h₁.field_differentiable t h
    · rw [E2 t h]; exact h₂.field_differentiable t h
  · refine continuousOn_of_locally_continuousOn fun p hp => ?_
    rcases hp.1 with h | h
    · refine ⟨J₁ ×ˢ Set.univ, h₁.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₁.field_fderiv_continuous.mono Set.inter_subset_right).congr fun q hq => ?_
      rw [E1 q.1 hq.2.1]
    · refine ⟨J₂ ×ˢ Set.univ, h₂.isOpen.prod isOpen_univ, ⟨h, Set.mem_univ _⟩, ?_⟩
      refine (h₂.field_fderiv_continuous.mono Set.inter_subset_right).congr fun q hq => ?_
      rw [E2 q.1 hq.2.1]
  · -- boundedness on compact subintervals: split at `t₀`
    intro a ha b hb
    have piece : ∀ x ∈ J₁ ∪ J₂, ∃ C : ℝ, ∀ t ∈ Set.uIcc x t₀, ∀ y, ‖selfField ω f t y‖ ≤ C := by
      intro x hx
      rcases hx with h | h
      · obtain ⟨C, hC⟩ := h₁.field_bounded (min x t₀) (by rcases min_choice x t₀ with e | e <;>
            rw [e] <;> assumption) (max x t₀) (by rcases max_choice x t₀ with e | e <;>
            rw [e] <;> assumption)
        refine ⟨C, fun t ht y => ?_⟩
        have htJ : t ∈ J₁ := h₁.ordConnected.uIcc_subset h ht₁ ht
        rw [E1 t htJ]; exact hC t ht y
      · obtain ⟨C, hC⟩ := h₂.field_bounded (min x t₀) (by rcases min_choice x t₀ with e | e <;>
            rw [e] <;> assumption) (max x t₀) (by rcases max_choice x t₀ with e | e <;>
            rw [e] <;> assumption)
        refine ⟨C, fun t ht y => ?_⟩
        have htJ : t ∈ J₂ := h₂.ordConnected.uIcc_subset h ht₂ ht
        rw [E2 t htJ]; exact hC t ht y
    obtain ⟨Ca, hCa⟩ := piece a ha
    obtain ⟨Cb, hCb⟩ := piece b hb
    refine ⟨max Ca Cb, fun t ht y => ?_⟩
    rcases le_total t t₀ with h | h
    · have : t ∈ Set.uIcc a t₀ := Set.mem_uIcc.2 (Or.inl ⟨ht.1, h⟩)
      exact (hCa t this y).trans (le_max_left _ _)
    · have : t ∈ Set.uIcc b t₀ := Set.mem_uIcc.2 (Or.inr ⟨h, ht.2⟩)
      exact (hCb t this y).trans (le_max_right _ _)
  · intro t ht x v
    rcases ht with h | h
    · rw [(loc J₁ f₁ h₁.isOpen e1 (t, (x, v)) h).fderiv_eq, E1 t h]
      exact h₁.equation t h x v
    · rw [(loc J₂ f₂ h₂.isOpen e2 (t, (x, v)) h).fderiv_eq, E2 t h]
      exact h₂.equation t h x v

end CoulombCutoff
