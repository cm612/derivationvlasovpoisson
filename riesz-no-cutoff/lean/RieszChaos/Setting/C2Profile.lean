module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.PathLossProfile

/-!
# Two-derivative profile hypotheses for the Schatten chain

`C2Profile α T f` is the common weakening of `BaseProfile α T f` (all phase
derivative orders rapidly decreasing) and `PathLossProfile T f` (C², orders
`≤ 2` rapidly decreasing, `α = 2`).  It has the same fields as
`PathLossProfile` with the exponent `α` kept generic.  The Schatten chain
(`lemma_schatten`, TeX 2274–2276 and 2325) uses only phase derivatives of
order at most two, so it is stated with `C2Profile`.

`BaseProfile` and `PathLossProfile` both coerce to `C2Profile`, so every
statement proved for `C2Profile` applies to them.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- The two-derivative profile hypotheses: positivity, classical Vlasov
solution with exponent `α`, `C²` slices with rapid decay of orders `≤ 2`,
bounded Lipschitz field and velocity score, and initial mass one. -/
structure C2Profile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Positive time horizon. -/
  hT : 0 < T
  /-- Positivity of every time slice on `[0, T+1]`. -/
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  /-- Classical Vlasov solution with exponent `α` and its integrability fields. -/
  classical : IsClassicalVlasovOnInterval α T f
  /-- Each time slice is `C²` in the phase variable. -/
  contDiff_two : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t)
  /-- Uniform rapid decay through phase-derivative order two. -/
  rapid_decay_two : ∀ n : ℕ, n ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C
  /-- Bounded Lipschitz field. -/
  field_boundedLipschitz : UniformBoundedLipschitzField α T f
  /-- Bounded Lipschitz velocity score. -/
  score_boundedLipschitz : UniformBoundedLipschitzScore T f
  /-- Initial probability mass one. -/
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1

/-- Every `BaseProfile` is a two-derivative profile. -/
lemma BaseProfile.toC2 {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) :
    C2Profile α T f where
  hT := h.hT
  positive := h.positive
  classical := h.classical
  contDiff_two := fun t ht => (h.schwartz.contDiff t ht).of_le (by simp)
  rapid_decay_two := fun n _ k => h.schwartz.bound n k
  field_boundedLipschitz := h.field_boundedLipschitz
  score_boundedLipschitz := h.score_boundedLipschitz
  initial_mass_one := h.initial_mass_one

/-- Every `PathLossProfile` is a two-derivative profile with exponent `2`. -/
lemma PathLossProfile.toC2 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    C2Profile 2 T f where
  hT := h.hT
  positive := h.positive
  classical := h.classical
  contDiff_two := h.contDiff_two
  rapid_decay_two := h.rapid_decay_two
  field_boundedLipschitz := h.field_boundedLipschitz
  score_boundedLipschitz := h.score_boundedLipschitz
  initial_mass_one := h.initial_mass_one

instance {α T : ℝ} {f : ℝ → Phase → ℝ} : Coe (BaseProfile α T f) (C2Profile α T f) :=
  ⟨BaseProfile.toC2⟩

instance {T : ℝ} {f : ℝ → Phase → ℝ} : Coe (PathLossProfile T f) (C2Profile 2 T f) :=
  ⟨PathLossProfile.toC2⟩

/-- From `C2Profile`, `log f_t` is `C²` in the phase variables on `[0, T+1]`. -/
lemma C2Profile.log_contDiff_two {α T : ℝ} {f : ℝ → Phase → ℝ} (h : C2Profile α T f) :
    ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 2 (fun z : Phase => Real.log (f t z)) := by
  intro t ht
  exact (h.contDiff_two t ht).log (fun z => ne_of_gt (h.positive t ht z))

/-- On a `C2Profile`, the velocity slice `w ↦ log f_t(x, w)` is differentiable
at `v = z.2`, so the velocity score is a genuine gradient. -/
lemma C2Profile.differentiableAt_log_velocity {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : C2Profile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    DifferentiableAt ℝ (fun w : Pos => Real.log (f t (z.1, w))) z.2 := by
  have hlog : ContDiff ℝ 2 (fun z' : Phase => Real.log (f t z')) :=
    h.log_contDiff_two t ht
  have hdiff_phase : DifferentiableAt ℝ (fun z' : Phase => Real.log (f t z')) z :=
    (hlog.contDiffAt (x := z)).differentiableAt (by norm_num)
  have hlin : DifferentiableAt ℝ (fun w : Pos => (z.1, w)) z.2 := by
    fun_prop
  exact hdiff_phase.comp z.2 hlin

end RieszChaos
