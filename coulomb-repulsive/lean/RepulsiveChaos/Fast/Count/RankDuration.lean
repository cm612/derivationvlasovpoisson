module
public import RepulsiveChaos.Fast.PassageDefs
public import RepulsiveChaos.Fast.Impact.Oscillation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

def ActiveAt {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n)
    (e : ℝ × ℝ) : Prop :=
  i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2

/-- P1.1: uniqueness from disjoint interiors. -/
theorem retained_interior_unique {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n)
    {e e' : ℝ × ℝ} (he : retainedExcursion a H s rho i j e) (he' : retainedExcursion a H s rho i j e')
    {τ : ℝ} (h : τ ∈ Ioo e.1 e.2) (h' : τ ∈ Ioo e'.1 e'.2) : e = e' := by
  by_contra hn
  exact Set.disjoint_left.mp (deep_excursion_disjoint he.1 he'.1 hn) h h'

/-- P1.2 corrected quantifier: if no excursion is active, duration is zero;
if one is active, duration is its length. -/
theorem active_duration_cases {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) :
    ((¬ ∃ e, ActiveAt p a H s rho c τ i j e) → activeFastDurationENN p a H s rho c τ i j = 0) ∧
    ∀ e, ActiveAt p a H s rho c τ i j e →
      activeFastDurationENN p a H s rho c τ i j = ENNReal.ofReal (e.2-e.1) := by
  classical
  constructor
  · intro h
    unfold activeFastDurationENN
    have h0 (e : ℝ × ℝ) : ¬ ActiveAt p a H s rho c τ i j e := fun he => h ⟨e,he⟩
    simp_rw [show ∀ e : ℝ × ℝ, ¬ (i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2) from h0,if_false,tsum_zero]
  · intro e he
    unfold activeFastDurationENN
    rw [tsum_eq_single e]
    · exact if_pos he
    · intro e' hne
      apply if_neg
      intro he'
      exact hne (retained_interior_unique a H s rho i j he'.2.1 he.2.1 he'.2.2.2 he.2.2.2)

/-- A stronger finiteness fact does not require regularity of the trajectories. -/
theorem active_duration_finite_checked {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j < ⊤ := by
  classical
  rcases em (∃ e,ActiveAt p a H s rho c τ i j e) with ⟨e,he⟩|hn
  · rw [(active_duration_cases p a H s rho c τ i j).2 e he]
    exact ENNReal.ofReal_lt_top
  · rw [(active_duration_cases p a H s rho c τ i j).1 hn]
    exact ENNReal.zero_lt_top

theorem retainedExcursion_symm {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n) (e : ℝ × ℝ) :
    retainedExcursion a H s rho i j e ↔ retainedExcursion a H s rho j i e := by
  unfold retainedExcursion
  have hR : (fun τ => scaledR a H τ i j) = fun τ => scaledR a H τ j i := by
    funext τ
    exact pressure_relR_symm a (τ/H) i j
  have hW (τ : ℝ) : ‖scaledW a H τ i j‖ = ‖scaledW a H τ j i‖ := norm_sub_rev _ _
  rw [hR,hW e.1,hW e.2]

theorem fastPassage_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H c : ℝ) (i j : Fin n) (e : ℝ × ℝ) :
    fastPassage p a H c i j e ↔ fastPassage p a H c j i e := by
  unfold fastPassage
  simp_rw [add_comm (localCountM a H _ i) (localCountM a H _ j)]

/-- P1.3: symmetry of the active duration. -/
theorem active_duration_symm {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j = activeFastDurationENN p a H s rho c τ j i := by
  classical
  unfold activeFastDurationENN
  apply tsum_congr
  intro e
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h,retainedExcursion_symm a H s rho i j e,fastPassage_symm p a H c i j e]

/-- Positive duration provides its unique active excursion. -/
theorem active_duration_exists {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) (r : ℝ) (hr : 0 < r) (hd : r ≤ activeFastDuration p a H s rho c τ i j) :
    ∃ e, ActiveAt p a H s rho c τ i j e ∧ r ≤ e.2-e.1 := by
  classical
  rcases em (∃ e,ActiveAt p a H s rho c τ i j e) with ⟨e,he⟩|hn
  · refine ⟨e,he,?_⟩
    unfold activeFastDuration at hd
    rw [(active_duration_cases p a H s rho c τ i j).2 e he,ENNReal.toReal_ofReal (sub_nonneg.mpr he.2.1.1.2.1.le)] at hd
    exact hd
  · unfold activeFastDuration at hd
    rw [(active_duration_cases p a H s rho c τ i j).1 hn,ENNReal.toReal_zero] at hd
    linarith

end RepulsiveChaos
