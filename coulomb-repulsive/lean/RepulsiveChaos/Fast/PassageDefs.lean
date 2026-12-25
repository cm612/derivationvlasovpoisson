module
public import RepulsiveChaos.Fast.Metric.Defs

/-! Definitions of the fast-passage section, moved verbatim from `Fast/Passages.lean`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

noncomputable def localCountM {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), (1+scaledR a H τ i j)^(-3:ℝ)

def fastPassage {n : ℕ} (p : StressParams) (a : StressPaths n) (H c : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  ell p H*(e.2-e.1)*(∫ τ in Icc e.1 e.2, localCountM a H τ i+localCountM a H τ j) ≤ c

def fastExteriorGood {n : ℕ} (a : StressPaths n) (H c : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  (e.2-e.1)*(∫ τ in Icc e.1 e.2, (‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2) ≤ c

noncomputable def activeFastDurationENN {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ≥0∞ := by
  classical
  exact ∑' e : ℝ × ℝ, if i ≠ j ∧ retainedExcursion a H s rho i j e ∧
    fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2 then ENNReal.ofReal (e.2-e.1) else 0

noncomputable def activeFastDuration {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ :=
  (activeFastDurationENN p a H s rho c τ i j).toReal

noncomputable def fastDirection {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) : Pos :=
  ‖scaledW a H τ i j‖⁻¹ • scaledW a H τ i j

noncomputable def impactParameter {n : ℕ} (a : StressPaths n) (H : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : ℝ :=
  sSup ((fun τ => crossNorm (relX a (τ/H) i j) (fastDirection a H τ i j)) '' Icc e.1 e.2)

noncomputable def stressYVec {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : Pos :=
  if i=j then 0 else Real.sqrt (scaledStress p a H τ i j) • scaledN a H τ i j

end RepulsiveChaos
