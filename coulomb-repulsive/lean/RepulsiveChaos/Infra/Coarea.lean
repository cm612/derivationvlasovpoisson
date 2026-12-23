module

public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # V2: one-dimensional level crossings and excursions. -/
@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Deep complete excursion below a level on a closed interval. -/
def DeepExcursion (r : ℝ → ℝ) (T ρ : ℝ) (e : ℝ × ℝ) : Prop :=
  0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ T ∧ r e.1 = ρ ∧ r e.2 = ρ ∧
    (∀ s ∈ Ioo e.1 e.2, r s < ρ) ∧ ∃ s ∈ Ioo e.1 e.2, r s < ρ/2

def CriticalValues (r : ℝ → ℝ) (T : ℝ) : Set ℝ :=
  r '' {t | t ∈ Icc 0 T ∧ deriv r t = 0}

/-- V2: Sard in one dimension, proof by derivative-zero image measure lemma. -/
theorem criticalValues_null (r : ℝ → ℝ) (T : ℝ) (hr : ContDiff ℝ 1 r) :
    volume (CriticalValues r T) = 0 := by
  sorry

/-- Deep passages have disjoint interiors and finite number at positive levels.
Polynomial cap on derivative yields a real bound, not an infinite cardinal. -/
theorem deepExcursion_finite (r : ℝ → ℝ) {T ρ M : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hr : ContDiff ℝ 1 r) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ es : Finset (ℝ × ℝ),
      (∀ e, e ∈ es ↔ DeepExcursion r T ρ e) ∧
      (∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2)) ∧
      (es.card : ℝ) * ρ ≤ M*T := by
  sorry

def regularCrossing (r : ℝ → ℝ) (T ρ t : ℝ) : Prop :=
  t ∈ Ioo 0 T ∧ r t = ρ ∧ deriv r t ≠ 0

noncomputable def crossingWeight (r : ℝ → ℝ) (T : ℝ)
    (w : ℝ → ℝ≥0∞) (ρ : ℝ) : ℝ≥0∞ :=
  ∑' t : ℝ, if regularCrossing r T ρ t then w t else 0

/-- V2: weighted coarea by countably many monotone components, with measurable
level integrand. Critical values null by V2/criticalValues_null. -/
theorem level_coarea (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (crossingWeight r T w) volume ∧
      (∫⁻ ρ, crossingWeight r T w ρ) =
        (∫⁻ t in Ioo 0 T, w t * ENNReal.ofReal |deriv r t|) := by
  sorry

/-- V2: measurable enumeration of deep paired passages. Rather than measurable choice,
the proof enumerates rational interior witnesses and takes the first witness.
Values outside the valid indices are irrelevant. -/
theorem excursions_enumerable (r : ℝ → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ,
      Measurable count ∧ (∀ n, Measurable (pairs n)) ∧
      ∀ ρ ∈ Icc (1/2:ℝ) 1,
      (∀ n < count ρ, DeepExcursion r T ρ (pairs n ρ)) ∧
      (∀ e, DeepExcursion r T ρ e → ∃ n < count ρ, pairs n ρ = e) ∧
      (∀ i j, i < count ρ → j < count ρ → pairs i ρ = pairs j ρ → i=j) := by
  sorry

/-- V2: weighted bound controls increase of completed-exit sums on prefixes. -/
theorem deep_exits_increment (r : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ × ℝ → ℝ≥0∞)
    (hwm : Measurable (Function.uncurry w)) (B : ℝ) (hB : 0 ≤ B)
    (hwb : ∀ ρ e, w ρ e ≤ ENNReal.ofReal B) :
    (∫⁻ ρ in Icc (1/2:ℝ) 1,
      ∑' e : ℝ × ℝ, if DeepExcursion r t ρ e ∧ s < e.2 then w ρ e else 0) ≤
      ENNReal.ofReal B * (∫⁻ u in Ioc s t, ENNReal.ofReal |deriv r u|) := by
  sorry

def CompleteExcursion (r : ℝ → ℝ) (T ρ : ℝ) (e : ℝ × ℝ) : Prop :=
  0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ T ∧ r e.1 = ρ ∧ r e.2 = ρ ∧
    ∀ s ∈ Ioo e.1 e.2, r s < ρ

/-- V2: at regular levels complete excursions pair inward/outward crossings,
    with at most two unpaired crossings at interval boundaries. -/
theorem crossing_pairs (r : ℝ → ℝ) {T ρ : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ CriticalValues r T)
    (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) :
    ∃ crossings : Finset ℝ, ∃ passages : Finset (ℝ × ℝ), ∃ unmatched : Finset ℝ,
      (∀ t, t ∈ crossings ↔ regularCrossing r T ρ t) ∧
      (∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e) ∧
      (∀ e ∈ passages, e.1 ∈ crossings ∧ e.2 ∈ crossings ∧
        deriv r e.1 < 0 ∧ 0 < deriv r e.2) ∧
      unmatched ⊆ crossings ∧ unmatched.card ≤ 2 ∧
      (∀ t ∈ crossings, t ∈ unmatched ↔
        ∀ e ∈ passages, t ≠ e.1 ∧ t ≠ e.2) := by
  sorry

end RepulsiveChaos
