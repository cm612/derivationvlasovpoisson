module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Quantitative bound on the core transition

The manuscript fixes `ζ`; all constants may depend on it.  In statements where the constants are chosen before the data of the problem, the dependence is through a bound of `ζ` and of its first three
derivatives (`CutoffBound`).  Every admissible `ζ` has such a bound (`Cutoff.exists_bound`), so that nothing is assumed in the main theorems.
-/

@[expose] public section

namespace ChaosF

open Set
open scoped ContDiff

/-- `|ζ^{(j)}| ≤ C` on `[0,∞)`, `j ≤ 3`. -/
def CutoffBound (C : ℝ) (ζ : ℝ → ℝ) : Prop := ∀ j ≤ 3, ∀ r, 0 ≤ r → ‖iteratedDerivWithin j ζ (Ici 0) r‖ ≤ C

theorem CutoffBound.mono {C C' : ℝ} {ζ : ℝ → ℝ} (h : CutoffBound C ζ) (hC : C ≤ C') : CutoffBound C' ζ :=
  fun j hj r hr => (h j hj r hr).trans hC

theorem Cutoff.exists_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) : ∃ C : ℝ, 0 < C ∧ CutoffBound C ζ := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hcont : ∀ j : ℕ, ContinuousOn (iteratedDerivWithin j ζ (Ici 0)) (Ici 0) := fun j =>
    hζ.smooth.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hu
  have hb : ∀ j : ℕ, ∃ C : ℝ, ∀ r, 0 ≤ r → ‖iteratedDerivWithin j ζ (Ici 0) r‖ ≤ C := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn ((hcont j).mono fun r hr => hr.1)
    refine ⟨max C 0, fun r hr => ?_⟩
    rcases le_or_gt r 2 with h2 | h2
    · exact (hC r ⟨hr, h2⟩).trans (le_max_left _ _)
    · have hz : iteratedDerivWithin j ζ (Ici 0) r = 0 := by
        have h2' : ζ =ᶠ[nhds r] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (show (1 : ℝ) < r by linarith)) fun x hx => hζ.zero_of_ge x (le_of_lt hx)
        have h1 : iteratedDerivWithin j ζ (Ici 0) r = iteratedDeriv j ζ r :=
          iteratedDerivWithin_eq_iteratedDeriv hu ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h2') hr
        rw [h1, Filter.EventuallyEq.iteratedDeriv_eq j h2']
        simp
      rw [hz]; simp
  choose C hC using hb
  refine ⟨1 + ∑ j ∈ Finset.range 4, |C j|, by positivity, fun j hj r hr => (hC j r hr).trans ?_⟩
  have := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith [le_abs_self (C j)]

end ChaosF
