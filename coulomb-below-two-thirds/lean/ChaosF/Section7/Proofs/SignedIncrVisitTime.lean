module

public import ChaosF.Section6.Proofs.CoarseVisit

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A monotone projection with positive speed restricts all possible
encounter times to an interval of length at most four radii over speed. -/
theorem signed_incr_visit_time (g g' : ℝ → ℝ) (a b r w : ℝ) (hw : 0<w)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hs : ∀ t ∈ Icc a b, w ≤ g' t) :
    volume {t ∈ Icc a b | |g t| ≤ r} ≤ ENNReal.ofReal (4*r/w) := by
  let J := {t ∈ Icc a b | |g t| ≤ r}
  by_cases hn : J.Nonempty
  swap
  · rw [show {t ∈ Icc a b | |g t| ≤ r} = ∅ from Set.not_nonempty_iff_eq_empty.mp hn,measure_empty]
    exact bot_le
  obtain ⟨t₀,ht₀⟩ := hn
  have hm : MonotoneOn (fun t => g t-w*t) (Icc a b) := by
    have hder (t : ℝ) (ht : t∈Icc a b) :
        HasDerivAt (fun t => g t-w*t) (g' t-w) t := by
      have hh := (hd t ht).sub ((hasDerivAt_id t).const_mul w)
      change HasDerivAt (fun u => g u-w*u) (g' t-w*1) t at hh
      simpa only [mul_one] using hh
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hs t (interior_subset ht))
  have hdiam (u t : ℝ) (hu : u∈J) (ht : t∈J) (hut : u≤t) : t-u ≤ 2*r/w := by
    change u∈Icc a b ∧ |g u|≤r at hu
    change t∈Icc a b ∧ |g t|≤r at ht
    have h := hm hu.1 ht.1 hut
    exact (le_div_iff₀ hw).2 (by nlinarith [(abs_le.mp hu.2).1,(abs_le.mp ht.2).2])
  have hsub : J ⊆ Icc (t₀-2*r/w) (t₀+2*r/w) := by
    intro t ht
    have hr : 0≤r := (abs_nonneg (g t₀)).trans ht₀.2
    have hrad : 0≤2*r/w := by positivity
    rcases le_total t t₀ with h|h
    · exact ⟨by linarith [hdiam t t₀ ht ht₀ h],by linarith⟩
    · exact ⟨by linarith,by linarith [hdiam t₀ t ht₀ ht h]⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring

end ChaosF.S7
