module

public import CoulombCutoff.Short.S2Log.Stopping
public import CoulombCutoff.Short.S2Log.ExceptionalTimes
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Short.S2Log.Mesh
public import CoulombCutoff.Short.S2Log.Centred
public import CoulombCutoff.Short.S1Intro.LogBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Integration of `eq:centred` and one bootstrap step (Theorem 1, step 6)

Realises step 6 of the proof of rev4 Theorem 1 and R4.2.8 (node A.S2.13):
`|λ(t) - λ(s)| ≤ o(p) + 3 C B p (t - s)`, so that the stop is excluded for `t - s ≤ 1/(6C)`;
starting with `B = 1` and doubling `B` finitely many times gives `eq:log` on `[0,T]`.

Lean form: (i) `increment_bound_of_exceptional_times`: the real-analysis integration, for a
`C¹` function `g` (here `λ(·, Z₀)`) and a function `q` (here `P(·, Φ_· Z₀)`) with
`q t - q s = ∫_s^t Q̃` (`Q̃ = Q(·, Φ_· Z₀)`, interval integrable, `|Q̃| ≤ Lq`; F31) such that
`Q̃` is within `a` of `g'` outside an exceptional set of small measure; (ii) `bootstrap_step`, the
probabilistic one-step statement from `FixedTimeEstimate`: there is `τ₀ > 0` such that for every
`β ≥ 1` and `D > 0` the event `{λ(s) ≤ βp, ∃ t ∈ [s, s + τ₀], |λ(t) - λ(s)| > βp}` has
`initialLaw` measure `≤ C_D N^{-D}`, uniformly in the deterministic start time `s ∈ [0, T]`.
The assembly of the finitely many steps (Q4, Q6: bookkeeping of `A = 3B`, the number of
doublings `⌈T/τ₀⌉`) is `log_bound_of_fixed_time`.  Differs from the paper (Q6): the chaining of
exceptional events is made explicit there; here the step is for each `β` separately.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Integration along a trajectory (R4.2.8; A.S2.13): if `g' = g` is within `a` of `Q̃` off a
measurable set `E` of measure `≤ η`, `|g'| ≤ L`, `|Q̃| ≤ Lq` on `[s,t]`, `Q̃` is interval
integrable and `q t - q s = ∫_s^t Q̃`, then
`|(g t - g s) - (q t - q s)| ≤ a (t - s) + (L + Lq) η`. -/
theorem increment_bound_of_exceptional_times {g q g' Qt : ℝ → ℝ} {s t a L Lq η : ℝ} (hst : s ≤ t)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hLq : 0 ≤ Lq) (hη : 0 ≤ η)
    (hg : ∀ u ∈ Set.Icc s t, HasDerivAt g (g' u) u) (hgL : ∀ u ∈ Set.Icc s t, |g' u| ≤ L)
    (hQint : IntervalIntegrable Qt volume s t) (hq : q t - q s = ∫ r in s..t, Qt r)
    (hQL : ∀ u ∈ Set.Icc s t, |Qt u| ≤ Lq) {E : Set ℝ} (hE : MeasurableSet E)
    (hEη : volume E ≤ ENNReal.ofReal η)
    (hgood : ∀ u ∈ Set.Icc s t \ E, |g' u - Qt u| ≤ a) :
    |(g t - g s) - (q t - q s)| ≤ a * (t - s) + (L + Lq) * η := by
  -- `g'` is a.e. equal to `deriv g` on `[s, t]`, hence measurable there, and bounded
  have hcongr : ∀ u ∈ Set.Icc s t, g' u = deriv g u := fun u hu => (hg u hu).deriv.symm
  have hmeas : AEStronglyMeasurable g' (volume.restrict (Set.Ioc s t)) := by
    have h1 : AEStronglyMeasurable (deriv g) (volume.restrict (Set.Ioc s t)) :=
      (measurable_deriv g).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hcongr u ⟨hu.1.le, hu.2⟩).symm
  have hg'int : IntervalIntegrable g' volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound (C := L) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa using hgL u ⟨hu.1.le, hu.2⟩
  have hFTC : g t - g s = ∫ r in s..t, g' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hg u (by rwa [Set.uIcc_of_le hst] at hu)) hg'int).symm
  have hdiff : (g t - g s) - (q t - q s) = ∫ r in s..t, (g' r - Qt r) := by
    rw [hFTC, hq, intervalIntegral.integral_sub hg'int hQint]
  -- the dominating function
  set B : ℝ → ℝ := fun u => a + (L + Lq) * E.indicator (fun _ => (1 : ℝ)) u with hB
  have hBint : IntervalIntegrable B volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (integrable_const a).add (((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc s t))).indicator hE).const_mul _)
  have hbound : ‖∫ r in s..t, (g' r - Qt r)‖ ≤ ∫ r in s..t, B r := by
    apply intervalIntegral.norm_integral_le_of_norm_le hst _ hBint
    filter_upwards with u hu
    have hu' : u ∈ Set.Icc s t := ⟨hu.1.le, hu.2⟩
    by_cases huE : u ∈ E
    · simp only [hB, Set.indicator_of_mem huE, Real.norm_eq_abs]
      have := abs_sub (g' u) (Qt u)
      have h1 := hgL u hu'
      have h2 := hQL u hu'
      nlinarith
    · simp only [hB, Set.indicator_of_notMem huE, Real.norm_eq_abs]
      have := hgood u ⟨hu', huE⟩
      simpa using this
  have hBval : ∫ r in s..t, B r ≤ a * (t - s) + (L + Lq) * η := by
    rw [intervalIntegral.integral_of_le hst]
    have hI1 : IntegrableOn (fun _ : ℝ => a) (Set.Ioc s t) volume := by
      exact integrableOn_const (by simp)
    have hI2 : IntegrableOn (fun u => (L + Lq) * E.indicator (fun _ => (1 : ℝ)) u)
        (Set.Ioc s t) volume :=
      (((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc s t))).indicator hE).const_mul _)
    simp only [hB]
    rw [integral_add hI1 hI2, integral_const_mul, integral_const]
    have hind : ∫ x in Set.Ioc s t, E.indicator (fun _ => (1 : ℝ)) x
        = (volume.restrict (Set.Ioc s t)).real E := by
      rw [integral_indicator hE]; simp
    have hEreal : (volume.restrict (Set.Ioc s t)).real E ≤ η := by
      have h1 : (volume.restrict (Set.Ioc s t)) E ≤ ENNReal.ofReal η :=
        (Measure.restrict_apply_le _ _).trans hEη
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal hη] at h2
    have hu : (volume.restrict (Set.Ioc s t)).real Set.univ = t - s := by
      simp [Measure.real, Real.volume_Ioc, hst]
    rw [hind, hu, smul_eq_mul, mul_comm]
    nlinarith
  rw [hdiff, ← Real.norm_eq_abs]
  exact hbound.trans hBval

/-- One bootstrap step (rev4 Theorem 1, step 6; A.S2.13): from `FixedTimeEstimate`, there is
`τ₀ > 0` such that for all `β ≥ 1`, `D > 0` there is `C_D` with, for every deterministic
`s ∈ [0,T]`,
`initialLaw {λ(s) ≤ β p, ∃ t ∈ [s, min(T, s + τ₀)], β p < |λ(t) - λ(s)|} ≤ C_D N^{-D}`. -/
theorem bootstrap_step (hfix : FixedTimeEstimate) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ β : ℝ, 1 ≤ β → ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
        ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
          IsClassicalVPSolution ω f → f 0 = fin →
          ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
            IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            ∀ s ∈ Set.Icc (0 : ℝ) T,
              initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
                  ∃ t ∈ Set.Icc s (min T (s + τ₀)),
                    β * pScale N < |logRatio Φ f fin t Z₀ - logRatio Φ f fin s Z₀|} ≤
                ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
