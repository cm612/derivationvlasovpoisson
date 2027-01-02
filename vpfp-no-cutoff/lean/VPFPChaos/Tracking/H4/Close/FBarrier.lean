module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.ContinuousOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Integral form of the barrier (item A)

If `c(r) = c0 + ∫_0^r c'` with `0 ≤ c' ≤ K` measurable, `u b - u a ≤ ∫_a^b F` for `0 ≤ a ≤ b ≤ T`,
`F` integrable, and `F x ≤ c' x u x` wherever `e^{c x} < u x`, then `u ≤ e^c` on `[0,T]`.

Proof: let `σ = sup {x ≤ r0 : u x ≤ e^{c x}}`. Passing to the limit along the set gives
`u r ≤ v r := e^{c σ} + ∫_σ^r F` on `[σ, r0]`. On `(σ, r0]` one has `F ≤ c' v`, so the
integrating factor `v e^{-(c - c σ)}` is absolutely continuous with a.e. nonpositive derivative,
hence nonincreasing, which gives `v r0 ≤ e^{c r0}`.

Main declaration: `trkBarrier_integral_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set Filter

/-- Integral form of the barrier: `u r0 ≤ e^{c r0}` for `r0 ∈ [0,T]`. -/
theorem trkBarrier_integral_le {T c0 : ℝ} (hT : 0 ≤ T) (c' c u F : ℝ → ℝ)
    (hc'i : IntervalIntegrable c' volume 0 T) (hc'0 : ∀ x ∈ Icc (0 : ℝ) T, 0 ≤ c' x)
    (hu : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ u r)
    (hu0 : u 0 ≤ Real.exp (c 0))
    (hc : ∀ r ∈ Icc (0 : ℝ) T, c r = c0 + ∫ s in (0 : ℝ)..r, c' s)
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → u b - u a ≤ ∫ x in a..b, F x)
    (hFi : IntervalIntegrable F volume 0 T)
    (hFc : ∀ x ∈ Icc (0 : ℝ) T, Real.exp (c x) < u x → F x ≤ c' x * u x)
    (r0 : ℝ) (hr0 : r0 ∈ Icc (0 : ℝ) T) :
    u r0 ≤ Real.exp (c r0) := by
  have hmemT : ∀ x ∈ Icc (0 : ℝ) T, x ∈ uIcc 0 T := fun x hx => by
    rw [uIcc_of_le hT]; exact hx
  set P : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, F s with hP
  set Ccc : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, c' s with hCcc
  have hPac : AbsolutelyContinuousOnInterval P 0 T :=
    hFi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hCac : AbsolutelyContinuousOnInterval Ccc 0 T :=
    hc'i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hPcont : ContinuousOn P (uIcc 0 T) := hPac.continuousOn
  have hCcont : ContinuousOn Ccc (uIcc 0 T) := hCac.continuousOn
  have hsubT : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
      IntervalIntegrable F volume a b := fun a b ha hb =>
    hFi.mono_set (uIcc_subset_uIcc (hmemT a ha) (hmemT b hb))
  -- the set of good points and its supremum
  set S : Set ℝ := {x | x ∈ Icc (0 : ℝ) r0 ∧ u x ≤ Real.exp (c x)} with hS
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr0.1⟩, hu0⟩
  have hne : S.Nonempty := ⟨0, hS0⟩
  have hbdd : BddAbove S := ⟨r0, fun x hx => hx.1.2⟩
  set σ : ℝ := sSup S with hσ
  have hσ0 : 0 ≤ σ := le_csSup hbdd hS0
  have hσr : σ ≤ r0 := csSup_le hne (fun x hx => hx.1.2)
  have hxσ : ∀ x ∈ S, x ≤ σ := fun x hx => le_csSup hbdd hx
  have hσS : σ ∈ closure S := csSup_mem_closure hne hbdd
  have hσT : σ ∈ Icc (0 : ℝ) T := ⟨hσ0, hσr.trans hr0.2⟩
  have hsub : Icc (0 : ℝ) r0 ⊆ uIcc 0 T := fun x hx => hmemT x ⟨hx.1, hx.2.trans hr0.2⟩
  -- Claim 1: `u r ≤ e^{c σ} + (P r - P σ)` on `[σ, r0]`
  have claim1 : ∀ r ∈ Icc σ r0, u r ≤ Real.exp (c0 + Ccc σ) + (P r - P σ) := by
    intro r hr
    have hφcont : ContinuousOn (fun x => Real.exp (c0 + Ccc x) + (P r - P x)) (Icc 0 r0) := by
      apply ContinuousOn.add
      · exact Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.add (hCcont.mono hsub)))
      · exact continuousOn_const.sub (hPcont.mono hsub)
    have hclosed := hφcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := u r))
    have hSsub : S ⊆ Icc 0 r0 ∩ (fun x => Real.exp (c0 + Ccc x) + (P r - P x)) ⁻¹' Ici (u r) := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      have hxr : x ≤ r := (hxσ x hx).trans hr.1
      have hxT : x ∈ Icc (0 : ℝ) T := ⟨hx.1.1, hx.1.2.trans hr0.2⟩
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hσ0.trans hr.1, hr.2.trans hr0.2⟩
      have h1 := hint x r hx.1.1 hxr hrT.2
      have h2 : ∫ s in x..r, F s = P r - P x :=
        (intervalIntegral.integral_interval_sub_left (hsubT 0 r ⟨le_rfl, hT⟩ hrT) (hsubT 0 x ⟨le_rfl, hT⟩ hxT)).symm
      have h3 : u x ≤ Real.exp (c0 + Ccc x) := by
        have := hx.2
        rw [hc x hxT] at this
        exact this
      show u r ≤ Real.exp (c0 + Ccc x) + (P r - P x)
      linarith
    have hin := closure_minimal hSsub (hclosed) hσS
    exact hin.2
  -- the integrating factor argument
  have hσin : ∀ x ∈ Ioc σ r0, x ∈ Icc (0 : ℝ) T := fun x hx => ⟨hσ0.trans hx.1.le, hx.2.trans hr0.2⟩
  have hae1 := IntervalIntegrable.ae_hasDerivAt_integral hFi
  have hae2 := IntervalIntegrable.ae_hasDerivAt_integral hc'i
  have hdae : ∀ᵐ x ∂(volume.restrict (Ioc σ r0)),
      HasDerivAt P (F x) x ∧ HasDerivAt Ccc (c' x) x ∧ x ∈ Ioc σ r0 := by
    filter_upwards [ae_restrict_of_ae (hae1.and hae2), ae_restrict_mem measurableSet_Ioc]
      with x hx hxI
    exact ⟨hx.1 (hmemT x (hσin x hxI)) 0 left_mem_uIcc, hx.2 (hmemT x (hσin x hxI)) 0
      left_mem_uIcc, hxI⟩
  -- upper bound of `F` on `(σ, r0]`
  have hFv : ∀ x ∈ Ioc σ r0, F x ≤ c' x * (Real.exp (c0 + Ccc σ) + (P x - P σ)) := by
    intro x hx
    have hxS : x ∉ S := fun hxS => absurd (hxσ x hxS) (not_le.2 hx.1)
    have hlt : Real.exp (c x) < u x := by
      by_contra hle
      exact hxS ⟨⟨hσ0.trans hx.1.le, hx.2⟩, not_lt.1 hle⟩
    have hxT : x ∈ Icc (0 : ℝ) T := hσin x hx
    have hFx := hFc x hxT hlt
    have huv := claim1 x ⟨hx.1.le, hx.2⟩
    have hc'x := hc'0 x hxT
    calc F x ≤ c' x * u x := hFx
      _ ≤ c' x * (Real.exp (c0 + Ccc σ) + (P x - P σ)) := mul_le_mul_of_nonneg_left huv hc'x
  -- the integrating factor `h x = v x * exp(-(Ccc x - Ccc σ))`
  set A0 : ℝ := c0 + Ccc σ with hA0
  have hconst : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => k) 0 T := fun k =>
    ContDiffOn.absolutelyContinuousOnInterval
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => k) (uIcc 0 T))
  have hvAC : AbsolutelyContinuousOnInterval (fun x => Real.exp A0 + (P x - P σ)) 0 T :=
    (hconst _).add (hPac.sub (hconst _))
  have hgAC : AbsolutelyContinuousOnInterval (fun x => -Ccc x + Ccc σ) 0 T :=
    (hCac.neg).add (hconst _)
  have hgcont : ContinuousOn (fun x => -Ccc x + Ccc σ) (uIcc σ r0) :=
    (hgAC.mono (uIcc_subset_uIcc (hmemT σ hσT) (hmemT r0 hr0))).continuousOn
  obtain ⟨Mb, hMb⟩ := IsCompact.exists_bound_of_continuousOn isCompact_uIcc hgcont
  have hexpC : ContDiffOn ℝ 1 Real.exp (Icc (-Mb) Mb) :=
    (Real.contDiff_exp (n := 1)).contDiffOn
  obtain ⟨Kl, hKl⟩ := hexpC.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (fun x => -Ccc x + Ccc σ) (uIcc σ r0) (Icc (-Mb) Mb) := by
    intro x hx
    have := hMb x hx
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 this
  have hEAC : AbsolutelyContinuousOnInterval (fun x => Real.exp (-Ccc x + Ccc σ)) σ r0 :=
    hKl.comp_absolutelyContinuousOnInterval hmaps (hgAC.mono (uIcc_subset_uIcc (hmemT σ hσT) (hmemT r0 hr0)))
  have hvAC' : AbsolutelyContinuousOnInterval (fun x => Real.exp A0 + (P x - P σ)) σ r0 :=
    hvAC.mono (uIcc_subset_uIcc (hmemT σ hσT) (hmemT r0 hr0))
  have hhAC := hvAC'.mul hEAC
  have hFTC : ∫ x in σ..r0, deriv (fun x => (Real.exp A0 + (P x - P σ)) *
      Real.exp (-Ccc x + Ccc σ)) x =
      (Real.exp A0 + (P r0 - P σ)) * Real.exp (-Ccc r0 + Ccc σ) -
        (Real.exp A0 + (P σ - P σ)) * Real.exp (-Ccc σ + Ccc σ) :=
    hhAC.integral_deriv_eq_sub
  have hnonpos : ∫ x in σ..r0, deriv (fun x => (Real.exp A0 + (P x - P σ)) *
      Real.exp (-Ccc x + Ccc σ)) x ≤ 0 := by
    rw [intervalIntegral.integral_of_le hσr]
    apply integral_nonpos_of_ae
    filter_upwards [hdae] with x hx
    obtain ⟨h1, h2, hxI⟩ := hx
    have hPd : HasDerivAt (fun y => Real.exp A0 + (P y - P σ)) (F x) x :=
      (h1.sub_const (P σ)).const_add (Real.exp A0)
    have hgd : HasDerivAt (fun y => -Ccc y + Ccc σ) (-c' x) x := (h2.neg).add_const (Ccc σ)
    have hEd : HasDerivAt (fun y => Real.exp (-Ccc y + Ccc σ))
        (Real.exp (-Ccc x + Ccc σ) * (-c' x)) x := hgd.exp
    have hd : HasDerivAt (fun y => (Real.exp A0 + (P y - P σ)) * Real.exp (-Ccc y + Ccc σ))
        (F x * Real.exp (-Ccc x + Ccc σ) + (Real.exp A0 + (P x - P σ)) *
          (Real.exp (-Ccc x + Ccc σ) * (-c' x))) x := hPd.mul hEd
    rw [hd.deriv]
    have hFx := hFv x hxI
    have hE0 : 0 ≤ Real.exp (-Ccc x + Ccc σ) := (Real.exp_pos _).le
    have hring : F x * Real.exp (-Ccc x + Ccc σ) + (Real.exp A0 + (P x - P σ)) *
        (Real.exp (-Ccc x + Ccc σ) * (-c' x)) =
        Real.exp (-Ccc x + Ccc σ) * (F x - c' x * (Real.exp A0 + (P x - P σ))) := by ring
    rw [hring]
    show _ ≤ (0 : ℝ)
    exact mul_nonpos_of_nonneg_of_nonpos hE0 (by linarith)
  have hval : (Real.exp A0 + (P σ - P σ)) * Real.exp (-Ccc σ + Ccc σ) = Real.exp A0 := by
    simp
  have hle : (Real.exp A0 + (P r0 - P σ)) * Real.exp (-Ccc r0 + Ccc σ) ≤ Real.exp A0 := by
    rw [hFTC, hval] at hnonpos
    linarith
  have hv := claim1 r0 ⟨hσr, le_rfl⟩
  have hprod : Real.exp (-Ccc r0 + Ccc σ) * Real.exp (Ccc r0 - Ccc σ) = 1 := by
    rw [← Real.exp_add]; simp
  have key : Real.exp A0 + (P r0 - P σ) ≤ Real.exp (c0 + Ccc r0) := by
    calc Real.exp A0 + (P r0 - P σ)
        = ((Real.exp A0 + (P r0 - P σ)) * Real.exp (-Ccc r0 + Ccc σ)) *
            Real.exp (Ccc r0 - Ccc σ) := by rw [mul_assoc, hprod, mul_one]
      _ ≤ Real.exp A0 * Real.exp (Ccc r0 - Ccc σ) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = Real.exp (c0 + Ccc r0) := by
          rw [← Real.exp_add, hA0]; congr 1; ring
  rw [hc r0 hr0]
  exact le_trans hv key

end VPFPChaos.Tracking.H4.Close
