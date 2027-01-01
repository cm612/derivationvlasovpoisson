module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# H4 barrier comparison for interval-integrable sources

This file proves the barrier comparison at the base of the H4 descending comparison.
Unlike the continuous-function barrier of `H4Support` and the scalar comparison of
`H4ComparisonScalar`, no time continuity of the nonnegative function `u` is assumed.
Only interval integrability of the source `F`, differentiability of the exponent `c`
with nonnegative bounded derivative, and the pointwise superlevel bound `F ≤ c' * u`
are used.  This removes the need to prove time continuity of `Y_k^q`: measurability is
already supplied by the support package.

Main declaration: `trkH4_barrier_l1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- **H4 barrier for interval-integrable sources.**  Let `u ≥ 0` and `c` differentiable on
`[0,T]` with nonnegative bounded derivative `c'`, and let `F` be interval integrable on every
subinterval of `[0,T]`.  If `u 0 ≤ exp (c 0)`, all increments satisfy
`u b - u a ≤ ∫ x in a..b, F x`, and `F x ≤ c' x * u x` on the strict superlevel set
`{exp (c x) < u x}`, then `u ≤ exp c` on `[0,T]`.  No continuity or measurability of `u` is
required. -/
theorem trkH4_barrier_l1
    {u c c' F : ℝ → ℝ} {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hc_cont : ContinuousOn c (Icc 0 T))
    (hc_deriv : ∀ x ∈ Icc 0 T, HasDerivAt c (c' x) x)
    (hc'_nn : ∀ x ∈ Icc 0 T, 0 ≤ c' x)
    (hc'_bound : ∀ x ∈ Icc 0 T, |c' x| ≤ K)
    (_hu_nn : ∀ x ∈ Icc 0 T, 0 ≤ u x)
    (hu0 : u 0 ≤ Real.exp (c 0))
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      u b - u a ≤ ∫ x in a..b, F x)
    (hF_le : ∀ x ∈ Icc 0 T, Real.exp (c x) < u x → F x ≤ c' x * u x)
    (hF_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable F volume a b) :
    ∀ r ∈ Icc 0 T, u r ≤ Real.exp (c r) := by
  classical
  -- The primitive of `F` from `0` is continuous on `[0,T]`.
  have hFint0T : IntervalIntegrable F volume 0 T := hF_int 0 T le_rfl hT le_rfl
  have hIntOn : IntegrableOn F (uIcc (0 : ℝ) T) volume := by
    rw [intervalIntegrable_iff'] at hFint0T
    exact hFint0T
  let P : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, F t
  have hPcont_u : ContinuousOn P (uIcc (0 : ℝ) T) :=
    intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := F) hIntOn
  have hPcont : ContinuousOn P (Icc (0 : ℝ) T) := by
    simpa [P, uIcc_of_le hT] using hPcont_u
  have hP_eq : ∀ x ∈ Icc (0 : ℝ) T, ∀ y ∈ Icc (0 : ℝ) T,
      ∫ t in x..y, F t = P y - P x := by
    intro x hx y hy
    have h1 := intervalIntegral.integral_interval_sub_left (f := F) (μ := volume)
      (a := (0 : ℝ)) (b := y) (c := x)
      (hF_int 0 y le_rfl hy.1 hy.2) (hF_int 0 x le_rfl hx.1 hx.2)
    exact h1.symm
  -- Last good-time argument.
  intro r hr
  by_contra hnot
  have hrgt : Real.exp (c r) < u r := lt_of_not_ge hnot
  let S : Set ℝ := {x | 0 ≤ x ∧ x ≤ r ∧ u x ≤ Real.exp (c x)}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, hr.1, hu0⟩
  have hSnon : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨r, fun x hx => hx.2.1⟩
  let s : ℝ := sSup S
  have hs_le_r : s ≤ r := csSup_le hSnon (fun x hx => hx.2.1)
  have hs0 : 0 ≤ s := le_trans h0S.1 (le_csSup hSbdd h0S)
  have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs0, le_trans hs_le_r hr.2⟩
  obtain ⟨a, _ha_mono, ha_tend, ha_mem⟩ := exists_seq_tendsto_sSup hSnon hSbdd
  have ha_le_s : ∀ n : ℕ, a n ≤ s := fun n => le_csSup hSbdd (ha_mem n)
  have ha_Icc : ∀ n : ℕ, a n ∈ Icc (0 : ℝ) T := fun n =>
    ⟨(ha_mem n).1, le_trans (ha_mem n).2.1 hr.2⟩
  have ha_within : Tendsto a atTop (𝓝[Icc (0 : ℝ) T] s) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨ha_tend, Eventually.of_forall ha_Icc⟩
  have hca_tend : Tendsto (fun n => c (a n)) atTop (𝓝 (c s)) :=
    (hc_cont.continuousWithinAt hsIcc).tendsto.comp ha_within
  have hPa_tend : Tendsto (fun n => P (a n)) atTop (𝓝 (P s)) :=
    (hPcont.continuousWithinAt hsIcc).tendsto.comp ha_within
  -- Show `s < r`.
  have hs_lt_r : s < r := by
    refine lt_of_le_of_ne hs_le_r ?_
    intro hsr
    have hlim : Tendsto (fun n => Real.exp (c (a n)) + (P r - P (a n))) atTop
        (𝓝 (Real.exp (c r))) := by
      have hexp_tend : Tendsto (fun n => Real.exp (c (a n))) atTop
          (𝓝 (Real.exp (c r))) := by
        have h1 : Tendsto (fun n => c (a n)) atTop (𝓝 (c r)) := by
          simpa [hsr] using hca_tend
        exact Real.continuous_exp.tendsto (c r) |>.comp h1
      have hP_tend : Tendsto (fun n => P r - P (a n)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n => P (a n)) atTop (𝓝 (P r)) := by
          simpa [hsr] using hPa_tend
        have h3 : Tendsto (fun n => P r - P (a n)) atTop (𝓝 (P r - P r)) :=
          (tendsto_const_nhds (x := P r)).sub h2
        simpa using h3
      simpa using hexp_tend.add hP_tend
    have hle : ∀ n : ℕ, u r ≤ Real.exp (c (a n)) + (P r - P (a n)) := by
      intro n
      have h := hint (a n) r (ha_mem n).1 (ha_mem n).2.1 (by linarith [hr.2])
      have hua : u (a n) ≤ Real.exp (c (a n)) := (ha_mem n).2.2
      have hint_eq : ∫ x in a n..r, F x = P r - P (a n) :=
        hP_eq (a n) (ha_Icc n) r ⟨hr.1, hr.2⟩
      rw [hP_eq (a n) (ha_Icc n) r ⟨hr.1, hr.2⟩] at h
      linarith
    have hur : u r ≤ Real.exp (c r) := ge_of_tendsto hlim (Eventually.of_forall hle)
    exact not_lt_of_ge hur hrgt
  -- The explicit barrier `w`.
  have hs_le_T : s ≤ T := le_trans hs_le_r hr.2
  let w : ℝ → ℝ := fun t => Real.exp (c s) + ∫ x in s..t, F x
  -- Superlevel property.
  have hsuper : ∀ t : ℝ, s < t → t ≤ r → Real.exp (c t) < u t := by
    intro t hst htr
    by_contra hle
    have hle' : u t ≤ Real.exp (c t) := le_of_not_gt hle
    have htS : t ∈ S := ⟨le_trans hs0 hst.le, htr, hle'⟩
    have hts : t ≤ s := le_csSup hSbdd htS
    linarith
  -- `u ≤ w` on `(s,r]`.
  have hu_le_w : ∀ t : ℝ, s < t → t ≤ r → u t ≤ w t := by
    intro t hst htr
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans hs0 hst.le, le_trans htr hr.2⟩
    have hle : ∀ n : ℕ, u t ≤ Real.exp (c (a n)) + (P t - P (a n)) := by
      intro n
      have h := hint (a n) t (ha_mem n).1
        (le_trans (ha_le_s n) hst.le) (le_trans htr hr.2)
      have hua : u (a n) ≤ Real.exp (c (a n)) := (ha_mem n).2.2
      have hPeq : ∫ x in a n..t, F x = P t - P (a n) :=
        hP_eq (a n) (ha_Icc n) t htIcc
      rw [hPeq] at h
      linarith
    have hlim : Tendsto (fun n => Real.exp (c (a n)) + (P t - P (a n))) atTop
        (𝓝 (Real.exp (c s) + (P t - P s))) := by
      have hexp_tend : Tendsto (fun n => Real.exp (c (a n))) atTop
          (𝓝 (Real.exp (c s))) := Real.continuous_exp.tendsto (c s) |>.comp hca_tend
      have hP_tend : Tendsto (fun n => P t - P (a n)) atTop (𝓝 (P t - P s)) :=
        tendsto_const_nhds.sub hPa_tend
      exact hexp_tend.add hP_tend
    have hut : u t ≤ Real.exp (c s) + (P t - P s) :=
      ge_of_tendsto hlim (Eventually.of_forall hle)
    have hPeq_st : ∫ x in s..t, F x = P t - P s := hP_eq s hsIcc t htIcc
    simpa [w, hPeq_st] using hut
  -- Pointwise source bound on the superlevel set.
  have hF_le_w : ∀ t : ℝ, s < t → t ≤ r → F t ≤ c' t * w t := by
    intro t hst htr
    have htIcc : t ∈ Icc (0 : ℝ) T := ⟨le_trans hs0 hst.le, le_trans htr hr.2⟩
    have h1 : Real.exp (c t) < u t := hsuper t hst htr
    have h2 : F t ≤ c' t * u t := hF_le t htIcc h1
    have h3 : u t ≤ w t := hu_le_w t hst htr
    have hc'nn : 0 ≤ c' t := hc'_nn t htIcc
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hc'nn)
  -- Absolute continuity of `w` on `[s,r]`.
  have huIcc_sub_Icc : uIcc s r ⊆ Icc (0 : ℝ) T := by
    intro x hx
    rw [uIcc_of_le hs_lt_r.le] at hx
    exact ⟨le_trans hs0 hx.1, le_trans hx.2 hr.2⟩
  have huIcc_sub : uIcc s r ⊆ uIcc (0 : ℝ) T := by
    intro x hx
    have h := huIcc_sub_Icc hx
    rwa [uIcc_of_le hT]
  have hconst_AC : ∀ k : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => k) (0 : ℝ) T := by
    intro k
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) ?_
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x _ y _
    simp
  have hPac : AbsolutelyContinuousOnInterval P (0 : ℝ) T := by
    have h := hFint0T.absolutelyContinuousOnInterval_intervalIntegral (c := (0 : ℝ)) (by simp)
    simpa [P] using h
  have hWfull : AbsolutelyContinuousOnInterval
      (fun x : ℝ => Real.exp (c s) + (P x - P s)) (0 : ℝ) T := by
    have hsub : AbsolutelyContinuousOnInterval (fun x : ℝ => P x - P s) (0 : ℝ) T :=
      hPac.sub (hconst_AC (P s))
    exact (hconst_AC (Real.exp (c s))).add hsub
  have hw_AC : AbsolutelyContinuousOnInterval w s r := by
    have hmono := hWfull.mono huIcc_sub
    refine hmono.congr ?_
    intro x hx
    rw [uIcc_of_le hs_lt_r.le] at hx
    have hxIcc : x ∈ Icc (0 : ℝ) T := huIcc_sub_Icc (by
      rw [uIcc_of_le hs_lt_r.le]; exact hx)
    have hPeq : ∫ t in s..x, F t = P x - P s := hP_eq s hsIcc x hxIcc
    simp [w, hPeq]
  -- Absolute continuity of `exp (-c)` on `[s,r]` from the bound on `c'`.
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (0 : ℝ) T, |c x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hc_cont
    exact ⟨B, le_trans (abs_nonneg (c 0)) (hB 0 ⟨le_rfl, hT⟩), hB⟩
  obtain ⟨B, hBnn, hB⟩ := hbdd
  let Cexp : ℝ := K * Real.exp B
  have hCexp_nn : 0 ≤ Cexp := mul_nonneg hK (Real.exp_pos B).le
  have hexp_diff : ∀ x ∈ Icc s r, DifferentiableAt ℝ (fun y : ℝ => Real.exp (-c y)) x := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) T := huIcc_sub_Icc (by
      rw [uIcc_of_le hs_lt_r.le]; exact hx)
    have hder := (hc_deriv x hxIcc).neg.exp
    exact hder.differentiableAt
  have hexp_deriv_bound : ∀ x ∈ Icc s r,
      ‖deriv (fun y : ℝ => Real.exp (-c y)) x‖ ≤ Cexp := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) T := huIcc_sub_Icc (by
      rw [uIcc_of_le hs_lt_r.le]; exact hx)
    have hder : HasDerivAt (fun y : ℝ => Real.exp (-c y))
        (Real.exp (-c x) * (-c' x)) x := (hc_deriv x hxIcc).neg.exp
    rw [hder.deriv]
    have h1 : ‖Real.exp (-c x) * (-c' x)‖ = Real.exp (-c x) * |c' x| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos (-c x)), abs_neg]
    rw [h1]
    have hcx : -c x ≤ B := by
      have := abs_le.mp (hB x hxIcc)
      linarith
    have hexp_le : Real.exp (-c x) ≤ Real.exp B := Real.exp_le_exp.mpr hcx
    have hc'le : |c' x| ≤ K := hc'_bound x hxIcc
    calc Real.exp (-c x) * |c' x|
        ≤ Real.exp B * K := mul_le_mul hexp_le hc'le (abs_nonneg _) (Real.exp_pos B).le
      _ = Cexp := by ring
  have hexp_lip : LipschitzOnWith (⟨Cexp, hCexp_nn⟩ : ℝ≥0)
      (fun y : ℝ => Real.exp (-c y)) (uIcc s r) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    rw [uIcc_of_le hs_lt_r.le] at hx hy
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun z : ℝ => Real.exp (-c z))
      (s := Icc s r) (C := Cexp)
      (fun z hz => hexp_diff z hz) hexp_deriv_bound (convex_Icc s r) hy hx
    rw [Real.dist_eq, Real.dist_eq]
    change |Real.exp (-c x) - Real.exp (-c y)| ≤ Cexp * |x - y|
    simpa [Real.norm_eq_abs] using h
  have hexp_AC : AbsolutelyContinuousOnInterval (fun y : ℝ => Real.exp (-c y)) s r :=
    hexp_lip.absolutelyContinuousOnInterval (a := s) (b := r)
  -- `z = w * exp (-c)` is absolutely continuous on `[s,r]`.
  let z : ℝ → ℝ := fun x => w x * Real.exp (-c x)
  have hz_AC : AbsolutelyContinuousOnInterval z s r := by
    have h := hw_AC.mul hexp_AC
    convert h using 1
  -- Derivative of `z` a.e. on `[s,r]`.
  have hFsr : IntervalIntegrable F volume s r :=
    hF_int s r hs0 hs_lt_r.le hr.2
  have hderiv_w : ∀ᵐ x : ℝ, x ∈ uIcc s r →
      HasDerivAt w (F x) x := by
    filter_upwards [hFsr.ae_hasDerivAt_integral] with x hx hxmem
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (c s) + ∫ t in s..y, F t) (F x) x := by
      have h := hx hxmem s (by rw [uIcc_of_le hs_lt_r.le]; exact ⟨le_rfl, hs_lt_r.le⟩)
      exact h.const_add (Real.exp (c s))
    simpa [w] using h1
  have hderiv_negc : ∀ x ∈ Icc s r,
      HasDerivAt (fun y : ℝ => Real.exp (-c y)) (Real.exp (-c x) * (-c' x)) x := by
    intro x hx
    have hxIcc : x ∈ Icc (0 : ℝ) T := huIcc_sub_Icc (by
      rw [uIcc_of_le hs_lt_r.le]; exact hx)
    exact (hc_deriv x hxIcc).neg.exp
  have hae_deriv_z : ∀ᵐ x : ℝ, x ∈ uIcc s r →
      HasDerivAt z (Real.exp (-c x) * (F x - c' x * w x)) x := by
    filter_upwards [hderiv_w] with x hx hxmem
    have hxIcc : x ∈ Icc s r := by rwa [uIcc_of_le hs_lt_r.le] at hxmem
    have hprod := (hx hxmem).mul (hderiv_negc x hxIcc)
    convert hprod using 1
    ring
  -- Conclude `z r ≤ z s`.
  have hz_deriv_int : IntervalIntegrable (deriv z) volume s r := hz_AC.intervalIntegrable_deriv
  have hderiv_eq_ae : ∀ᵐ x : ℝ, x ∈ uIoc s r →
      deriv z x = Real.exp (-c x) * (F x - c' x * w x) := by
    rw [uIoc_of_le hs_lt_r.le]
    filter_upwards [hae_deriv_z] with x hx hxIoc
    have hxIcc : x ∈ Icc s r := ⟨le_of_lt hxIoc.1, hxIoc.2⟩
    have hxU : x ∈ uIcc s r := by rw [uIcc_of_le hs_lt_r.le]; exact hxIcc
    exact (hx hxU).deriv
  have hcongr_int : ∫ x in s..r, deriv z x =
      ∫ x in s..r, Real.exp (-c x) * (F x - c' x * w x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv_eq_ae] with x hx hxIoc
    exact hx hxIoc
  have hFTC : ∫ x in s..r, deriv z x = z r - z s :=
    hz_AC.integral_deriv_eq_sub
  -- The integrand is nonpositive on `Ioc s r`, hence the integral is nonpositive.
  have hnonpos_ae : ∀ᵐ x : ℝ, x ∈ uIoc s r →
      Real.exp (-c x) * (F x - c' x * w x) ≤ 0 := by
    rw [uIoc_of_le hs_lt_r.le]
    filter_upwards with x hxIoc
    have hst : s < x := hxIoc.1
    have hxr : x ≤ r := hxIoc.2
    have hle' : F x ≤ c' x * w x := hF_le_w x hst hxr
    have hsub : F x - c' x * w x ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hneg_nn : 0 ≤ ∫ x in s..r, -(Real.exp (-c x) * (F x - c' x * w x)) := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hs_lt_r.le ?_
    change ∀ᵐ x ∂(volume.restrict (Icc s r)),
      0 ≤ -(Real.exp (-c x) * (F x - c' x * w x))
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_ne : ∀ᵐ x : ℝ, x ≠ s := by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact measure_singleton s
    filter_upwards [hnonpos_ae, hae_ne] with x hx hxne hxIcc
    have hxIoc : x ∈ Ioc s r := by
      refine ⟨?_, hxIcc.2⟩
      rcases lt_or_eq_of_le hxIcc.1 with hlt | heq
      · exact hlt
      · exact (hxne heq.symm).elim
    have hxIoc' : x ∈ uIoc s r := by rwa [uIoc_of_le hs_lt_r.le]
    have := hx hxIoc'
    simpa using this
  have hint_nonpos : ∫ x in s..r, Real.exp (-c x) * (F x - c' x * w x) ≤ 0 := by
    have hneg_eq : ∫ x in s..r, -(Real.exp (-c x) * (F x - c' x * w x)) =
        - ∫ x in s..r, Real.exp (-c x) * (F x - c' x * w x) := by
      simp
    linarith
  have hzr_le_zs : z r ≤ z s := by
    have h := hFTC
    rw [hcongr_int] at h
    linarith
  have hzs : z s = 1 := by
    have hws : w s = Real.exp (c s) := by
      simp [w]
    simp [z, hws, Real.exp_neg]
  have hzr_le : z r ≤ 1 := by
    rw [← hzs]
    exact hzr_le_zs
  have hwr_le : w r ≤ Real.exp (c r) := by
    have hzdef : z r = w r * Real.exp (-c r) := rfl
    rw [hzdef] at hzr_le
    have hpos : 0 < Real.exp (c r) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hzr_le hpos.le
    have hcalc1 : w r * Real.exp (-c r) * Real.exp (c r) = w r := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    have hcalc2 : (1 : ℝ) * Real.exp (c r) = Real.exp (c r) := one_mul _
    rw [hcalc1, hcalc2] at hmul
    exact hmul
  have hur_le : u r ≤ Real.exp (c r) := by
    have h1 : u r ≤ w r := hu_le_w r hs_lt_r le_rfl
    exact le_trans h1 hwr_le
  exact not_lt_of_ge hur_le hrgt

end VPFPChaos.Tracking.H4
