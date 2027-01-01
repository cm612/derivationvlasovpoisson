module

public import VPFPChaos.Tracking.H4.H4ComparisonScalar
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# H4 support: source coefficient inequality

A self-contained real-algebra lemma for the descending comparison conjunct of H4
(`trkH4All`), independent of the P1/P3 interface names:

* `trkH4_source_le` bounds the five source terms of `trkH4_Yineq` by
  `(k l' + j') Y_k` on the descending region `Y_{k+1} ≤ exp l Y_k`,
  `Y_{k+2} ≤ exp (2 l) Y_k`, under the comparison hypotheses
  `1 ≤ C`, `3 C < C1`, `C (1 + q B²/ν) < C1`, `3 C exp (2 l_*) < C2`,
  the smallness `q B²/ν ≤ 1` and `q a² exp (2 l_*) / ν ≤ 1`.

This is a proof-support increment, not a closure of H4: the time continuity of
`Y_k` and the derivation of the smallness/`l ≤ l_*` bounds from the backward
estimates remain obligations of block H4.

Main declarations: `trkH4_source_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P4

open MeasureTheory Set

set_option maxHeartbeats 800000 in
/-- **H4 source-term coefficient inequality.** -/
theorem trkH4_source_le
    (C q a B U g1 g2 N ν l lstar α k Y Y1 Y2 C1 C2 : ℝ)
    (hC1 : 1 ≤ C) (hq1 : 0 ≤ q) (hk : 0 ≤ k) (hN : 0 ≤ N)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hU : 0 ≤ U) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (hν : 0 < ν) (hY : 0 < Y) (hY1 : 0 ≤ Y1) (_hY2 : 0 ≤ Y2)
    (hlstar : 0 ≤ lstar) (hl : l ≤ lstar)
    (hY1le : Y1 ≤ Real.exp l * Y) (hY2le : Y2 ≤ Real.exp (2 * l) * Y)
    (hqB : q * B ^ 2 / ν ≤ 1)
    (hsmall : q * a ^ 2 * Real.exp (2 * lstar) / ν ≤ 1)
    (h3C : 3 * C < C1)
    (_hC1cond : C * (1 + q * B ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * lstar) < C2) :
    C * k * (1 + q * B ^ 2 / ν + |α| * B * U) * Y
      + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y)
      + C * k * |α| * a * U * Y1
      + C * N * |α| * a * g1 * Y2
      + C * N * ν * α ^ 2 * g2 * Y1
    ≤ (k * (C1 + C2 * |α| * (B + a) * U) +
        C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Y := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have habs : 0 ≤ |α| := abs_nonneg α
  have hqB_nn : 0 ≤ q * B ^ 2 / ν := by positivity
  have hexp_l_le : Real.exp l ≤ Real.exp lstar := Real.exp_le_exp.mpr hl
  have hstar2_ge_one : 1 ≤ Real.exp (2 * lstar) := by
    have h2 : 0 ≤ 2 * lstar := by linarith
    simpa [Real.exp_zero] using Real.exp_le_exp.mpr h2
  have hstar_le_two : Real.exp lstar ≤ Real.exp (2 * lstar) := by
    apply Real.exp_le_exp.mpr; linarith
  have hC_le_C1 : C ≤ C1 := by linarith
  have hC_le_C2 : C ≤ C2 := by
    have h3 : C ≤ 3 * C * Real.exp (2 * lstar) := by nlinarith [hCpos.le, hstar2_ge_one]
    linarith
  have hC_exp_le : C * Real.exp lstar ≤ C2 := by
    have hle : C * Real.exp lstar ≤ 3 * C * Real.exp (2 * lstar) := by
      nlinarith [hCpos.le, hstar_le_two]
    linarith
  have hC_exp2_le : C * Real.exp (2 * lstar) ≤ C2 := by
    nlinarith [hCpos.le, hC2cond]
  have hexp2l_le : Real.exp (2 * l) ≤ Real.exp (2 * lstar) := by
    apply Real.exp_le_exp.mpr; linarith
  -- Bound on `Y1^2 / Y` and on the second source term.
  have hYsq : Y1 ^ 2 / Y ≤ Real.exp (2 * l) * Y := by
    have hsq1 : Y1 ^ 2 ≤ (Real.exp l * Y) ^ 2 := pow_le_pow_left₀ hY1 hY1le 2
    have hdiv := div_le_div_of_nonneg_right hsq1 hY.le
    have heq : (Real.exp l * Y) ^ 2 / Y = Real.exp (2 * l) * Y := by
      rw [show (2 : ℝ) * l = l + l by ring, Real.exp_add]
      field_simp [ne_of_gt hY]
    exact hdiv.trans_eq heq
  have hsmall_l : q * a ^ 2 * Real.exp (2 * l) / ν ≤ 1 := by
    have hcoef : 0 ≤ q * a ^ 2 / ν := by positivity
    have hmul : q * a ^ 2 * Real.exp (2 * l) / ν ≤
        q * a ^ 2 * Real.exp (2 * lstar) / ν := by
      have h := mul_le_mul_of_nonneg_left hexp2l_le hcoef
      calc q * a ^ 2 * Real.exp (2 * l) / ν
          = (q * a ^ 2 / ν) * Real.exp (2 * l) := by ring
        _ ≤ (q * a ^ 2 / ν) * Real.exp (2 * lstar) := h
        _ = q * a ^ 2 * Real.exp (2 * lstar) / ν := by ring
    exact hmul.trans hsmall
  have hT2 : C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y) ≤ C * k * Y := by
    have hcoef_nn : 0 ≤ C * k * (q * a ^ 2 / ν) := by positivity
    have step := mul_le_mul_of_nonneg_left hYsq hcoef_nn
    have hCq : C * (q * a ^ 2 * Real.exp (2 * l) / ν) ≤ C := by
      have h := mul_le_mul_of_nonneg_left hsmall_l hCpos.le
      simpa using h
    have hkey : C * k * (q * a ^ 2 / ν) * (Real.exp (2 * l) * Y) ≤ C * k * Y := by
      have hkY : 0 ≤ k * Y := mul_nonneg hk hY.le
      have hm := mul_le_mul_of_nonneg_right hCq hkY
      have heq1 : C * k * (q * a ^ 2 / ν) * (Real.exp (2 * l) * Y)
          = (C * (q * a ^ 2 * Real.exp (2 * l) / ν)) * (k * Y) := by ring
      have heq2 : C * (k * Y) = C * k * Y := by ring
      rw [heq1, ← heq2]
      exact hm
    exact step.trans hkey
  -- Group A: the `Y_k` coefficient (1 + q B²/ν) and the `Y_{k+1}²/Y_k` term.
  have hA : C * k * (1 + q * B ^ 2 / ν) * Y
      + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y) ≤ k * C1 * Y := by
    have hsum := add_le_add (le_refl (C * k * (1 + q * B ^ 2 / ν) * Y)) hT2
    have hC1' : C * (2 + q * B ^ 2 / ν) < C1 := by
      have h2q : 2 + q * B ^ 2 / ν ≤ 3 := by linarith
      have : C * (2 + q * B ^ 2 / ν) ≤ C * 3 :=
        mul_le_mul_of_nonneg_left h2q hCpos.le
      nlinarith [this, h3C]
    have hkY : 0 ≤ k * Y := mul_nonneg hk hY.le
    have hfinal : C * k * (1 + q * B ^ 2 / ν) * Y + C * k * Y ≤ k * C1 * Y := by
      have hmul := mul_le_mul_of_nonneg_right hC1'.le hkY
      have heq1 : C * k * (1 + q * B ^ 2 / ν) * Y + C * k * Y
          = (C * (2 + q * B ^ 2 / ν)) * (k * Y) := by ring
      have heq2 : C1 * (k * Y) = k * C1 * Y := by ring
      rw [heq1, ← heq2]
      exact hmul
    calc C * k * (1 + q * B ^ 2 / ν) * Y
        + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y)
        ≤ C * k * (1 + q * B ^ 2 / ν) * Y + C * k * Y := hsum
      _ ≤ k * C1 * Y := hfinal
  -- Group B: the `|α| B U Y_k` term and the `|α| a U Y_{k+1}` term.
  have hB : C * k * |α| * B * U * Y + C * k * |α| * a * U * Y1
      ≤ k * (C2 * |α| * (B + a) * U) * Y := by
    have h1b : C * k * |α| * B * U * Y ≤ k * (C2 * |α| * B * U) * Y := by
      have hm := mul_le_mul_of_nonneg_right hC_le_C2
        (by positivity : 0 ≤ k * |α| * B * U * Y)
      have heq1 : C * k * |α| * B * U * Y = C * (k * |α| * B * U * Y) := by ring
      have heq2 : C2 * (k * |α| * B * U * Y) = k * (C2 * |α| * B * U) * Y := by ring
      rw [heq1, ← heq2]
      exact hm
    have h3 : C * k * |α| * a * U * Y1 ≤ k * (C2 * |α| * a * U) * Y := by
      have step := mul_le_mul_of_nonneg_left hY1le
        (by positivity : 0 ≤ C * k * |α| * a * U)
      have hCexp : C * Real.exp l ≤ C2 := by
        have h1 : C * Real.exp l ≤ C * Real.exp lstar :=
          mul_le_mul_of_nonneg_left hexp_l_le hCpos.le
        linarith [hC_exp_le]
      have hkey : C * k * |α| * a * U * (Real.exp l * Y) ≤ k * (C2 * |α| * a * U) * Y := by
        have hm := mul_le_mul_of_nonneg_right hCexp
          (by positivity : 0 ≤ k * |α| * a * U * Y)
        have heq1 : C * k * |α| * a * U * (Real.exp l * Y)
            = (C * Real.exp l) * (k * |α| * a * U * Y) := by ring
        have heq2 : C2 * (k * |α| * a * U * Y) = k * (C2 * |α| * a * U) * Y := by ring
        rw [heq1, ← heq2]
        exact hm
      exact step.trans hkey
    have hsum := add_le_add h1b h3
    calc C * k * |α| * B * U * Y + C * k * |α| * a * U * Y1
        ≤ k * (C2 * |α| * B * U) * Y + k * (C2 * |α| * a * U) * Y := hsum
      _ = k * (C2 * |α| * (B + a) * U) * Y := by ring
  -- Group C: the two exterior-label terms.
  have hC : C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1
      ≤ C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y := by
    have h4 : C * N * |α| * a * g1 * Y2 ≤ C2 * N * (|α| * a * g1) * Y := by
      have step := mul_le_mul_of_nonneg_left hY2le
        (by positivity : 0 ≤ C * N * |α| * a * g1)
      have hCexp : C * Real.exp (2 * l) ≤ C2 := by
        have h1 : C * Real.exp (2 * l) ≤ C * Real.exp (2 * lstar) :=
          mul_le_mul_of_nonneg_left hexp2l_le hCpos.le
        linarith [hC_exp2_le]
      have hkey : C * N * |α| * a * g1 * (Real.exp (2 * l) * Y)
          ≤ C2 * N * (|α| * a * g1) * Y := by
        have hm := mul_le_mul_of_nonneg_right hCexp
          (by positivity : 0 ≤ N * |α| * a * g1 * Y)
        have heq1 : C * N * |α| * a * g1 * (Real.exp (2 * l) * Y)
            = (C * Real.exp (2 * l)) * (N * |α| * a * g1 * Y) := by ring
        have heq2 : C2 * (N * |α| * a * g1 * Y) = C2 * N * (|α| * a * g1) * Y := by ring
        rw [heq1, ← heq2]
        exact hm
      exact step.trans hkey
    have h5 : C * N * ν * α ^ 2 * g2 * Y1 ≤ C2 * N * (ν * α ^ 2 * g2) * Y := by
      have step := mul_le_mul_of_nonneg_left hY1le
        (by positivity : 0 ≤ C * N * ν * α ^ 2 * g2)
      have hCexp : C * Real.exp l ≤ C2 := by
        have h1 : C * Real.exp l ≤ C * Real.exp lstar :=
          mul_le_mul_of_nonneg_left hexp_l_le hCpos.le
        linarith [hC_exp_le]
      have hkey : C * N * ν * α ^ 2 * g2 * (Real.exp l * Y)
          ≤ C2 * N * (ν * α ^ 2 * g2) * Y := by
        have hm := mul_le_mul_of_nonneg_right hCexp
          (by positivity : 0 ≤ N * ν * α ^ 2 * g2 * Y)
        have heq1 : C * N * ν * α ^ 2 * g2 * (Real.exp l * Y)
            = (C * Real.exp l) * (N * ν * α ^ 2 * g2 * Y) := by ring
        have heq2 : C2 * (N * ν * α ^ 2 * g2 * Y) = C2 * N * (ν * α ^ 2 * g2) * Y := by ring
        rw [heq1, ← heq2]
        exact hm
      exact step.trans hkey
    have hsum := add_le_add h4 h5
    calc C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1
        ≤ C2 * N * (|α| * a * g1) * Y + C2 * N * (ν * α ^ 2 * g2) * Y := hsum
      _ = C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y := by ring
  -- Split the first term and combine the three groups.
  have hcomb := add_le_add (add_le_add hA hB) hC
  calc C * k * (1 + q * B ^ 2 / ν + |α| * B * U) * Y
      + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y)
      + C * k * |α| * a * U * Y1
      + C * N * |α| * a * g1 * Y2
      + C * N * ν * α ^ 2 * g2 * Y1
      = (C * k * (1 + q * B ^ 2 / ν) * Y
          + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y)
          + C * k * |α| * B * U * Y)
        + C * k * |α| * a * U * Y1
        + C * N * |α| * a * g1 * Y2
        + C * N * ν * α ^ 2 * g2 * Y1 := by ring
    _ = ((C * k * (1 + q * B ^ 2 / ν) * Y
          + C * k * (q * a ^ 2 / ν) * (Y1 ^ 2 / Y))
          + (C * k * |α| * B * U * Y + C * k * |α| * a * U * Y1))
          + (C * N * |α| * a * g1 * Y2 + C * N * ν * α ^ 2 * g2 * Y1) := by ring
    _ ≤ (k * C1 * Y + k * (C2 * |α| * (B + a) * U) * Y)
          + C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2) * Y := hcomb
    _ = (k * (C1 + C2 * |α| * (B + a) * U) +
        C2 * N * (|α| * a * g1 + ν * α ^ 2 * g2)) * Y := by ring

/-- **H4 scalar barrier.**  A nonnegative continuous function `u` on `[0,T]` with
`u 0 ≤ exp (c 0)` whose increments are bounded by `∫ F`, with `F ≤ c' u` on the
superlevel set `{exp c < u}` where `c' ≥ 0` and `c'` is the derivative of `c`,
satisfies `u ≤ exp c` on `[0,T]`. -/
theorem trkH4_barrier
    {u c c' F : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hc_cont : ContinuousOn c (Icc 0 T))
    (hc'_cont : ContinuousOn c' (Icc 0 T))
    (hu_nn : ∀ x ∈ Icc 0 T, 0 ≤ u x)
    (hc'_nn : ∀ x ∈ Icc 0 T, 0 ≤ c' x)
    (hc_deriv : ∀ x ∈ Icc 0 T, HasDerivAt c (c' x) x)
    (hu0 : u 0 ≤ Real.exp (c 0))
    (hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      u b - u a ≤ ∫ x in a..b, F x)
    (hF_le : ∀ x ∈ Icc 0 T, Real.exp (c x) < u x → F x ≤ c' x * u x)
    (hF_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable F volume a b) :
    ∀ r ∈ Icc 0 T, u r ≤ Real.exp (c r) := by
  intro r hr
  by_contra hnot
  have hlt : Real.exp (c r) < u r := lt_of_not_ge hnot
  -- The compact set of last non-superlevel points up to `r`.
  let Dsub : Set (Icc (0 : ℝ) T) :=
    {x | (x : ℝ) ≤ r ∧ u x ≤ Real.exp (c x)}
  have hDsub_closed : IsClosed Dsub := by
    have hu_sub : Continuous (fun x : Icc (0 : ℝ) T => u (x : ℝ)) :=
      hu_cont.domRestrict
    have hc_sub : Continuous (fun x : Icc (0 : ℝ) T => Real.exp (c (x : ℝ))) :=
      Real.continuous_exp.comp hc_cont.domRestrict
    have h1 : IsClosed {x : Icc (0 : ℝ) T | u (x : ℝ) ≤ Real.exp (c (x : ℝ))} :=
      isClosed_le hu_sub hc_sub
    have h2 : IsClosed {x : Icc (0 : ℝ) T | (x : ℝ) ≤ r} :=
      isClosed_le continuous_subtypeVal continuous_const
    have hEq : Dsub = {x : Icc (0 : ℝ) T | u (x : ℝ) ≤ Real.exp (c (x : ℝ))} ∩
        {x : Icc (0 : ℝ) T | (x : ℝ) ≤ r} := by
      ext x; simp [Dsub, and_comm]
    rw [hEq]
    exact h1.inter h2
  have hDsub_compact : IsCompact Dsub :=
    isCompact_univ.of_isClosed_subset hDsub_closed (subset_univ _)
  let t : Set ℝ := Subtype.val '' Dsub
  have ht_compact : IsCompact t := hDsub_compact.image continuous_subtypeVal
  have ht_nonempty : t.Nonempty := by
    refine ⟨(0 : ℝ), ?_⟩
    refine ⟨⟨(0 : ℝ), ⟨le_rfl, hT⟩⟩, ⟨?_, ?_⟩, rfl⟩
    · exact hr.1
    · simpa using hu0
  have ha_mem : sSup t ∈ t := ht_compact.sSup_mem ht_nonempty
  obtain ⟨y, hyD, hyval⟩ := ha_mem
  have ha_Icc : sSup t ∈ Icc (0 : ℝ) T := by
    have : (y : ℝ) ∈ Icc (0 : ℝ) T := y.2
    simpa [hyval] using this
  have ha_le_r : sSup t ≤ r := by
    have := hyD.1
    rwa [hyval] at this
  have ha_u_le : u (sSup t) ≤ Real.exp (c (sSup t)) := by
    have := hyD.2
    rwa [hyval] at this
  have ha_lt_r : sSup t < r := by
    refine lt_of_le_of_ne ha_le_r ?_
    intro heq
    rw [heq] at ha_u_le
    exact not_lt_of_ge ha_u_le hlt
  -- Strict superlevel set on `(sSup t, r]`.
  have hprop : ∀ x : ℝ, sSup t < x → x ≤ r → Real.exp (c x) < u x := by
    intro x hx hxr
    by_contra hnotx
    have hux : u x ≤ Real.exp (c x) := le_of_not_gt hnotx
    have hx0 : 0 ≤ x := by linarith [ha_Icc.1, hx]
    have hxT : x ≤ T := le_trans hxr hr.2
    have hx_mem : x ∈ t := by
      refine ⟨⟨x, ⟨hx0, hxT⟩⟩, ⟨hxr, hux⟩, rfl⟩
    have hxle : x ≤ sSup t := le_csSup ht_compact.bddAbove hx_mem
    linarith
  -- Scalar comparison on `[sSup t + δ, r]` for every small `δ > 0`.
  have hdelta : ∀ δ : ℝ, 0 < δ → sSup t + δ < r →
      u r * Real.exp (-c r) ≤ u (sSup t + δ) * Real.exp (-c (sSup t + δ)) := by
    intro δ hδ hδr
    let s : ℝ := sSup t + δ
    have hs0 : 0 ≤ s := by linarith [ha_Icc.1, hδ]
    have hsT : s ≤ T := by linarith [ha_Icc.2, hδr, hr.2]
    have hsub : Icc s r ⊆ Icc (0 : ℝ) T := fun x hx =>
      ⟨le_trans hs0 hx.1, le_trans hx.2 hr.2⟩
    have hu_cont' : ContinuousOn u (Icc s r) := hu_cont.mono hsub
    have hc_cont' : ContinuousOn c (Icc s r) := hc_cont.mono hsub
    have hc'_cont' : ContinuousOn c' (Icc s r) := hc'_cont.mono hsub
    have hu_nn' : ∀ x ∈ Icc s r, 0 ≤ u x := fun x hx => hu_nn x (hsub hx)
    have hc'_nn' : ∀ x ∈ Icc s r, 0 ≤ c' x := fun x hx => hc'_nn x (hsub hx)
    have hc_deriv' : ∀ x ∈ Icc s r, HasDerivAt c (c' x) x :=
      fun x hx => hc_deriv x (hsub hx)
    have hu_int : ∀ x y : ℝ, s ≤ x → x ≤ y → y ≤ r →
        u y - u x ≤ ∫ z in x..y, c' z * u z := by
      intro x y hsx hxy hyr
      have hx0 : 0 ≤ x := le_trans hs0 hsx
      have hyT : y ≤ T := le_trans hyr hr.2
      have hbase := hint x y hx0 hxy hyT
      have hFint : IntervalIntegrable F volume x y := hF_int x y hx0 hxy hyT
      have hsubxy : Icc x y ⊆ Icc (0 : ℝ) T := fun z hz =>
        ⟨le_trans hx0 hz.1, le_trans hz.2 hyT⟩
      have hcu_cont : ContinuousOn (fun z => c' z * u z) (Icc x y) :=
        (hc'_cont.mono hsubxy).mul (hu_cont.mono hsubxy)
      have hcu_int : IntervalIntegrable (fun z => c' z * u z) volume x y := by
        have hcontU : ContinuousOn (fun z => c' z * u z) (uIcc x y) := by
          rw [uIcc_of_le hxy]
          exact hcu_cont
        exact hcontU.intervalIntegrable
      have hpt : ∀ z ∈ Icc x y, F z ≤ c' z * u z := by
        intro z hz
        apply hF_le z (hsubxy hz)
        have hzx : sSup t < z := by
          have h1 : s ≤ x := hsx
          have h2 : x ≤ z := hz.1
          dsimp [s] at h1
          linarith
        exact hprop z hzx (le_trans hz.2 hyr)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) hxy hFint hcu_int hpt
      exact hbase.trans hmono
    exact VPFPChaos.Tracking.H4.trkH4_scalar_comparison
      (u := u) (c := c) (c' := c') (g := c') (s := s) (r := r)
      (le_of_lt hδr) hu_cont' hc_cont' hc'_cont' hc'_cont'
      hu_nn' hc'_nn' hc_deriv' (fun _ _ => le_rfl) hu_int
  -- Let `δ → 0+`.
  let Z : ℝ → ℝ := fun x => u x * Real.exp (-c x)
  have hZcont : ContinuousOn Z (Icc (0 : ℝ) T) := by
    have hneg : ContinuousOn (fun x => -c x) (Icc (0 : ℝ) T) := hc_cont.neg
    have hexpneg : ContinuousOn (fun x => Real.exp (-c x)) (Icc (0 : ℝ) T) :=
      Real.continuous_exp.comp_continuousOn hneg
    exact hu_cont.mul hexpneg
  have hZa_le : Z (sSup t) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right ha_u_le (Real.exp_pos (-c (sSup t))).le
    have hcalc : Real.exp (c (sSup t)) * Real.exp (-c (sSup t)) = 1 := by
      rw [← Real.exp_add]
      simp
    dsimp [Z]
    linarith [hmul, hcalc]
  have hZr_le_Za : Z r ≤ Z (sSup t) := by
    by_contra hcon
    have hgt : Z (sSup t) < Z r := lt_of_not_ge hcon
    have hcwa : ContinuousWithinAt Z (Icc (0 : ℝ) T) (sSup t) :=
      hZcont.continuousWithinAt ha_Icc
    obtain ⟨δ1, hδ1pos, hδ1⟩ := (Metric.continuousWithinAt_iff.mp hcwa)
      ((Z r - Z (sSup t)) / 2) (by linarith)
    let δ : ℝ := min (δ1 / 2) ((r - sSup t) / 2)
    have hδpos : 0 < δ := by
      apply lt_min
      · linarith
      · linarith
    have hδlt1 : δ < δ1 := by
      have := min_le_left (δ1 / 2) ((r - sSup t) / 2)
      linarith
    have hδlt_r : sSup t + δ < r := by
      have := min_le_right (δ1 / 2) ((r - sSup t) / 2)
      linarith
    have hxIcc : sSup t + δ ∈ Icc (0 : ℝ) T := by
      refine ⟨by linarith [ha_Icc.1, hδpos], ?_⟩
      linarith [ha_Icc.2, hδlt_r, hr.2]
    have hdist : dist (sSup t + δ) (sSup t) < δ1 := by
      have : dist (sSup t + δ) (sSup t) = δ := by
        rw [Real.dist_eq]
        have : sSup t + δ - sSup t = δ := by ring
        rw [this, abs_of_pos hδpos]
      rw [this]
      exact hδlt1
    have hclose := hδ1 hxIcc hdist
    have hdistZ : dist (Z (sSup t + δ)) (Z (sSup t)) < (Z r - Z (sSup t)) / 2 := hclose
    have hlt2 : Z (sSup t + δ) < Z r := by
      have hdist' : |Z (sSup t + δ) - Z (sSup t)| < (Z r - Z (sSup t)) / 2 := by
        simpa [Real.dist_eq] using hdistZ
      linarith [abs_lt.mp hdist']
    have hcomp := hdelta δ hδpos hδlt_r
    dsimp [Z] at hcomp hlt2
    linarith
  have hZr_le_one : Z r ≤ 1 := hZr_le_Za.trans hZa_le
  have hfinal : u r ≤ Real.exp (c r) := by
    have hZr_le : u r * Real.exp (-c r) ≤ 1 := hZr_le_one
    have hmul := mul_le_mul_of_nonneg_right hZr_le (Real.exp_pos (c r)).le
    have hcalc : Real.exp (-c r) * Real.exp (c r) = 1 := by
      rw [← Real.exp_add]
      simp
    have h1 : (u r * Real.exp (-c r)) * Real.exp (c r) = u r := by
      rw [mul_assoc, hcalc, mul_one]
    have h2 : (1 : ℝ) * Real.exp (c r) = Real.exp (c r) := one_mul _
    rwa [h1, h2] at hmul
  exact not_lt_of_ge hfinal hlt

end VPFPChaos.Tracking.P4
