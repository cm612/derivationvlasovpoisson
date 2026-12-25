module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Helpers for `convex_shell_time` (G5d)

Taylor identity with the weight `(β - s)`, a boundary sign at a minimiser, and the
rearrangement bound `∫_A (β-s) ≥ m²/2` for a measurable `A ⊆ [y,β]` of measure `m`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace RepulsiveChaos

open MeasureTheory Set

/-- Taylor identity at `y` with integral remainder weighted by `(β - s)`. -/
theorem taylor_second_integral {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {y β : ℝ} :
    u β - u y - deriv u y * (β - y) = ∫ s in y..β, (β - s) * deriv (deriv u) s := by
  have hC1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2
  have hdd : Continuous (deriv (deriv u)) := hC1.continuous_deriv le_rfl
  have hdu : Continuous (deriv u) := hC1.continuous
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  set c := deriv u y with hc
  -- antiderivative of `deriv u - c` is `u - c * id`
  have hI1 : ∫ s in y..β, (deriv u s - c) = (u β - u y) - c * (β - y) := by
    have hF : ∀ s ∈ uIcc y β, HasDerivAt (fun s => u s - c * s) (deriv u s - c) s := by
      intro s _
      refine HasDerivAt.congr_deriv ((hdiff s).hasDerivAt.sub ((hasDerivAt_id s).const_mul c)) ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hdu.sub continuous_const).intervalIntegrable y β)]
    ring
  -- integration by parts with antiderivative `(s - β) (deriv u s - c)`
  have hF2 : ∀ s ∈ uIcc y β, HasDerivAt (fun s => (s - β) * (deriv u s - c))
      ((deriv u s - c) + (s - β) * deriv (deriv u) s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => s - β) 1 s := (hasDerivAt_id s).sub_const β
    have h2 : HasDerivAt (fun s => deriv u s - c) (deriv (deriv u) s) s :=
      (hC1.differentiable (by norm_num) s).hasDerivAt.sub_const c
    refine HasDerivAt.congr_deriv (h1.mul h2) ?_
    ring
  have hi_a : IntervalIntegrable (fun s => deriv u s - c) volume y β :=
    ((hdu.sub continuous_const)).intervalIntegrable y β
  have hi_b : IntervalIntegrable (fun s => (s - β) * deriv (deriv u) s) volume y β :=
    (((continuous_id.sub continuous_const).mul hdd)).intervalIntegrable y β
  have hint2 : IntervalIntegrable (fun s => (deriv u s - c) + (s - β) * deriv (deriv u) s)
      volume y β := hi_a.add hi_b
  have hI2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF2 hint2
  rw [intervalIntegral.integral_add hi_a hi_b] at hI2
  have hsub : ∫ s in y..β, (s - β) * deriv (deriv u) s
      = -∫ s in y..β, (β - s) * deriv (deriv u) s := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  have hb : (β - β) * (deriv u β - c) - (y - β) * (deriv u y - c) = 0 := by
    rw [hc]; ring
  rw [hI1, hsub, hb] at hI2
  linarith

/-- A minimiser `t < c` of a `C¹` function has nonnegative derivative there. -/
theorem deriv_nonneg_of_isMinOn {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a c t : ℝ}
    (hmin : IsMinOn f (Icc a c) t) (ht : t ∈ Icc a c) (htc : t < c) : 0 ≤ deriv f t := by
  by_contra hneg
  rw [not_le] at hneg
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hev : ∀ᶠ x in nhds t, deriv f x < 0 :=
    hcont.continuousAt.eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  set x := t + min (ε/2) ((c - t)/2) with hx
  have hmin_pos : 0 < min (ε/2) ((c-t)/2) := lt_min (by linarith) (by linarith [htc])
  have htx : t < x := by rw [hx]; linarith
  have hxc : x < c := by
    rw [hx]
    have : min (ε/2) ((c-t)/2) ≤ (c-t)/2 := min_le_right _ _
    linarith
  have hxε : dist x t < ε := by
    rw [Real.dist_eq, hx, abs_of_pos (by linarith)]
    have : min (ε/2) ((c-t)/2) ≤ ε/2 := min_le_left _ _
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f (deriv f) htx
    (hdiff.continuous.continuousOn) (fun s _ => (hdiff s).hasDerivAt)
  have hdξ : dist ξ t < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]
    have hxt' : x - t < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hxε
      exact hxε
    linarith [hξ.2]
  have hξneg : deriv f ξ < 0 := hball hdξ
  have hslope_neg : (f x - f t) / (x - t) < 0 := by rw [← hξeq]; exact hξneg
  have hfx_lt : f x < f t := by
    have hxt : 0 < x - t := by linarith
    by_contra hcon
    rw [not_lt] at hcon
    have : 0 ≤ (f x - f t) / (x - t) := div_nonneg (by linarith) hxt.le
    linarith
  have hxmem : x ∈ Icc a c := ⟨by linarith [ht.1], hxc.le⟩
  have := isMinOn_iff.1 hmin x hxmem
  linarith

/-- Integral of a constant over a set, in `toReal * c` form. -/
theorem setIntegral_const_eq_toReal_mul (s : Set ℝ) (c : ℝ) :
    ∫ _ in s, c = (volume s).toReal * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def]

/-- Rearrangement: a set of measure `m` inside `[y,β]` has `∫_A (β-s) ≥ m²/2`. -/
theorem rearr_weight {A : Set ℝ} (hA : MeasurableSet A) {y β : ℝ} (hAsub : A ⊆ Icc y β) :
    (volume A).toReal ^ 2 / 2 ≤ ∫ s in A, (β - s) := by
  have hfinA : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hAsub)
  set m : ℝ := (volume A).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hvolT : volume (Icc (β - m) β) = ENNReal.ofReal m := by
    rw [Real.volume_Icc]; congr 1; ring
  have hfinT : volume (Icc (β - m) β) ≠ ⊤ := by rw [hvolT]; exact ENNReal.ofReal_ne_top
  have hT' : (volume (Icc (β - m) β)).toReal = m := by rw [hvolT, ENNReal.toReal_ofReal hm0]
  have hmeasT : MeasurableSet (Icc (β - m) β) := measurableSet_Icc
  -- measure of A \ T equals measure of T \ A
  have h1 : (volume (A ∩ Icc (β - m) β)).toReal + (volume (A \ Icc (β - m) β)).toReal = m := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfinA (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hfinA (measure_mono sdiff_subset)),
      measure_inter_add_diff A hmeasT]
  have h2 : (volume (Icc (β - m) β ∩ A)).toReal + (volume (Icc (β - m) β \ A)).toReal = m := by
    rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfinT (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top hfinT (measure_mono sdiff_subset)),
      measure_inter_add_diff _ hA, hT']
  have hAeq : A ∩ Icc (β - m) β = Icc (β - m) β ∩ A := Set.inter_comm _ _
  have hX : (volume (A \ Icc (β - m) β)).toReal = (volume (Icc (β - m) β \ A)).toReal := by
    rw [hAeq] at h1
    linarith
  have hgA : IntegrableOn (fun s => β - s) A :=
    ((continuous_const.sub continuous_id).integrableOn_Icc).mono_set hAsub
  have hgT : IntegrableOn (fun s => β - s) (Icc (β - m) β) :=
    (continuous_const.sub continuous_id).integrableOn_Icc
  have hsplitA := integral_inter_add_diff (f := fun s => β - s) hmeasT hgA
  have hsplitT := integral_inter_add_diff (f := fun s => β - s) hA hgT
  have hTA : ∫ s in A ∩ Icc (β - m) β, (β - s) = ∫ s in Icc (β - m) β ∩ A, (β - s) := by
    rw [hAeq]
  -- on A \ T the weight is at least m; on T \ A it is at most m
  have hlow : (volume (A \ Icc (β - m) β)).toReal * m
      ≤ ∫ s in A \ Icc (β - m) β, (β - s) := by
    have hmono := setIntegral_mono_on (μ := volume) (f := fun _ => m) (g := fun s => β - s)
      (integrableOn_const (ne_top_of_le_ne_top hfinA (measure_mono sdiff_subset)))
      (hgA.mono_set sdiff_subset) (hA.diff measurableSet_Icc) (fun s hs => by
        have hsβ : s ≤ β := (hAsub hs.1).2
        have hlt : s < β - m := by
          by_contra hc
          exact hs.2 ⟨not_lt.1 hc, hsβ⟩
        show m ≤ β - s
        linarith)
    rw [setIntegral_const_eq_toReal_mul] at hmono
    exact hmono
  have hup : ∫ s in Icc (β - m) β \ A, (β - s)
      ≤ (volume (Icc (β - m) β \ A)).toReal * m := by
    have hmono := setIntegral_mono_on (μ := volume) (f := fun s => β - s) (g := fun _ => m)
      (hgT.mono_set sdiff_subset)
      (integrableOn_const (ne_top_of_le_ne_top hfinT (measure_mono sdiff_subset)))
      (measurableSet_Icc.diff hA) (fun s hs => by
        have hsT : β - m ≤ s := hs.1.1
        show β - s ≤ m
        linarith)
    rw [setIntegral_const_eq_toReal_mul] at hmono
    exact hmono
  rw [← hX] at hup
  have hTval : ∫ s in Icc (β - m) β, (β - s) = m ^ 2 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : β - m ≤ β)]
    have hc : ∫ x in β - m..β, (β - x) = ∫ x in (0:ℝ)..m, x := by
      have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) β (a := β - m) (b := β)
      simpa [sub_self, sub_sub_cancel] using this
    rw [hc, integral_id]
    ring
  have hmain : ∫ s in Icc (β - m) β, (β - s) ≤ ∫ s in A, (β - s) := by
    linarith [hsplitA, hsplitT, hTA, hlow, hup]
  linarith [hTval, hmain]

/-- One-sided shell bound: the part of `S` at or above a minimiser `t` of `u` on `[b,d]`
satisfies `m² κ ≤ R`, where `m` is its measure. -/
theorem right_half {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {b d R κ t : ℝ} (hbd : b < d)
    (hpos2 : ∀ z ∈ Icc b d, 0 ≤ deriv (deriv u) z)
    (htmin : IsMinOn u (Icc b d) t) (ht : t ∈ Icc b d) (hκ : 0 < κ) (hR : 0 < R)
    {S : Set ℝ} (hS : MeasurableSet S) (hSsub : S ⊆ Ioo b d)
    (hval : ∀ z ∈ S, R/2 < u z ∧ u z ≤ R)
    (hcurv : ∀ z ∈ S, κ ≤ deriv (deriv u) z) :
    (volume (S ∩ Ici t)).toReal ^ 2 * κ ≤ R := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hC1 : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu).2.2
  have hdd : Continuous (deriv (deriv u)) := hC1.continuous_deriv le_rfl
  have hdu : Continuous (deriv u) := hC1.continuous
  have hdiffu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hSpm : MeasurableSet (S ∩ Ici t) := hS.inter measurableSet_Ici
  have hSpsub : S ∩ Ici t ⊆ Ioo b d := fun z hz => hSsub hz.1
  rcases Set.eq_empty_or_nonempty (S ∩ Ici t) with hemp | hne
  · rw [hemp, measure_empty, ENNReal.toReal_zero]
    norm_num [hR.le]
  have hbdd_below : BddBelow (S ∩ Ici t) := ⟨b, fun z hz => (hSpsub hz).1.le⟩
  have hbdd_above : BddAbove (S ∩ Ici t) := ⟨d, fun z hz => (hSpsub hz).2.le⟩
  obtain ⟨z0, hz0⟩ := hne
  have hyS : ∀ z ∈ S ∩ Ici t, sInf (S ∩ Ici t) ≤ z := fun z hz => csInf_le hbdd_below hz
  have hzβ : ∀ z ∈ S ∩ Ici t, z ≤ sSup (S ∩ Ici t) := fun z hz => le_csSup hbdd_above hz
  set y := sInf (S ∩ Ici t) with hy
  set β := sSup (S ∩ Ici t) with hβ
  have hne' : (S ∩ Ici t).Nonempty := ⟨z0, hz0⟩
  have ht_le_y : t ≤ y := le_csInf hne' (fun z hz => hz.2)
  have hy_mem : y ∈ closure (S ∩ Ici t) := csInf_mem_closure hne' hbdd_below
  have hβ_mem : β ∈ closure (S ∩ Ici t) := csSup_mem_closure hne' hbdd_above
  have hyR : R/2 ≤ u y := by
    have hcl : closure (S ∩ Ici t) ⊆ {x | R/2 ≤ u x} :=
      closure_minimal (fun z hz => (hval z hz.1).1.le)
        (isClosed_le continuous_const hu.continuous)
    exact hcl hy_mem
  have huβ : u β ≤ R := by
    have hcl : closure (S ∩ Ici t) ⊆ {x | u x ≤ R} :=
      closure_minimal (fun z hz => (hval z hz.1).2)
        (isClosed_le hu.continuous continuous_const)
    exact hcl hβ_mem
  have hyz0 : y ≤ z0 := hyS z0 hz0
  have hz0β : z0 ≤ β := hzβ z0 hz0
  have hyβ : y ≤ β := hyz0.trans hz0β
  have hbt : b ≤ t := ht.1
  have hbY : b ≤ y := hbt.trans ht_le_y
  have hβd : β ≤ d := csSup_le hne' (fun z hz => (hSpsub hz).2.le)
  have hyd : y ≤ d := hyz0.trans ((hSpsub hz0).2.le)
  have htd : t < d := lt_of_le_of_lt (show t ≤ z0 from hz0.2) (hSpsub hz0).2
  have hut : 0 ≤ deriv u t := deriv_nonneg_of_isMinOn hu1 htmin ht htd
  have hmono : MonotoneOn (deriv u) (Icc b d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b d)
    · exact hdu.continuousOn
    · exact (hC1.differentiable (by norm_num)).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      exact hpos2 x (Ioo_subset_Icc_self hx)
  have hdy : 0 ≤ deriv u y := le_trans hut (hmono ht ⟨hbY, hyd⟩ ht_le_y)
  have htay := taylor_second_integral hu (y := y) (β := β)
  have hFc : Continuous (fun s : ℝ => (β - s) * deriv (deriv u) s) :=
    (continuous_const.sub continuous_id).mul hdd
  have hFint : IntegrableOn (fun s : ℝ => (β - s) * deriv (deriv u) s) (Icc y β) :=
    hFc.integrableOn_Icc
  have hSp_in : S ∩ Ici t ⊆ Icc y β := fun z hz => ⟨hyS z hz, hzβ z hz⟩
  have hsplit := integral_inter_add_diff (f := fun s : ℝ => (β - s) * deriv (deriv u) s)
    hSpm hFint
  rw [Set.inter_eq_right.2 hSp_in] at hsplit
  have hrest : 0 ≤ ∫ s in Icc y β \ (S ∩ Ici t), (β - s) * deriv (deriv u) s := by
    apply setIntegral_nonneg (measurableSet_Icc.diff hSpm)
    intro s hs
    have h1 : 0 ≤ β - s := by linarith [hs.1.2]
    have h2 : 0 ≤ deriv (deriv u) s :=
      hpos2 s ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    exact mul_nonneg h1 h2
  have hcont1 : IntegrableOn (fun s : ℝ => κ * (β - s)) (Icc y β) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).integrableOn_Icc
  have hlow : ∫ s in S ∩ Ici t, κ * (β - s)
      ≤ ∫ s in S ∩ Ici t, (β - s) * deriv (deriv u) s := by
    apply setIntegral_mono_on (hcont1.mono_set hSp_in) (hFint.mono_set hSp_in) hSpm
    intro s hs
    have hsβ : s ≤ β := hzβ s hs
    have h0 : 0 ≤ β - s := by linarith
    have hc := hcurv s hs.1
    have := mul_le_mul_of_nonneg_left hc h0
    nlinarith [this]
  rw [integral_const_mul] at hlow
  have hw := rearr_weight hSpm hSp_in
  have hmain : κ * ((volume (S ∩ Ici t)).toReal ^ 2 / 2)
      ≤ ∫ s in Icc y β, (β - s) * deriv (deriv u) s := by
    have hk : κ * ((volume (S ∩ Ici t)).toReal ^ 2 / 2) ≤ κ * ∫ s in S ∩ Ici t, (β - s) :=
      mul_le_mul_of_nonneg_left hw hκ.le
    linarith [hsplit, hrest, hlow, hk]
  rw [intervalIntegral.integral_of_le hyβ] at htay
  have hsum : u β - u y - deriv u y * (β - y) ≤ R / 2 := by
    have : 0 ≤ deriv u y * (β - y) := mul_nonneg hdy (by linarith)
    linarith [huβ, hyR]
  rw [integral_Icc_eq_integral_Ioc] at hmain
  nlinarith [htay, hmain, hsum]

end RepulsiveChaos
