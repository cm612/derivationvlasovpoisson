module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrRepeatPast
public import ChaosF.Section4.Proofs.RatioPrefix
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section2.Proofs.ImpNorms

/-! # Mean of the positive near-price row at the past step -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S6 S7
open scoped ENNReal

private lemma out_o_past_occ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b : ℝ} (hs : s ∈ paddedWindow T pad)
    (hW : Ico a b ⊆ paddedWindow T pad) (z : Phase) {r : ℝ} (hr : 0 < r) :
    let μ := RepulsiveChaos.markLaw f s
    Measurable (signedOcc φ s a b z r) ∧
      (∫⁻ x, signedOcc φ s a b z r x ∂μ) ≤
        ENNReal.ofReal (coarseMassK Cf cf*r^3)*volume (Icc a b) := by
  classical
  intro μ
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  let S : Set (Phase × ℝ) := Prod.snd ⁻¹' Ico a b
  have hS : MeasurableSet S := measurable_snd measurableSet_Ico
  let D (p : Phase × ℝ) := ‖(φ p.2 s p.1).1 - (φ p.2 s z).1‖
  have hD : ContinuousOn D S := by
    have hswap : MapsTo (fun p : Phase × ℝ => (p.2,p.1)) S (Ico a b ×ˢ (univ : Set Phase)) :=
      fun p hp => ⟨hp,mem_univ _⟩
    have hv := (im_cont_var hφ hs hW).comp continuous_swap.continuousOn hswap
    have ht := (im_cont_time hφ hs hW z).comp continuous_swap.continuousOn hswap
    exact ((continuous_fst.comp_continuousOn hv).sub (continuous_fst.comp_continuousOn ht)).norm
  let F (p : Phase × ℝ) : ℝ≥0∞ := if S.piecewise D (fun _ => 0) p ≤ r then 1 else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_le
      (hD.measurable_piecewise continuous_const.continuousOn hS) measurable_const)
      measurable_const measurable_const
  let ν := (volume : Measure ℝ).restrict (Ico a b)
  have hEq (x : Phase) : signedOcc φ s a b z r x = ∫⁻ t, F (x,t) ∂ν := by
    unfold signedOcc
    rw [← restrict_Ico_eq_restrict_Icc]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
    have hm : (x,t) ∈ S := ht
    simp [F, Set.piecewise_eq_of_mem S D _ hm, D]
  refine ⟨?_, ?_⟩
  · rw [funext hEq]
    exact hF.lintegral_prod_right' (ν := ν)
  · simp_rw [hEq]
    rw [lintegral_lintegral_swap hF.aemeasurable]
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (coarseMassK Cf cf*r^3)) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with t ht
      let B := {x | ‖(φ t s x).1 - (φ t s z).1‖ ≤ r}
      have hB : MeasurableSet B :=
        measurableSet_le (((im_slice_cont hφ hs (hW ht)).measurable.fst.sub
          measurable_const).norm) measurable_const
      have he : (fun x => F (x,t)) = B.indicator 1 := by
        funext x
        have hs' : (x,t) ∈ S := ht
        simp [F, Set.piecewise_eq_of_mem S D _ hs', D, B, Set.indicator]
      rw [he, lintegral_indicator_one hB]
      have hb := coarse_one_mass hf hφ hs (hW ht) μ 1 zero_le_one
        (by simp [μ]) (φ t s z).1 r hr
      simpa only [B, norm_sub_rev, one_mul] using hb
    · unfold ν
      rw [lintegral_const, restrict_Ico_eq_restrict_Icc, Measure.restrict_apply_univ]

private lemma out_o_past_geom (ε R : ℝ) (hε : 0 < ε) {k : ℕ}
    (hk : ε*(2:ℝ)^k ≤ 2*R) :
    ∑ j ∈ Finset.range (k+1), min R (ε*(2:ℝ)^j) ≤ 4*R := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), ε*(2:ℝ)^j :=
      Finset.sum_le_sum fun j _ => min_le_right _ _
    _ = ε*((2:ℝ)^(k+1)-1) := by
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num
    _ ≤ _ := by rw [pow_succ]; nlinarith

theorem out_o_past_mean (pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → I.InTime E.T → 0 < I.h → I.h ≤ pad → Cf*(2*I.h)^2 ≤ 1/4 →
      ∀ (b : Bool) (z : Phase) (R : ℝ), 0 < R →
        (∫⁻ x, ENNReal.ofReal (if I.pr E b x z ≤ R then I.pb E b x z else 0)
          ∂RepulsiveChaos.markLaw E.f (I.from' b)) ≤ ENNReal.ofReal (C * charge N * I.h * R) := by
  classical
  let K := max 1 (coarseMassK Cf cf)
  refine ⟨16384*K, mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro N hn E I hE ht hh hp hsmall b z R hR
  let s := I.from' b
  let μ := RepulsiveChaos.markLaw E.f s
  let ε := E.ε N
  have hε : 0 < ε := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hM := coarseMassK_nonneg Cf cf hE.data.C_pos.le
  have hpr (x : Phase) : ε ≤ I.pr E b x z := (ratio_price_min I E hE ht hn b x z).1
  by_cases hεR : ε ≤ R
  swap
  · simp only [ite_eq_right (fun h => hεR ((hpr _).trans h)), ENNReal.ofReal_zero, lintegral_zero, zero_le]
  have hs := miss_padded hE ht (miss_from_mem ht b)
  have hW : Ico I.a (I.b+I.h) ⊆ paddedWindow E.T pad := by
    intro t ht'
    exact ⟨by linarith [ht'.1,ht.start], by linarith [ht'.2,ht.stop]⟩
  obtain ⟨k,_,hk,hcover⟩ := dyadic_radii ε R hε hεR
  let r (j : ℕ) := min R (ε*(2:ℝ)^j)
  let J := Finset.range (k+1)
  let W (j : ℕ) (x : Phase) := ENNReal.ofReal (32*charge N/(r j)^2) *
    signedOcc E.φ s I.a (I.b+I.h) z (4*r j) x
  have hr (j : ℕ) : 0 < r j := lt_min hR (by positivity)
  have hocc (j : ℕ) := out_o_past_occ hE.data hE.flow hs hW z (show 0 < 4*r j by positivity)
  have hpoint (x : Phase) :
      ENNReal.ofReal (if I.pr E b x z ≤ R then I.pb E b x z else 0) ≤ ∑ j ∈ J, W j x := by
    by_cases hx : I.pr E b x z ≤ R
    · obtain ⟨j,hj,h₁,h₂⟩ := hcover _ (hε.le.trans (hpr x)) hx
      rw [max_eq_right (hpr x)] at h₂
      rw [ite_eq_left hx, ratio_pb_symm]
      have h₁' : I.pr E b z x ≤ r j := by rwa [ratio_pr_symm]
      have h₂' : r j ≤ 2*I.pr E b z x := by
        rw [ratio_pr_symm]
        exact (min_le_right _ _).trans h₂
      exact (arr_repeat_past hn I E hE ht hh hp hsmall b z x (r j) h₁' h₂').trans
        (Finset.single_le_sum (f := fun i => W i x) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : j < k+1)))
    · simp [hx]
  have hvol : volume (Icc I.a (I.b+I.h)) ≤ ENNReal.ofReal (2*I.h) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith [ht.length])
  have hrow (j : ℕ) : (∫⁻ x, W j x ∂μ) ≤ ENNReal.ofReal (4096*K*charge N*I.h*r j) := by
    unfold W
    rw [lintegral_const_mul _ (hocc j).1]
    calc
      _ ≤ ENNReal.ofReal (32*charge N/(r j)^2) *
          (ENNReal.ofReal (K*(4*r j)^3)*ENNReal.ofReal (2*I.h)) := by
        gcongr
        exact (hocc j).2.trans (by gcongr; exact le_max_right _ _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [(hr j).ne']
        ring
  calc
    _ ≤ ∫⁻ x, ∑ j ∈ J, W j x ∂μ := lintegral_mono hpoint
    _ = ∑ j ∈ J, ∫⁻ x, W j x ∂μ :=
      lintegral_finsetSum _ (fun j _ => measurable_const.mul (hocc j).1)
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (4096*K*charge N*I.h*r j) := Finset.sum_le_sum fun j _ => hrow j
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← Finset.mul_sum]
      apply ENNReal.ofReal_le_ofReal
      have hkR : ε*(2:ℝ)^k ≤ 2*R := by linarith [(hk k le_rfl).2.trans (min_le_left _ _)]
      calc
        _ ≤ (4096*K*charge N*I.h)*(4*R) :=
          mul_le_mul_of_nonneg_left (out_o_past_geom ε R hε hkR) (by positivity)
        _ = _ := by ring

end ChaosF.Proofs
