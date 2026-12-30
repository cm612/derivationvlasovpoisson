module

public import RieszChaos.ProofsB.S2.S2QTimeAuxCore

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos

set_option maxHeartbeats 700000 in
/-- L² bound for the occupation time of the visit set `A_r` under `f_0 dz`. -/
lemma s2_occupation_sq_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {Cvis u0 s h r : ℝ} (hCvis0 : 0 ≤ Cvis)
    (hvis : ∀ rt ∈ profileTimeInterval T, ∀ rt' ∈ profileTimeInterval T,
        |rt' - rt| ≤ u0 →
        ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ z' : Phase,
          (vlasovMeasure f 0).real {z : Phase |
              ‖position (Φ rt 0 z) - position (Φ rt 0 z')‖ ≤ a ∧
              ‖position (Φ rt' 0 z) - position (Φ rt' 0 z')‖ ≤ a} ≤
            Cvis * ProofsB.visitBound a |rt' - rt|)
    (hs : s ∈ profileTimeInterval T)
    (hs' : s + h ∈ profileTimeInterval T)
    (hh0 : 0 < h) (hh1 : h ≤ u0)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (w' : Phase) :
    (∫ w : Phase, (∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) ^ 2
          ∂(vlasovMeasure f 0))
      ≤ 3 * Cvis * h * r ^ 4 := by
  classical
  have hT : 0 < T := hbase.hT
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  let S : Set (ℝ × Phase) := {q : ℝ × Phase |
    ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
      position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r}
  have hSmeas : MeasurableSet S := s2VisSet_joint_measurable hframe hT s r w'
  let I : ℝ → Phase → ℝ≥0∞ := fun u w =>
    (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ≥0∞)) w
  let H : ℝ × Phase → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hHmeas : Measurable H := measurable_const.indicator hSmeas
  have hI_eq_H : ∀ u w, I u w = H (u, w) := by
    intro u w
    by_cases hw : w ∈ s2VisSet T Φ s r w' u
    · have hmem : (u, w) ∈ S := by simpa [S, s2VisSet] using hw
      simp [I, H, Set.indicator, hw, hmem]
    · have hmem : (u, w) ∉ S := by
        intro h
        exact hw (by simpa [S, s2VisSet] using h)
      simp [I, H, Set.indicator, hw, hmem]
  -- measurability of the real occupation time via the global set S
  let SR : ℝ × Phase → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hSRmeas : Measurable SR := measurable_const.indicator hSmeas
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) h)
  let J : Phase → ℝ := fun w => ∫ u in (0 : ℝ)..h, SR (u, w) ∂volume
  have hJ_eq_int : J = fun w : Phase => ∫ u : ℝ, SR (u, w) ∂ρ := by
    funext w
    dsimp only [J]
    rw [intervalIntegral.integral_of_le (μ := volume) hh0.le]
  have hJmeas_strong : StronglyMeasurable (fun w : Phase =>
      ∫ u : ℝ, SR (u, w) ∂ρ) :=
    MeasureTheory.StronglyMeasurable.integral_prod_left' (μ := ρ)
      hSRmeas.stronglyMeasurable
  have hJmeas : AEStronglyMeasurable J (vlasovMeasure f 0) := by
    rw [hJ_eq_int]
    exact hJmeas_strong.aestronglyMeasurable
  have hJ_nonneg : ∀ w, 0 ≤ J w := by
    intro w
    exact intervalIntegral.integral_nonneg hh0.le
      (fun u _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  -- lower integral representation of J
  let L : Phase → ℝ≥0∞ := fun w => ∫⁻ u in Set.Ioc (0 : ℝ) h, I u w
  have hI_w_meas : ∀ w : Phase, AEMeasurable (fun u : ℝ => I u w) ρ := by
    intro w
    have hpairw : Measurable (fun u : ℝ => (u, w)) :=
      measurable_id.prodMk (measurable_const (a := w))
    have hmeasH : Measurable (fun u : ℝ => H (u, w)) := hHmeas.comp hpairw
    have heq : (fun u : ℝ => I u w) = fun u : ℝ => H (u, w) := by
      funext u
      exact hI_eq_H u w
    rw [heq]
    exact hmeasH.aemeasurable
  have hL_finite : ∀ w, L w ≠ ⊤ := by
    intro w
    have hle : L w ≤ ENNReal.ofReal h := by
      have h1 : ∀ u, I u w ≤ (1 : ℝ≥0∞) := by
        intro u
        by_cases hu : w ∈ s2VisSet T Φ s r w' u <;> simp [I, hu]
      calc L w ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) h, (1 : ℝ≥0∞) :=
            lintegral_mono h1
        _ = (volume : Measure ℝ) (Set.Ioc (0 : ℝ) h) := by
            rw [setLIntegral_one]
        _ = ENNReal.ofReal h := by
            rw [Real.volume_Ioc, sub_zero]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hSR_ofReal : ∀ q : ℝ × Phase, H q = ENNReal.ofReal (SR q) := by
    intro q
    by_cases hq : q ∈ S <;> simp [H, SR, Set.indicator, hq]
  have hJ_ofReal : ∀ w, ENNReal.ofReal (J w) = L w := by
    intro w
    have hnn : 0 ≤ᵐ[ρ] (fun u : ℝ => SR (u, w)) :=
      Eventually.of_forall fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hpairw : Measurable (fun u : ℝ => (u, w)) :=
      measurable_id.prodMk (measurable_const (a := w))
    have hmeas : AEStronglyMeasurable (fun u : ℝ => SR (u, w)) ρ :=
      (hSRmeas.comp hpairw).aestronglyMeasurable
    have hEq := integral_eq_lintegral_of_nonneg_ae hnn hmeas
    have hcongr : (∫⁻ u in Set.Ioc (0 : ℝ) h, ENNReal.ofReal (SR (u, w))) = L w := by
      refine lintegral_congr fun u => ?_
      rw [← hSR_ofReal (u, w), ← hI_eq_H u w]
    dsimp only [J]
    rw [intervalIntegral.integral_of_le (μ := volume) hh0.le]
    change ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) h, SR (u, w) ∂volume) = L w
    rw [hEq, hcongr]
    exact ENNReal.ofReal_toReal (hL_finite w)
  have hreal_ind_eq : ∀ (u : ℝ) (w : Phase),
      (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w = SR (u, w) := by
    intro u w
    by_cases hw : w ∈ s2VisSet T Φ s r w' u
    · have hmem : (u, w) ∈ S := by simpa [S, s2VisSet] using hw
      simp [SR, Set.indicator, hw, hmem]
    · have hmem : (u, w) ∉ S := by
        intro h
        exact hw (by simpa [S, s2VisSet] using h)
      simp [SR, Set.indicator, hw, hmem]
  have hJ0_eq_J : ∀ w : Phase,
      (∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) = J w := by
    intro w
    dsimp only [J]
    rw [intervalIntegral.integral_of_le (μ := volume) hh0.le,
      intervalIntegral.integral_of_le (μ := volume) hh0.le]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    exact hreal_ind_eq u w
  -- occupation square as a double integral
  have hsq_lin : (∫ w : Phase, J w ^ 2 ∂(vlasovMeasure f 0))
      = (∫⁻ w : Phase, (L w) ^ 2 ∂(vlasovMeasure f 0)).toReal := by
    have hnn : 0 ≤ᵐ[vlasovMeasure f 0] (fun w : Phase => J w ^ 2) :=
      Eventually.of_forall fun w => sq_nonneg _
    have hmeas_sq : AEStronglyMeasurable (fun w : Phase => J w ^ 2) (vlasovMeasure f 0) :=
      hJmeas.pow 2
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas_sq]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [ENNReal.ofReal_pow (hJ_nonneg w) 2, hJ_ofReal w]
  -- Fubini/Tonelli swap
  have hAEM : AEMeasurable (fun p : Phase × (ℝ × ℝ) =>
      I p.2.1 p.1 * I p.2.2 p.1)
      ((vlasovMeasure f 0).prod (ρ.prod ρ)) := by
    have h1 : Measurable (fun p : Phase × (ℝ × ℝ) => I p.2.1 p.1) := by
      have hmap : Measurable (fun p : Phase × (ℝ × ℝ) => (p.2.1, p.1)) :=
        (measurable_fst.comp measurable_snd).prodMk measurable_fst
      have hcomp : Measurable (fun p : Phase × (ℝ × ℝ) => H (p.2.1, p.1)) :=
        hHmeas.comp hmap
      have heq : (fun p : Phase × (ℝ × ℝ) => I p.2.1 p.1) =
          fun p => H (p.2.1, p.1) := by
        funext p
        exact hI_eq_H p.2.1 p.1
      rw [heq]
      exact hcomp
    have h2 : Measurable (fun p : Phase × (ℝ × ℝ) => I p.2.2 p.1) := by
      have hmap : Measurable (fun p : Phase × (ℝ × ℝ) => (p.2.2, p.1)) :=
        (measurable_snd.comp measurable_snd).prodMk measurable_fst
      have hcomp : Measurable (fun p : Phase × (ℝ × ℝ) => H (p.2.2, p.1)) :=
        hHmeas.comp hmap
      have heq : (fun p : Phase × (ℝ × ℝ) => I p.2.2 p.1) =
          fun p => H (p.2.2, p.1) := by
        funext p
        exact hI_eq_H p.2.2 p.1
      rw [heq]
      exact hcomp
    exact (h1.mul h2).aemeasurable
  have hstep4 : ∀ q : ℝ × ℝ,
      (∫⁻ w : Phase, I q.1 w * I q.2 w ∂(vlasovMeasure f 0))
        = vlasovMeasure f 0 (s2VisSet T Φ s r w' q.1 ∩ s2VisSet T Φ s r w' q.2) := by
    intro q
    have hpt : ∀ w : Phase, I q.1 w * I q.2 w =
        (s2VisSet T Φ s r w' q.1 ∩ s2VisSet T Φ s r w' q.2).indicator
          (fun _ => (1 : ℝ≥0∞)) w := by
      intro w
      by_cases h1 : w ∈ s2VisSet T Φ s r w' q.1 <;>
        by_cases h2 : w ∈ s2VisSet T Φ s r w' q.2 <;>
        simp [I, Set.indicator, h1, h2]
    have hmeasI : MeasurableSet (s2VisSet T Φ s r w' q.1 ∩ s2VisSet T Φ s r w' q.2) :=
      (s2VisSet_measurable hframe hT s r w' q.1).inter
        (s2VisSet_measurable hframe hT s r w' q.2)
    rw [lintegral_congr hpt, lintegral_indicator_const hmeasI, one_mul]
  -- pair-measure bound from the visit estimate
  let A : ℝ → Set Phase := fun u => s2VisSet T Φ s r w' u
  have hAmeas : ∀ u, MeasurableSet (A u) := fun u => s2VisSet_measurable hframe hT s r w' u
  let pfun : ℝ → ℝ → ℝ := fun u v => (vlasovMeasure f 0).real (A u ∩ A v)
  have hp_nonneg : ∀ u v, 0 ≤ pfun u v := fun u v => measureReal_nonneg
  have hreal_bound : ∀ u ∈ Set.Ioc (0 : ℝ) h, ∀ v ∈ Set.Ioc (0 : ℝ) h,
      pfun u v ≤ Cvis * ProofsB.visitBound r |v - u| := by
    intro u hu v hv
    have hrt : s + u ∈ profileTimeInterval T := by
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hu.1, hu.2]
    have hrt' : s + v ∈ profileTimeInterval T := by
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hv.1, hv.2]
    have hsep : |(s + v) - (s + u)| ≤ u0 := by
      have habs : |(s + v) - (s + u)| = |v - u| := by
        rw [add_sub_add_left_eq_sub]
      rw [habs]
      have hle : |v - u| ≤ h := abs_le.mpr ⟨by linarith [hv.1, hu.2],
        by linarith [hv.2, hu.1]⟩
      exact hle.trans hh1
    have hvisu := hvis (s + u) hrt (s + v) hrt' hsep r hr0 hr1 w'
    have hclampu : s2clamp T (s + u) = s + u := s2clamp_of_mem hrt
    have hclampv : s2clamp T (s + v) = s + v := s2clamp_of_mem hrt'
    have hseteq : A u ∩ A v = {z : Phase |
        ‖position (Φ (s + u) 0 z) - position (Φ (s + u) 0 w')‖ ≤ r ∧
        ‖position (Φ (s + v) 0 z) - position (Φ (s + v) 0 w')‖ ≤ r} := by
      ext z
      simp only [A, s2VisSet, hclampu, hclampv, mem_inter_iff, mem_setOf_eq]
    dsimp only [pfun]
    rw [hseteq]
    have habs : |(s + v) - (s + u)| = |v - u| := by rw [add_sub_add_left_eq_sub]
    rw [← habs]
    exact hvisu
  have hp_cube : ∀ u ∈ Set.Ioc (0 : ℝ) h, ∀ v ∈ Set.Ioc (0 : ℝ) h,
      pfun u v ≤ Cvis * r ^ 3 := by
    intro u hu v hv
    have h1 := hreal_bound u hu v hv
    have h2 := ProofsB.visitBound_le_cube (a := r) (u := |v - u|) hr0.le (abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCvis0)
  have hp_ratio : ∀ u ∈ Set.Ioc (0 : ℝ) h, ∀ v ∈ Set.Ioc (0 : ℝ) h, u ≠ v →
      pfun u v ≤ Cvis * (r ^ 6 / |u - v| ^ 3) := by
    intro u hu v hv huv
    have h1 := hreal_bound u hu v hv
    have hpos : 0 < |v - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm huv))
    have h2 := ProofsB.visitBound_le_ratio (a := r) (u := |v - u|) hr0.le hpos
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hCvis0)
    have habs : |v - u| = |u - v| := abs_sub_comm v u
    simpa [habs] using h3
  have hlin := ProofsB.lintegral_timePair_le_of_min_bound_gen
    (p := pfun) (a := r) (a0 := 0) (b0 := h) (C := Cvis)
    hr0 (by linarith) hCvis0 hp_nonneg hp_cube hp_ratio
  have hpair_nonfinite : ∀ u v, vlasovMeasure f 0 (A u ∩ A v) ≠ ⊤ := by
    intro u v
    haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
      isProbabilityMeasure_vlasovMeasure_zero hbase
    exact ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
  have hpair_eq : (∫⁻ q : ℝ × ℝ, vlasovMeasure f 0 (A q.1 ∩ A q.2)
        ∂(ρ.prod ρ))
      = ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (pfun q.1 q.2) ∂(ρ.prod ρ) := by
    refine lintegral_congr fun q => ?_
    dsimp only [pfun]
    change (vlasovMeasure f 0) (A q.1 ∩ A q.2) =
      ENNReal.ofReal (((vlasovMeasure f 0) (A q.1 ∩ A q.2)).toReal)
    exact (ENNReal.ofReal_toReal (hpair_nonfinite q.1 q.2)).symm
  have hlin' : (∫⁻ q : ℝ × ℝ, vlasovMeasure f 0 (A q.1 ∩ A q.2)
        ∂(ρ.prod ρ)) ≤ ENNReal.ofReal (3 * Cvis * h * r ^ 4) := by
    rw [hpair_eq]
    simpa using hlin
  have hmain_lin : (∫⁻ w : Phase, (L w) ^ 2 ∂(vlasovMeasure f 0))
      ≤ ENNReal.ofReal (3 * Cvis * h * r ^ 4) := by
    calc (∫⁻ w : Phase, (L w) ^ 2 ∂(vlasovMeasure f 0))
        = ∫⁻ w : Phase, ∫⁻ q : ℝ × ℝ, I q.1 w * I q.2 w ∂(ρ.prod ρ)
            ∂(vlasovMeasure f 0) := by
          refine lintegral_congr fun w => ?_
          dsimp only [L]
          rw [sq]
          exact (lintegral_prod_mul (hI_w_meas w) (hI_w_meas w)).symm
      _ = ∫⁻ q : ℝ × ℝ, ∫⁻ w : Phase, I q.1 w * I q.2 w
            ∂(vlasovMeasure f 0) ∂(ρ.prod ρ) :=
          lintegral_lintegral_swap hAEM
      _ = ∫⁻ q : ℝ × ℝ, vlasovMeasure f 0 (A q.1 ∩ A q.2) ∂(ρ.prod ρ) := by
          refine lintegral_congr fun q => ?_
          exact hstep4 q
      _ ≤ ENNReal.ofReal (3 * Cvis * h * r ^ 4) := hlin'
  have hJ0_eq_sq : (∫ w : Phase, (∫ u in (0 : ℝ)..h,
        (s2VisSet T Φ s r w' u).indicator (fun _ => (1 : ℝ)) w ∂volume) ^ 2
          ∂(vlasovMeasure f 0))
      = ∫ w : Phase, J w ^ 2 ∂(vlasovMeasure f 0) :=
    integral_congr_ae (Eventually.of_forall fun w => by
      dsimp only
      rw [hJ0_eq_J w])
  rw [hJ0_eq_sq]
  calc (∫ w : Phase, J w ^ 2 ∂(vlasovMeasure f 0))
      = (∫⁻ w : Phase, (L w) ^ 2 ∂(vlasovMeasure f 0)).toReal := hsq_lin
    _ ≤ (ENNReal.ofReal (3 * Cvis * h * r ^ 4)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain_lin
    _ = 3 * Cvis * h * r ^ 4 := ENNReal.toReal_ofReal (by positivity)

end RieszChaos

