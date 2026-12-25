module

public import RieszChaos.Setting.PathLossProfile
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiation under the interval integral from value continuity alone

In the Picard/Duhamel construction for `exists_backwardTest_terminal` one
differentiates `z ↦ ∫ s in t₀..t, h s z` in the phase variable `z`, where
`h : ℝ → Phase → ℝ` is jointly continuous in `(s,z)` and, for each fixed
`s`, `h s` is `C¹` in `z` with a derivative bound `C` uniform in `s` on the
integration interval.

Continuity of `(s,z) ↦ fderiv (h s) z` in `s` is **not** needed:
`measurable_fderiv_with_param` (Mathlib `FDeriv.Measurable`) shows that the
parametrized derivative is Borel measurable from joint continuity of `h`
alone, and `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`
only asks for measurability and a uniform bound in `s`.

This is the weak regularity needed by the repaired reduction of
`exists_backwardTest_terminal` (see `NOTE_norm_continuity_obstruction.md`);
it avoids having to prove joint `t`-continuity of second spatial
derivatives of the `PathLossProfile` density.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace RieszChaos.ProofsB

/-- Differentiation in `z` of an interval integral `z ↦ ∫ s in t₀..t, h s z`
when `h` is jointly continuous, each slice `h s` is `C¹` in `z`, and the
`z`-derivative is uniformly bounded on the integration interval. -/
theorem m6_hasFDerivAt_intervalIntegral_z
    {h : ℝ → Phase → ℝ} {t₀ t : ℝ} {z : Phase} {C : ℝ}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2)
    (hdiff : ∀ s ∈ Set.uIcc t₀ t, ContDiff ℝ 1 (fun z' => h s z'))
    (hbdd : ∀ s ∈ Set.uIcc t₀ t, ∀ w : Phase,
      ‖fderiv ℝ (fun z' => h s z') w‖ ≤ C) :
    HasFDerivAt (fun z' : Phase => ∫ s in t₀..t, h s z')
      (∫ s in t₀..t, fderiv ℝ (fun z' => h s z') z) z := by
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (𝕜 := ℝ) (E := ℝ) (H := Phase)
    (F := fun x s => h s x)
    (F' := fun x s => fderiv ℝ (fun z' => h s z') x)
    (a := t₀) (b := t) (s := Set.univ) (x₀ := z)
    (bound := fun _ => C) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
  · -- measurability in `s` for `x` near `z`
    refine Filter.Eventually.of_forall fun x => ?_
    have hc : Continuous fun s : ℝ => h s x :=
      hh.comp (continuous_id.prodMk continuous_const)
    exact hc.aestronglyMeasurable
  · -- integrability at `x = z`
    have hc : Continuous fun s : ℝ => h s z :=
      hh.comp (continuous_id.prodMk continuous_const)
    exact hc.intervalIntegrable t₀ t
  · -- measurability of the parametrized derivative at `x = z`
    have hmeas : Measurable (fun p : ℝ × Phase => fderiv ℝ (h p.1) p.2) :=
      measurable_fderiv_with_param (𝕜 := ℝ) hh
    have hcomp : Measurable fun s : ℝ => fderiv ℝ (fun z' => h s z') z :=
      hmeas.comp (measurable_id.prodMk measurable_const)
    exact hcomp.aestronglyMeasurable
  · -- uniform bound
    refine Filter.Eventually.of_forall fun s hs => ?_
    intro x _
    exact hbdd s (Set.uIoc_subset_uIcc hs) x
  · exact intervalIntegrable_const
  · -- differentiability for a.e. `s`
    refine Filter.Eventually.of_forall fun s hs => ?_
    intro x _
    exact ((hdiff s (Set.uIoc_subset_uIcc hs)).differentiable one_ne_zero x).hasFDerivAt

/-! ## Joint continuity of the differentiated interval integral -/

local instance m6_finite_uIoc (a b : ℝ) : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
  unfold Set.uIoc
  infer_instance

/-- Joint continuity in `(t,z)` of `z ↦ ∫ s in t₀..t, fderiv (h s) z`, under
joint continuity of `h` and a uniform bound on the `z`-derivative of `h s`.
No continuity of `fderiv (h s) z` in `s` is required. -/
theorem m6_continuousOn_intervalIntegral_fderiv
    {h : ℝ → Phase → ℝ} {t₀ T C : ℝ}
    (hh : Continuous fun p : ℝ × Phase => h p.1 p.2)
    (hdiff : ∀ s ∈ profileTimeInterval T, ContDiff ℝ 1 (fun z' => h s z'))
    (hbdd : ∀ s ∈ profileTimeInterval T, ∀ w : Phase,
      ‖fderiv ℝ (fun z' => h s z') w‖ ≤ C)
    (ht₀ : t₀ ∈ profileTimeInterval T) :
    ContinuousOn (fun p : ℝ × Phase =>
      ∫ s in t₀..p.1, fderiv ℝ (fun z' => h s z') p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  set dh : ℝ → Phase → (Phase →L[ℝ] ℝ) :=
    fun s z => fderiv ℝ (fun z' => h s z') z with hdhdef
  have hmeas : Measurable (fun p : ℝ × Phase => dh p.1 p.2) :=
    measurable_fderiv_with_param (𝕜 := ℝ) hh
  have h0T : (0 : ℝ) ≤ T + 1 := le_trans ht₀.1 ht₀.2
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, h0T⟩
  have hC0 : 0 ≤ C :=
    (norm_nonneg (dh 0 0)).trans (hbdd 0 h0S 0)
  have hmz : ∀ z : Phase, Measurable fun s : ℝ => dh s z := by
    intro z
    exact hmeas.comp (measurable_id.prodMk measurable_const)
  have hcont_s : ∀ s ∈ S, Continuous fun z : Phase => dh s z := by
    intro s hs
    exact (hdiff s hs).continuous_fderiv (by simp)
  have hmemS : ∀ {a b : ℝ}, a ≤ b → 0 ≤ a → b ≤ T + 1 → ∀ s ∈ Set.uIoc a b, s ∈ S := by
    intro a b hab ha hb s hs
    have hsI : s ∈ Set.Icc a b := by
      have := Set.uIoc_subset_uIcc (a := a) (b := b) hs
      rw [Set.uIcc_of_le hab] at this
      exact this
    exact ⟨le_trans ha hsI.1, le_trans hsI.2 hb⟩
  have hmem0 : ∀ s ∈ Set.uIoc (0 : ℝ) (T + 1), s ∈ S :=
    fun s hs => hmemS h0T le_rfl le_rfl s hs
  -- helper: continuity in `z` of a fixed-endpoint integral over a subinterval of `S`
  have hfixed : ∀ {a b : ℝ}, a ≤ b → 0 ≤ a → b ≤ T + 1 →
      Continuous fun z : Phase => ∫ s in a..b, dh s z := by
    intro a b hab ha hb
    refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
      (F := fun z s => dh s z) (bound := fun _ => C)
      (a := a) (b := b) ?_ ?_ intervalIntegrable_const ?_
    · intro z
      exact (hmz z).aestronglyMeasurable
    · intro z
      refine Filter.Eventually.of_forall fun s hs => ?_
      exact hbdd s (hmemS hab ha hb s hs) z
    · refine Filter.Eventually.of_forall fun s hs => ?_
      exact hcont_s s (hmemS hab ha hb s hs)
  -- interval integrability of `s ↦ dh s z` over subintervals of `S`
  have hdh_int : ∀ z : Phase, ∀ {a b : ℝ}, a ≤ b → 0 ≤ a → b ≤ T + 1 →
      IntervalIntegrable (fun s : ℝ => dh s z) volume a b := by
    intro z a b hab ha hb
    rw [intervalIntegrable_iff]
    have hsub : Set.uIoc a b ⊆ Set.uIoc (0 : ℝ) (T + 1) := by
      intro s hs
      rw [Set.uIoc_of_le hab] at hs
      rw [Set.uIoc_of_le h0T]
      exact ⟨lt_of_le_of_lt ha hs.1, hs.2.trans hb⟩
    have hmeas_ab : AEStronglyMeasurable (fun s : ℝ => dh s z)
        (volume.restrict (Set.uIoc a b)) :=
      AEStronglyMeasurable.mono_measure (Measurable.aestronglyMeasurable (hmz z))
        (Measure.restrict_mono hsub le_rfl)
    refine Integrable.of_bound hmeas_ab C ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
    exact hbdd s (hmemS hab ha hb s hs) z
  -- the indicator trick: move the upper limit into the integrand
  let F : ℝ × Phase → ℝ → (Phase →L[ℝ] ℝ) := fun p s => if s ≤ p.1 then dh s p.2 else 0
  have hF_meas : ∀ p : ℝ × Phase,
      AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc (0 : ℝ) (T + 1))) := by
    intro p
    have h1 : Measurable (fun s : ℝ => dh s p.2) := hmz p.2
    have h2 : MeasurableSet {s : ℝ | s ≤ p.1} :=
      (isClosed_le continuous_id continuous_const).measurableSet
    have hm : Measurable (F p) :=
      Measurable.ite h2 h1 measurable_const
    exact hm.aestronglyMeasurable
  have hF_bound : ∀ p : ℝ × Phase, ∀ᵐ s ∂(volume : Measure ℝ),
      s ∈ Set.uIoc (0 : ℝ) (T + 1) → ‖F p s‖ ≤ C := by
    intro p
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hsS : s ∈ S := hmem0 s hs
    by_cases hle : s ≤ p.1
    · simp only [F, if_pos hle]
      exact hbdd s hsS p.2
    · simp only [F, if_neg hle]
      simpa using hC0
  have hIntF : ∀ (p : ℝ × Phase) {a b : ℝ}, a ≤ b → 0 ≤ a → b ≤ T + 1 →
      IntervalIntegrable (F p) volume a b := by
    intro p a b hab ha hb
    rw [intervalIntegrable_iff]
    have hsub : Set.uIoc a b ⊆ Set.uIoc (0 : ℝ) (T + 1) := by
      intro s hs
      rw [Set.uIoc_of_le hab] at hs
      rw [Set.uIoc_of_le h0T]
      exact ⟨lt_of_le_of_lt ha hs.1, hs.2.trans hb⟩
    have hmeas_ab : AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc a b)) :=
      (hF_meas p).mono_measure (Measure.restrict_mono hsub le_rfl)
    refine Integrable.of_bound hmeas_ab C ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
    have hsS : s ∈ S := hmemS hab ha hb s hs
    by_cases hle : s ≤ p.1
    · simp only [F, if_pos hle]
      exact hbdd s hsS p.2
    · simp only [F, if_neg hle]
      simpa using hC0
  have hHeq : ∀ p ∈ S ×ˢ (Set.univ : Set Phase),
      (∫ s in (0 : ℝ)..p.1, dh s p.2) = ∫ s in (0 : ℝ)..(T + 1), F p s := by
    intro p hp
    have hp1 : p.1 ∈ S := hp.1
    have h0p : (0 : ℝ) ≤ p.1 := hp1.1
    have hpT : p.1 ≤ T + 1 := hp1.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIntF p h0p le_rfl hpT) (hIntF p hpT h0p le_rfl)
    have hleft : (∫ s in (0 : ℝ)..p.1, F p s) = ∫ s in (0 : ℝ)..p.1, dh s p.2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hsle : s ≤ p.1 := (Set.uIcc_of_le h0p ▸ hs).2
      simp only [F, if_pos hsle]
    have hright : (∫ s in p.1..(T + 1), F p s) = 0 := by
      have hzero : ∀ᵐ s ∂(volume : Measure ℝ),
          s ∈ Set.uIoc p.1 (T + 1) → F p s = 0 := by
        refine Filter.Eventually.of_forall fun s hs => ?_
        have hlt : p.1 < s := (Set.uIoc_of_le hpT ▸ hs).1
        simp only [F, if_neg (not_le.mpr hlt)]
      rw [intervalIntegral.integral_congr_ae hzero]
      simp
    rw [← hsplit, hleft, hright, add_zero]
  -- joint continuity via dominated convergence with the indicator integrand
  have hIntCont : ContinuousOn
      (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..(T + 1), F p s)
      (S ×ˢ (Set.univ : Set Phase)) := by
    intro p₀ hp₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (F := F) (bound := fun _ => C) (a := 0) (b := T + 1)
      (s := S ×ˢ (Set.univ : Set Phase)) (x₀ := p₀) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun p => hF_meas p
    · exact Filter.Eventually.of_forall fun p => hF_bound p
    · have hae : ∀ᵐ s : ℝ ∂(volume : Measure ℝ), s ≠ p₀.1 := by
        rw [MeasureTheory.ae_iff]
        simpa using measure_singleton (p₀.1)
      refine hae.mono fun s hs hmem => ?_
      have hsS : s ∈ S := hmem0 s hmem
      have hcont_dh : Continuous fun p : ℝ × Phase => dh s p.2 :=
        (hcont_s s hsS).comp continuous_snd
      by_cases hlt : s < p₀.1
      · have hopen : IsOpen {p : ℝ × Phase | s < p.1} :=
          isOpen_lt continuous_const continuous_fst
        have hp_mem : p₀ ∈ {p : ℝ × Phase | s < p.1} := hlt
        have hev : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Phase)] p₀, s ≤ p.1 := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [hopen.mem_nhds hp_mem] with p hp _
          exact le_of_lt hp
        have hcongr : (fun p : ℝ × Phase => F p s) =ᶠ[𝓝[S ×ˢ (Set.univ : Set Phase)] p₀]
            fun p : ℝ × Phase => dh s p.2 := by
          filter_upwards [hev] with p hp
          simp only [F, if_pos hp]
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (hcont_dh.continuousWithinAt (s := S ×ˢ (Set.univ : Set Phase))) hcongr ?_
        simp only [F, if_pos (le_of_lt hlt)]
      · have hgt : p₀.1 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hs)
        have hopen : IsOpen {p : ℝ × Phase | p.1 < s} :=
          isOpen_lt continuous_fst continuous_const
        have hp_mem : p₀ ∈ {p : ℝ × Phase | p.1 < s} := hgt
        have hev : ∀ᶠ p in 𝓝[S ×ˢ (Set.univ : Set Phase)] p₀, ¬ (s ≤ p.1) := by
          rw [eventually_nhdsWithin_iff]
          filter_upwards [hopen.mem_nhds hp_mem] with p hp _
          exact not_le.mpr hp
        have hcongr : (fun p : ℝ × Phase => F p s) =ᶠ[𝓝[S ×ˢ (Set.univ : Set Phase)] p₀]
            fun _ : ℝ × Phase => (0 : Phase →L[ℝ] ℝ) := by
          filter_upwards [hev] with p hp
          simp only [F, if_neg hp]
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (continuous_const.continuousWithinAt (x := p₀) (s := S ×ˢ (Set.univ : Set Phase)))
          hcongr ?_
        simp only [F, if_neg (not_le.mpr hgt)]
  have hHcont : ContinuousOn (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..p.1, dh s p.2)
      (S ×ˢ (Set.univ : Set Phase)) :=
    hIntCont.congr fun p hp => hHeq p hp
  have hF0cont : ContinuousOn (fun p : ℝ × Phase => ∫ s in (0 : ℝ)..t₀, dh s p.2)
      (S ×ˢ (Set.univ : Set Phase)) :=
    ((hfixed (a := (0 : ℝ)) (b := t₀) ht₀.1 (le_refl (0 : ℝ)) ht₀.2).comp continuous_snd).continuousOn
  have hsub : ∀ p ∈ S ×ˢ (Set.univ : Set Phase),
      (∫ s in t₀..p.1, dh s p.2) =
        (∫ s in (0 : ℝ)..p.1, dh s p.2) - (∫ s in (0 : ℝ)..t₀, dh s p.2) := by
    intro p hp
    have hp1 : p.1 ∈ S := hp.1
    have h0p : (0 : ℝ) ≤ p.1 := hp1.1
    have hI1 := hdh_int p.2 h0p le_rfl hp1.2
    have hI0 := hdh_int (a := (0 : ℝ)) (b := t₀) p.2 ht₀.1 (le_refl (0 : ℝ)) ht₀.2
    exact (intervalIntegral.integral_interval_sub_left hI1 hI0).symm
  exact (hHcont.sub hF0cont).congr fun p hp => hsub p hp

end RieszChaos.ProofsB
