module

public import RieszChaos.ProofsB.SoftReverse.Sdme3K
public import RieszChaos.ProofsB.SoftReverse.Sdvd3Core

/-! # The measurability input `SdvMeasStmt` of the reversed problem (prefix `sdme_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **`SdvMeasStmt`.** -/
theorem sdme_meas : SdvMeasStmt := by
  intro C d T t₀ χ g Φ C₂ N hD S hS Ot L ht₀
  have hD' : SdyData C d t₀ χ (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) := sdy_reverse hD ht₀.1 ht₀.2
  have hS' : IsRegularisedParticleFlow χ d (sdvdRevFlow S) := sdv4_flow hS
  have ht₀m : t₀ ∈ softTimeInterval t₀ := ⟨ht₀.1.le, le_rfl⟩
  have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure (sdyRevG t₀ g) 0) := hD'.prob 0 ⟨le_rfl, ht₀.1.le⟩
  -- the clamped time and the reversed time
  have hr : Measurable (fun p : ℝ × Config N => sdgClamp t₀ p.1) :=
    (sdgClamp_cont t₀).measurable.comp measurable_fst
  have hmem : ∀ x : ℝ, sdgClamp t₀ x ∈ softTimeInterval t₀ := sdgClamp_mem ht₀.1
  have hidem : ∀ x : ℝ, sdgClamp t₀ (sdgClamp t₀ x) = sdgClamp t₀ x := fun x => sdgClamp_eq (hmem x)
  have hu : ∀ x : ℝ, t₀ - sdgClamp t₀ x ∈ softTimeInterval T := fun x =>
    ⟨by linarith [(hmem x).2], by linarith [(hmem x).1, ht₀.2]⟩
  have hF : Measurable (sdvdF (N := N)) := sdv4_F_measurable
  have hind : ∀ {β : Type} [MeasurableSpace β] [Zero β] (f : ℝ → Config N → β),
      Measurable (fun p : ℝ × Config N => f (sdgClamp t₀ p.1) p.2) →
      Measurable (fun p : ℝ × Config N => (softTimeInterval t₀).indicator (fun s => f s p.2) p.1) := by
    intro β _ _ f hf
    have h := hf.indicator (show MeasurableSet {p : ℝ × Config N | p.1 ∈ softTimeInterval t₀} from
      measurable_fst measurableSet_Icc)
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ softTimeInterval t₀
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ {p : ℝ × Config N |
        p.1 ∈ softTimeInterval t₀} from hp), sdgClamp_eq hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ {p : ℝ × Config N |
        p.1 ∈ softTimeInterval t₀} from hp)]
  -- the reversed flow at time `t₀`
  have hW : Measurable (fun p : ℝ × Config N => sdvdF (S t₀ p.2)) :=
    hF.comp ((hS.measurable t₀).comp measurable_snd)
  have hrW : Measurable (fun p : ℝ × Config N => (sdgClamp t₀ p.1, sdvdF (S t₀ p.2))) := hr.prodMk hW
  refine ⟨fun s hs => sdme_kx hD' Ot N hs, ?_, ?_, ?_⟩
  · refine hind (fun s Z => if pathLogRatio S g (g 0) (t₀ - s) Z ≤ L then
      sdsb_F' χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀ s (sdvdF (S (t₀ - s) Z)) else 0) ?_
    have hq : Measurable (fun p : ℝ × Config N => (t₀ - sdgClamp t₀ p.1, p.2)) :=
      (measurable_const.sub hr).prodMk measurable_snd
    have hplr : Measurable (fun p : ℝ × Config N =>
        pathLogRatio S g (g 0) (t₀ - sdgClamp t₀ p.1) p.2) := by
      have h := (sdme_plr hD hS).comp hq
      simp only [Function.comp_def, fun x => sdgClamp_eq (hu x)] at h
      exact h
    have hY : Measurable (fun p : ℝ × Config N => sdvdF (S (t₀ - sdgClamp t₀ p.1) p.2)) :=
      hF.comp ((sdme_S hS).comp hq)
    have hξ : Measurable (fun p : ℝ × Config N => fun i =>
        sdyRevΦ t₀ Φ 0 (sdgClamp t₀ p.1) (sdvdF (S (t₀ - sdgClamp t₀ p.1) p.2) i)) :=
      measurable_pi_iff.mpr fun i => (sdme_back_cont hD').measurable.comp
        (f := fun p : ℝ × Config N => (sdgClamp t₀ p.1,
          sdvdF (S (t₀ - sdgClamp t₀ p.1) p.2) i))
        (hr.prodMk ((measurable_pi_apply i).comp hY)) |> fun h => by
          simp only [Function.comp_def, hidem] at h
          exact h
    have hk : Measurable (fun p : ℝ × Config N => sdsb_k χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) Ot.P t₀
        (sdgClamp t₀ p.1) (fun i => sdyRevΦ t₀ Φ 0 (sdgClamp t₀ p.1)
          (sdvdF (S (t₀ - sdgClamp t₀ p.1) p.2) i))) := by
      have h := (sdme_k hD' Ot N).comp (hr.prodMk hξ)
      simp only [Function.comp_def, hidem] at h
      exact h
    have hsc : Measurable (fun p : ℝ × Config N => sdsa_F χ d (sdyRevG t₀ g) (sdgClamp t₀ p.1) N
        (sdvdF (S (t₀ - sdgClamp t₀ p.1) p.2))) := by
      have h := (sdme_sdsa hD' N).comp (hr.prodMk hY)
      simp only [Function.comp_def, hidem] at h
      exact h
    refine Measurable.ite (measurableSet_le hplr measurable_const) ?_ measurable_const
    exact hk.add (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hsc))
  · refine hind (fun s Z => sdeErr χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)
      (vlasovMeasure (sdyRevG t₀ g) 0) (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ)) s (Ot.P s t₀)
      (sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) s (sdvdF (S t₀ Z)))) ?_
    have hξ : Measurable (fun p : ℝ × Config N =>
        sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) (sdgClamp t₀ p.1) (sdvdF (S t₀ p.2))) := by
      have h := (sdme_xi hD' hS').comp hrW
      simp only [Function.comp_def, hidem] at h
      exact h
    have h := (sdme_err hD' Ot N).comp
      (f := fun p : ℝ × Config N => ((sdgClamp t₀ p.1, t₀),
        sdeξ (sdyRevΦ t₀ Φ) (sdvdRevFlow S) (sdgClamp t₀ p.1) (sdvdF (S t₀ p.2))))
      ((hr.prodMk measurable_const).prodMk hξ)
    simp only [Function.comp_def, hidem, sdgClamp_eq ht₀m] at h
    exact h
  · refine hind (fun s Z => (N : ℝ)⁻¹ * ∑ i : Fin N,
      inner ℝ (velocityScore (sdyRevG t₀ g) s (sdvdRevFlow S s (sdvdF (S t₀ Z)) i))
        (regularisedRieszField 2 χ d (sdyRevG t₀ g) s
          (position (sdvdRevFlow S s (sdvdF (S t₀ Z)) i)))) ?_
    have hV : Measurable (fun p : ℝ × Config N =>
        sdvdRevFlow S (sdgClamp t₀ p.1) (sdvdF (S t₀ p.2))) := (sdme_S hS').comp hrW
    have h := (sdme_sdsa hD' N).comp (hr.prodMk hV)
    simp only [Function.comp_def, hidem] at h
    exact h

end RieszChaos.ProofsB
