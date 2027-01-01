module

public import VPFPChaos.Tracking.F1.Canonical
public import VPFPChaos.Tracking.F1.EnergyZero
public import VPFPChaos.Tracking.F1.InitRestrict

/-!
# Block F1: measurability and continuity of the energy functional

This file collects measurability of `trkF1_energyReal` as a function of a configuration,
continuity of `trkF1_energyReal` along a collision-free path, and the rational-time reduction
of the supremum over `[0,T]` used for a.e. measurability of the maximal energy.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The real truncated energy is measurable in the configuration. -/
lemma trkF1_energyReal_measurable (N : ℕ) {n : ℕ} :
    Measurable (fun z : Config n => trkF1_energyReal N z) := by
  classical
  unfold trkF1_energyReal
  have hkin : Measurable (fun z : Config n =>
      ∑ i : Fin n, ‖(z i).2‖ ^ 2) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).snd.norm.pow_const 2
  have hpot : Measurable (fun z : Config n =>
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ‖(z i).1 - (z j).1‖⁻¹) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    have hnorm : Measurable (fun z : Config n => ‖(z i).1 - (z j).1‖) :=
      ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst).norm
    exact hnorm.inv
  exact (measurable_const.mul hkin).add (measurable_const.mul hpot)

/-- The truncated energy as an `ℝ≥0∞`-valued function of the configuration is measurable. -/
lemma trkF1_energy_config_measurable (N : ℕ) {n : ℕ} (t : ℝ) :
    Measurable (fun z : Config n => trkF1_energy N (fun _ : ℝ => z) t) := by
  classical
  unfold trkF1_energy
  have hkin : Measurable (fun z : Config n =>
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin n, ‖(z i).2‖ ^ 2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).snd.norm.pow_const 2
  have hpot : Measurable (fun z : Config n =>
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        trkF1_invLen ((z i).1 - (z j).1)) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun j _ => ?_
    exact trkF1_invLen_measurable.comp
      ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst)
  exact hkin.add (measurable_const.mul hpot)

/-- A finite sum of continuous-on functions is continuous on. -/
private lemma trkF1_continuousOn_sum {ι : Type*} {T : ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => ∑ i ∈ s, f i t) (Icc (0 : ℝ) T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc (0 : ℝ) T))
  | insert a s ha ih =>
      have ha_cont : ContinuousOn (f a) (Icc (0 : ℝ) T) :=
        hf a (Finset.mem_insert_self a s)
      have hs_cont : ContinuousOn (fun t => ∑ i ∈ s, f i t) (Icc (0 : ℝ) T) :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hadd : ContinuousOn (fun t => f a t + ∑ i ∈ s, f i t) (Icc (0 : ℝ) T) :=
        ha_cont.add hs_cont
      convert hadd using 1
      funext t
      rw [Finset.sum_insert ha]

/-- Continuity of the real energy along a collision-free continuous path. -/
lemma trkF1_energyReal_continuousOn_path {N n : ℕ} {T : ℝ} {Z : ℝ → Config n}
    (hZcont : ContinuousOn Z (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin n, i ≠ j →
      (Z t i).1 - (Z t j).1 ≠ 0) :
    ContinuousOn (fun t => trkF1_energyReal N (Z t)) (Icc (0 : ℝ) T) := by
  classical
  unfold trkF1_energyReal
  have hkin : ContinuousOn (fun t => ∑ i : Fin n, ‖(Z t i).2‖ ^ 2)
      (Icc (0 : ℝ) T) := by
    refine trkF1_continuousOn_sum Finset.univ fun i _ => ?_
    have hi : ContinuousOn (fun t : ℝ => (Z t i).2) (Icc (0 : ℝ) T) := by
      simpa only [Function.comp_def] using
        (continuous_snd.comp (continuous_apply i)).comp_continuousOn hZcont
    exact (continuous_norm.comp_continuousOn hi).pow 2
  have hpot : ContinuousOn (fun t => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter
      (fun j : Fin n => i < j), ‖(Z t i).1 - (Z t j).1‖⁻¹) (Icc (0 : ℝ) T) := by
    refine trkF1_continuousOn_sum Finset.univ fun i _ => ?_
    refine trkF1_continuousOn_sum (Finset.univ.filter (fun j : Fin n => i < j))
      fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    have hxi : ContinuousOn (fun t : ℝ => (Z t i).1) (Icc (0 : ℝ) T) := by
      simpa only [Function.comp_def] using
        (continuous_fst.comp (continuous_apply i)).comp_continuousOn hZcont
    have hxj : ContinuousOn (fun t : ℝ => (Z t j).1) (Icc (0 : ℝ) T) := by
      simpa only [Function.comp_def] using
        (continuous_fst.comp (continuous_apply j)).comp_continuousOn hZcont
    have hdiff : ContinuousOn (fun t : ℝ => (Z t i).1 - (Z t j).1) (Icc (0 : ℝ) T) :=
      hxi.sub hxj
    have hnorm : ContinuousOn (fun t => ‖(Z t i).1 - (Z t j).1‖) (Icc (0 : ℝ) T) :=
      hdiff.norm
    have hne : ∀ t ∈ Icc (0 : ℝ) T, ‖(Z t i).1 - (Z t j).1‖ ≠ 0 := by
      intro t ht
      simpa [norm_eq_zero] using hsep t ht i j hij
    exact hnorm.inv₀ hne
  exact (continuousOn_const.mul hkin).add (continuousOn_const.mul hpot)

/-- Rational-time reduction of the supremum of a continuous real function on `[0,T]`. -/
lemma trkF1_iSup_Icc_eq_iSup_rat {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) T)) :
    (⨆ t : {t : ℝ // t ∈ Icc (0 : ℝ) T}, f t.1)
      = ⨆ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T}, f (q : ℝ) := by
  classical
  let I := {t : ℝ // t ∈ Icc (0 : ℝ) T}
  let Q := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T}
  have hIne : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hQne : Nonempty Q :=
    ⟨⟨0, by simpa using (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT.le⟩)⟩⟩
  haveI : Nonempty I := hIne
  haveI : Nonempty Q := hQne
  have hIccne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn hIccne hf
  have hmax' : ∀ x ∈ Icc (0 : ℝ) T, f x ≤ f t0 := (isMaxOn_iff.mp hmax)
  have hbddI : BddAbove (Set.range fun t : I => f t.1) :=
    ⟨f t0, by rintro _ ⟨t, rfl⟩; exact hmax' t.1 t.2⟩
  have hIle : (⨆ t : I, f t.1) ≤ f t0 := ciSup_le fun t => hmax' t.1 t.2
  have hIge : f t0 ≤ (⨆ t : I, f t.1) := le_ciSup hbddI ⟨t0, ht0⟩
  have hIeq : (⨆ t : I, f t.1) = f t0 := le_antisymm hIle hIge
  have hbddQ : BddAbove (Set.range fun q : Q => f (q : ℝ)) :=
    ⟨f t0, by rintro _ ⟨q, rfl⟩; exact hmax' (q : ℝ) q.2⟩
  have hQle : (⨆ q : Q, f (q : ℝ)) ≤ f t0 := ciSup_le fun q => hmax' (q : ℝ) q.2
  have hQge : f t0 ≤ (⨆ q : Q, f (q : ℝ)) := by
    by_contra hnot
    set y : ℝ := ⨆ q : Q, f (q : ℝ) with hydef
    have hylt : y < f t0 := lt_of_not_ge hnot
    have hev : ∀ᶠ x in 𝓝[Icc (0 : ℝ) T] t0, y < f x :=
      (hf t0 ht0) (Ioi_mem_nhds hylt)
    have hmem : {x : ℝ | y < f x} ∈ 𝓝[Icc (0 : ℝ) T] t0 := hev
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδpos, hδsub⟩ := hmem
    have hqexists : ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) T ∧ dist (q : ℝ) t0 < δ := by
      rcases eq_or_lt_of_le ht0.1 with hzero | hpos
      · refine ⟨0, ?_, ?_⟩
        · exact ⟨by norm_num, by simpa using hT.le⟩
        · rw [Real.dist_eq, ← hzero]; simp [hδpos]
      · let a : ℝ := max 0 (t0 - δ / 2)
        let b : ℝ := min T (t0 + δ / 2)
        have hab : a < b := by
          rcases lt_or_eq_of_le ht0.2 with hltT | heqT
          · have hbgt : t0 < b := lt_min hltT (by linarith)
            have hale : a ≤ t0 := max_le ht0.1 (by linarith)
            exact lt_of_le_of_lt hale hbgt
          · have hbT : b = T := min_eq_left (by linarith)
            have haT : a < T := by
              dsimp [a]
              rw [heqT]
              rcases le_or_gt (T - δ / 2) 0 with hle | hgt
              · rw [max_eq_left hle]; exact lt_of_lt_of_le hpos ht0.2
              · rw [max_eq_right hgt.le]; linarith
            rw [hbT]; exact haT
        obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
        refine ⟨q, ?_, ?_⟩
        · constructor
          · exact le_trans (le_max_left _ _) hqa.le
          · exact le_trans hqb.le (min_le_left _ _)
        · rw [Real.dist_eq]
          have hqa' : t0 - δ / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqa
          have hqb' : (q : ℝ) < t0 + δ / 2 := lt_of_lt_of_le hqb (min_le_right _ _)
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨q, hqIcc, hqdist⟩ := hqexists
    have hmemq : (q : ℝ) ∈ Metric.ball t0 δ ∩ Icc (0 : ℝ) T :=
      ⟨by simpa [Metric.mem_ball, dist_comm] using hqdist, hqIcc⟩
    have hyq : y < f (q : ℝ) := by
      have := hδsub hmemq
      simpa [Set.mem_Ioi] using this
    have hle : f (q : ℝ) ≤ y := le_ciSup hbddQ ⟨q, hqIcc⟩
    exact absurd hle (not_le.mpr hyq)
  have hQeq : (⨆ q : Q, f (q : ℝ)) = f t0 := le_antisymm hQle hQge
  rw [hIeq, hQeq]

end VPFPChaos.Tracking.F1
