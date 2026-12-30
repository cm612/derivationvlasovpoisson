module

public import RieszChaos.ProofsB.E3Grad.SG4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma dyadRadius_gt_of_lt_cutoff {d : ℝ} (hd : 0 < d) {j : ℕ}
    (hj : j < dyadCutoffIndex d hd) : d < dyadRadius j := by
  have hnot : ¬ dyadRadius j ≤ d := by
    intro hle
    have hfind : dyadCutoffIndex d hd = Nat.find (exists_dyad_le hd) := rfl
    rw [hfind] at hj
    exact Nat.find_min (exists_dyad_le hd) hj hle
  exact lt_of_not_ge hnot

lemma aemeasurable_finset_sum {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) {g : ι → X → ℝ}
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    AEMeasurable (fun x => ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (aemeasurable_const (μ := μ) (b := (0 : ℝ)))
  | insert a s ha ih =>
      have ha_meas : AEMeasurable (g a) μ := hg a (Finset.mem_insert_self a s)
      have hs_meas : AEMeasurable (fun x => ∑ i ∈ s, g i x) μ :=
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      have hadd := ha_meas.add hs_meas
      have hfun : (g a + fun x => ∑ i ∈ s, g i x) =
          fun x => ∑ i ∈ insert a s, g i x := by
        funext x
        simp [Finset.sum_insert ha]
      rwa [hfun] at hadd

set_option maxHeartbeats 790000 in
lemma lintegral_sq_const_add_finset_sum_le
    {ρ : Measure (Phase × Phase)} [IsProbabilityMeasure ρ]
    (C : ℝ) (hC0 : 0 ≤ C) (g : ℕ → Phase × Phase → ℝ) (J : ℕ)
    (hg0 : ∀ j, ∀ p, 0 ≤ g j p)
    (hgm : ∀ j, AEMeasurable (g j) ρ)
    (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    (hgB : ∀ j < J,
      (∫⁻ p : Phase × Phase, ENNReal.ofReal ((g j p) ^ 2) ∂ρ) ≤
        ENNReal.ofReal (B j ^ 2)) :
    (∫⁻ p : Phase × Phase,
        ENNReal.ofReal ((C + ∑ j ∈ Finset.range J, g j p) ^ 2) ∂ρ) ≤
      ENNReal.ofReal ((C + ∑ j ∈ Finset.range J, B j) ^ 2) := by
  classical
  induction J with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have hconst : (∫⁻ p : Phase × Phase,
          ENNReal.ofReal (C ^ 2) ∂ρ) = ENNReal.ofReal (C ^ 2) := by
        rw [lintegral_const]
        have hρ : ρ Set.univ = 1 := by simp [IsProbabilityMeasure.measure_univ]
        rw [hρ, mul_one]
      rw [hconst]
  | succ J ih =>
      have hgprev_nonneg : ∀ p : Phase × Phase,
          0 ≤ C + ∑ j ∈ Finset.range J, g j p := by
        intro p
        have hsum : 0 ≤ ∑ j ∈ Finset.range J, g j p :=
          Finset.sum_nonneg (fun j _ => hg0 j p)
        linarith
      have hgprev_meas : AEMeasurable (fun p : Phase × Phase =>
          C + ∑ j ∈ Finset.range J, g j p) ρ := by
        have hsum := aemeasurable_finset_sum (μ := ρ) (Finset.range J)
          (g := g) (fun j _ => hgm j)
        exact aemeasurable_const.add hsum
      have hJ_meas : AEMeasurable (g J) ρ := hgm J
      have hprev_bound : (∫⁻ p : Phase × Phase,
          ENNReal.ofReal ((C + ∑ j ∈ Finset.range J, g j p) ^ 2) ∂ρ) ≤
          ENNReal.ofReal ((C + ∑ j ∈ Finset.range J, B j) ^ 2) :=
        ih (fun j hj => hgB j (Nat.lt_succ_of_lt hj))
      have hA0 : 0 ≤ C + ∑ j ∈ Finset.range J, B j := by
        have hsum : 0 ≤ ∑ j ∈ Finset.range J, B j :=
          Finset.sum_nonneg (fun j _ => hB0 j)
        linarith
      have hJbound : (∫⁻ p : Phase × Phase,
          ENNReal.ofReal ((g J p) ^ 2) ∂ρ) ≤ ENNReal.ofReal (B J ^ 2) :=
        hgB J (Nat.lt_succ_self J)
      have hadd := lintegral_add_sq_le (μ := ρ)
        (f := fun p : Phase × Phase => C + ∑ j ∈ Finset.range J, g j p)
        (g := g J)
        hgprev_nonneg (fun p => hg0 J p) hgprev_meas hJ_meas hA0 (hB0 J)
        hprev_bound hJbound
      simpa [Finset.sum_range_succ, add_assoc] using hadd

set_option maxHeartbeats 790000 in
lemma rawGradTimeIntegral_le_sum_shells (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1),
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 → ∀ p : Phase × Phase,
        (∫ v in a0..b0, rawGradKernel χ d f Φ v p.1 p.2) ≤
          Cf * (b0 - a0) +
            ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
              ∫ v in a0..b0, rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2 := by
  obtain ⟨Cf, hCf0, hfar⟩ := rawGradKernel_le_far_add_shells hb hΦ
  refine ⟨Cf, hCf0, fun d hd0 hd1 a0 b0 ha0 hbT hab p => ?_⟩
  have hsub : Set.Icc a0 b0 ⊆ softTimeInterval T0 := fun v hv =>
    ⟨le_trans ha0 hv.1, le_trans hv.2 hbT⟩
  have hpoint : ∀ v ∈ Set.Icc a0 b0,
      rawGradKernel χ d f Φ v p.1 p.2 ≤
        Cf + ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
          rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2 := by
    intro v hv
    have hvS : v ∈ softTimeInterval T0 := hsub hv
    have hle := hfar d hd0 hd1 v hvS p.1 p.2
    have hind : Set.indicator {q : Phase × Phase | 1 < relDistance Φ v q}
        (1 : Phase × Phase → ℝ) p ≤ 1 := by
      by_cases hp : p ∈ {q : Phase × Phase | 1 < relDistance Φ v q}
      · rw [Set.indicator_of_mem hp]; simp
      · rw [Set.indicator_of_notMem hp]; norm_num
    have hfar_le : Cf * Set.indicator {q : Phase × Phase | 1 < relDistance Φ v q}
        (1 : Phase × Phase → ℝ) p ≤ Cf := by
      calc Cf * Set.indicator {q : Phase × Phase | 1 < relDistance Φ v q}
            (1 : Phase × Phase → ℝ) p
          ≤ Cf * 1 := mul_le_mul_of_nonneg_left hind hCf0
        _ = Cf := mul_one Cf
    exact hle.trans (add_le_add hfar_le (le_refl _))
  have hrawInt : IntervalIntegrable
      (fun v => rawGradKernel χ d f Φ v p.1 p.2) volume a0 b0 :=
    rawGradKernel_intervalIntegrable hb hΦ hd0 hd1 ha0 hbT hab p.1 p.2
  have hshellInt : ∀ j ∈ Finset.range (dyadCutoffIndex d hd0),
      IntervalIntegrable
        (fun v => rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2) volume a0 b0 := by
    intro j hj
    have hjJ : j < dyadCutoffIndex d hd0 := Finset.mem_range.mp hj
    have hdlt : d < dyadRadius j := dyadRadius_gt_of_lt_cutoff hd0 hjJ
    exact rawGradShell_intervalIntegrable hb hΦ hd0 hd1
      (dyadRadius_pos j) (le_of_lt hdlt) (dyadRadius_le_one j)
      ha0 hbT hab p.1 p.2
  have hsumInt : IntervalIntegrable
      (fun v => ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
        rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2) volume a0 b0 := by
    have h := IntervalIntegrable.sum (Finset.range (dyadCutoffIndex d hd0)) hshellInt
    convert h using 1
    funext v
    simp [Finset.sum_apply]
  have hrhsInt : IntervalIntegrable
      (fun v => Cf + ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
        rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2) volume a0 b0 :=
    intervalIntegrable_const.add hsumInt
  have hmono := intervalIntegral.integral_mono_on hab hrawInt hrhsInt hpoint
  have hrhsEq : (∫ v in a0..b0, (Cf + ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
        rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2)) =
      Cf * (b0 - a0) + ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
        ∫ v in a0..b0, rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2 := by
    have hsum_eq : (∫ v in a0..b0, ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
        rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2) =
        ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
          ∫ v in a0..b0, rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2 := by
      have h := intervalIntegral.integral_finsetSum
        (a := a0) (b := b0) (μ := volume)
        (f := fun j v => rawGradShell χ d f Φ (dyadRadius j) v p.1 p.2) hshellInt
      simpa [Finset.sum_apply] using h
    rw [intervalIntegral.integral_add intervalIntegrable_const hsumInt,
      intervalIntegral.integral_const, hsum_eq]
    simp only [smul_eq_mul]
    ring
  rwa [hrhsEq] at hmono
