module

public import VPFPChaos.Tracking.F1.Canonical
public import VPFPChaos.Tracking.F1.EnergyAe

/-!
# Block F1: almost-everywhere measurability of the energy supremum

For any almost-everywhere solution of `trkF1_IsSolN`, the supremum
`⨆ t ∈ [0,T], trkF1_energy N (Z ω) t` is a.e. measurable.  For `ν > 0` this uses
the canonical measurable representative `trkF1_Zcan` and rational-time reduction;
for `ν = 0` it uses conservation of energy and the initial configuration.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `ENNReal.ofReal` commutes with a bounded nonempty supremum of nonnegative reals. -/
lemma trkF1_ofReal_iSup_eq {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfbd : BddAbove (Set.range f)) :
    (⨆ i, ENNReal.ofReal (f i)) = ENNReal.ofReal (⨆ i, f i) := by
  have hle : (⨆ i, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal (⨆ i, f i) :=
    ciSup_le fun i => ENNReal.ofReal_le_ofReal (le_ciSup hfbd i)
  refine le_antisymm hle ?_
  have hne : (⨆ i, ENNReal.ofReal (f i)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hne]
  refine ciSup_le fun i => ?_
  have hbd : BddAbove (Set.range fun j => ENNReal.ofReal (f j)) :=
    ⟨ENNReal.ofReal (⨆ j, f j), by
      rintro _ ⟨j, rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_ciSup hfbd j)⟩
  have h1 : ENNReal.ofReal (f i) ≤ ⨆ j, ENNReal.ofReal (f j) := le_ciSup hbd i
  have h2 := ENNReal.toReal_mono hne h1
  rwa [ENNReal.toReal_ofReal (hf0 i)] at h2

/-- A.e. measurability of the energy supremum for positive diffusivity. -/
lemma trkF1_energy_sup_aemeasurable_pos {N n : ℕ} {T : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)] (hW : IsWienerMeasure W)
    {ν : ℝ} (hN : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    AEMeasurable (fun ω : Config n × Noise n =>
        ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) (sampleLaw n fIn W) := by
  classical
  let μ : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let I : Interaction := trkF1_scaledI N n hN hn ν hν
  let Tnn : ℝ≥0 := ⟨T, hT.le⟩
  let qIdx := {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T}
  haveI : Nonempty qIdx := ⟨⟨0, by simp [hT.le]⟩⟩
  let timeOf (q : qIdx) : Icc (0 : ℝ) (Tnn : ℝ) :=
    ⟨(q.1 : ℝ), q.2.1, q.2.2⟩
  let Gcan : qIdx → Config n × Noise n → ℝ≥0∞ := fun q ω =>
    ENNReal.ofReal (trkF1_energyReal N (trkF1_Zcan I Tnn ω (timeOf q)))
  have hGcan_meas : ∀ q : qIdx, AEMeasurable (Gcan q) P := by
    intro q
    have hslice : AEMeasurable (fun ω : Config n × Noise n =>
        trkF1_Zcan I Tnn ω (timeOf q)) P := by
      have h := trkF1_Zcan_aemeasurable (I := I) (Tnn := Tnn) μ W hW (timeOf q)
      simpa [P, μ, sampleLaw] using h
    have hreal : AEMeasurable (fun ω : Config n × Noise n =>
        trkF1_energyReal N (trkF1_Zcan I Tnn ω (timeOf q))) P :=
      (trkF1_energyReal_measurable N).comp_aemeasurable hslice
    exact ENNReal.measurable_ofReal.comp_aemeasurable hreal
  have hcand : AEMeasurable (fun ω : Config n × Noise n => ⨆ q : qIdx, Gcan q ω) P :=
    AEMeasurable.iSup hGcan_meas
  have hgood : ∀ᵐ ω ∂P, trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) ∧
      ∀ i : Fin n, noiseAt (ω.2 i) 0 = 0 := by
    refine hZ.and ?_
    exact trkF1_ae_noise_zero fIn W hW n
  have heq : (fun ω : Config n × Noise n =>
        ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) =ᵐ[P]
      fun ω : Config n × Noise n => ⨆ q : qIdx, Gcan q ω := by
    filter_upwards [hgood] with ω hgoodw
    rcases hgoodw with ⟨hsolw, hw0w⟩
    let F : ℝ → ℝ := fun t => trkF1_energyReal N (Z ω t)
    have hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin n, i ≠ j →
        (Z ω t i).1 - (Z ω t j).1 ≠ 0 := fun t ht i j hij =>
      sub_ne_zero.mpr (hsolw.noCollision t ht i j hij)
    have hcont : ContinuousOn F (Icc (0 : ℝ) T) :=
      trkF1_energyReal_continuousOn_path hsolw.continuousOn hsep
    obtain ⟨t0, ht0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
      ⟨0, by simp [hT.le]⟩ hcont
    have hbd_sub : BddAbove (Set.range fun x : {t : ℝ // t ∈ Icc (0 : ℝ) T} => F x.1) := by
      refine ⟨F t0, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (isMaxOn_iff.mp hmax) x.1 x.2
    have hbd_rat : BddAbove (Set.range fun q : qIdx => F (q.1 : ℝ)) := by
      refine ⟨F t0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact (isMaxOn_iff.mp hmax) (q.1 : ℝ) q.2
    have hEq_all : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
        trkF1_energy N (Z ω) t = ENNReal.ofReal (F t) := by
      intro t ht
      have hsep_t : ∀ i j : Fin n, i ≠ j → ‖(Z ω t i).1 - (Z ω t j).1‖ ≠ 0 :=
        fun i j hij => norm_ne_zero_iff.mpr (hsep t ht i j hij)
      exact trkF1_energy_eq_ofReal N hN (Z := Z ω) (t := t) hsep_t
    haveI : Nonempty {t : ℝ // t ∈ Icc (0 : ℝ) T} := ⟨⟨0, by simp [hT.le]⟩⟩
    have hsup_sub : (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) =
        ⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, ENNReal.ofReal (F x.1) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun t ht => ?_
        rw [hEq_all t ht]
        exact le_iSup (fun x : {t : ℝ // t ∈ Icc (0 : ℝ) T} =>
          ENNReal.ofReal (F x.1)) ⟨t, ht⟩
      · refine iSup_le fun x => ?_
        rw [← hEq_all x.1 x.2]
        exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => trkF1_energy N (Z ω) t) x.1 x.2
    have hof1 : (⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, ENNReal.ofReal (F x.1)) =
        ENNReal.ofReal (⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, F x.1) :=
      trkF1_ofReal_iSup_eq (fun x => trkF1_energyReal_nonneg N (Z ω x.1)) hbd_sub
    have hrat_real : (⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, F x.1) =
        ⨆ q : qIdx, F (q.1 : ℝ) := by
      simpa [F] using trkF1_iSup_Icc_eq_iSup_rat hT hcont
    have hof2 : (⨆ q : qIdx, ENNReal.ofReal (F (q.1 : ℝ))) =
        ENNReal.ofReal (⨆ q : qIdx, F (q.1 : ℝ)) :=
      trkF1_ofReal_iSup_eq (fun q => trkF1_energyReal_nonneg N (Z ω (q.1 : ℝ))) hbd_rat
    have hcand_eq : (⨆ q : qIdx, Gcan q ω) =
        ⨆ q : qIdx, ENNReal.ofReal (F (q.1 : ℝ)) := by
      refine iSup_congr fun q => ?_
      dsimp [Gcan, F]
      have hcan := trkF1_Zcan_eq_of_isSolN (Tnn := Tnn) hN hn hν
        hsolw hw0w (q.1 : ℝ) q.2
      have hcan' : Z ω (q.1 : ℝ) = trkF1_Zcan I Tnn ω (timeOf q) := by
        simpa [I, timeOf] using hcan
      rw [← hcan']
    calc (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t)
        = ⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, ENNReal.ofReal (F x.1) := hsup_sub
      _ = ENNReal.ofReal (⨆ x : {t : ℝ // t ∈ Icc (0 : ℝ) T}, F x.1) := hof1
      _ = ENNReal.ofReal (⨆ q : qIdx, F (q.1 : ℝ)) := by rw [hrat_real]
      _ = (⨆ q : qIdx, ENNReal.ofReal (F (q.1 : ℝ))) := hof2.symm
      _ = (⨆ q : qIdx, Gcan q ω) := hcand_eq.symm
  have hfinal := hcand.congr heq.symm
  simpa [P] using hfinal

/-- A.e. measurability of the energy supremum at zero diffusivity. -/
lemma trkF1_energy_sup_aemeasurable_zero {N n : ℕ} {T : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n}
    (hN : 0 < N) (hn : 0 < n)
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N 0 T ω.1 ω.2 (Z ω)) :
    AEMeasurable (fun ω : Config n × Noise n =>
        ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) (sampleLaw n fIn W) := by
  classical
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  have hmeas_init : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkF1_energyReal N ω.1)) P := by
    have h1 : AEMeasurable (fun ω : Config n × Noise n => ω.1) P :=
      measurable_fst.aemeasurable
    have h2 : AEMeasurable (fun ω : Config n × Noise n =>
        trkF1_energyReal N ω.1) P :=
      (trkF1_energyReal_measurable N).comp_aemeasurable h1
    exact ENNReal.measurable_ofReal.comp_aemeasurable h2
  have heq : (fun ω : Config n × Noise n =>
        ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) =ᵐ[P]
      fun ω : Config n × Noise n => ENNReal.ofReal (trkF1_energyReal N ω.1) := by
    filter_upwards [hZ] with ω hsolw
    have hZ0 : Z ω 0 = ω.1 := by
      funext i
      have hp0 := hsolw.position 0 ⟨le_rfl, hT.le⟩ i
      have hv0 := hsolw.velocity 0 ⟨le_rfl, hT.le⟩ i
      simp only [intervalIntegral.integral_same, add_zero] at hp0 hv0
      norm_num at hv0
      exact Prod.ext hp0 hv0
    have hconst : ∀ t ∈ Icc (0 : ℝ) T,
        trkF1_energyReal N (Z ω t) = trkF1_energyReal N ω.1 := by
      intro t ht
      rw [trkF1_nuZeroEnergy hN hn hT.le hsolw t ht, hZ0]
    have hSupEq : (⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) =
        ENNReal.ofReal (trkF1_energyReal N ω.1) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun t ht => ?_
        have hsep_t : ∀ i j : Fin n, i ≠ j → ‖(Z ω t i).1 - (Z ω t j).1‖ ≠ 0 :=
          fun i j hij => norm_ne_zero_iff.mpr
            (sub_ne_zero.mpr (hsolw.noCollision t ht i j hij))
        rw [trkF1_energy_eq_ofReal N hN (Z := Z ω) (t := t) hsep_t, hconst t ht]
      · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
        have hsep0 : ∀ i j : Fin n, i ≠ j → ‖(Z ω 0 i).1 - (Z ω 0 j).1‖ ≠ 0 :=
          fun i j hij => norm_ne_zero_iff.mpr
            (sub_ne_zero.mpr (hsolw.noCollision 0 h0 i j hij))
        rw [← hZ0]
        rw [← trkF1_energy_eq_ofReal N hN (Z := Z ω) (t := 0) hsep0]
        exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) => trkF1_energy N (Z ω) t) 0 h0
    simpa using hSupEq
  have hfinal := hmeas_init.congr heq.symm
  simpa [P] using hfinal

/-- A.e. measurability of the energy supremum for any nonnegative diffusivity. -/
lemma trkF1_energy_sup_aemeasurable {N n : ℕ} {T : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)] (hW : IsWienerMeasure W)
    {ν : ℝ} (hν0 : 0 ≤ ν) (hN : 0 < N) (hn : 0 < n)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) :
    AEMeasurable (fun ω : Config n × Noise n =>
        ⨆ t ∈ Icc (0 : ℝ) T, trkF1_energy N (Z ω) t) (sampleLaw n fIn W) := by
  rcases eq_or_lt_of_le hν0 with hν | hν
  · subst hν
    exact trkF1_energy_sup_aemeasurable_zero hT hN hn hZ
  · exact trkF1_energy_sup_aemeasurable_pos hT hW hN hn hν hZ

end VPFPChaos.Tracking.F1
