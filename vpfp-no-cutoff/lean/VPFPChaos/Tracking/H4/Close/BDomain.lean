module

public import VPFPChaos.Tracking.H4.Close.BDom

/-!
# Density identity and the domination bound for the H4 weighted marginals

`trkH4b_density_id`: `∫ wt_l G(Z_{1..l}) dP = ∫ G hdens_l dz` when the level-`l` marginal is
dominated by `D · vol` and the slices and the weight are a.e. measurable.

`trkH4b_domination`: the lintegral of `wt_k · 1_A(Z_{1..k}) · F(Z_{1..k}, Z_{k+1..k+j})` is at
most `e^{jL}` times the integral of `F` against `hdens_{k+j}` over `A × (Fin j → Phase)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The density `hdens_l` is measurable. -/
theorem trkH4b_hdens_measurable (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n l : ℕ} (hl : l ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    Measurable (fun z : Fin l → Phase =>
      ENNReal.ofReal (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)) :=
  ENNReal.measurable_ofReal.comp
    (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))

/-- Density identity: the weighted marginal of `Z_{1..l}` has density `hdens_l`. -/
theorem trkH4b_density_id (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n l : ℕ} (hl : l ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)] {D : ℝ≥0∞}
    (hle : trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
      ≤ D • (volume : Measure (Fin l → Phase)))
    (hZm : ∀ i : Fin l, AEMeasurable (fun ω => Z ω s (Fin.castLE hl i)) (sampleLaw n fIn W))
    (hWm : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E l hl α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (G : (Fin l → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E l hl α u Gfun mfun Z t s ω)
        * G (fun i : Fin l => Z ω s (Fin.castLE hl i)) ∂(sampleLaw n fIn W)
      = ∫⁻ z, G z * ENNReal.ofReal
          (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
          ∂(volume : Measure (Fin l → Phase)) := by
  have hrep := trkH4b_rep (trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) hle
  have hzl : AEMeasurable (fun ω (i : Fin l) => Z ω s (Fin.castLE hl i)) (sampleLaw n fIn W) :=
    aemeasurable_pi_lambda hZm
  have hGz : AEMeasurable (fun ω => G (fun i : Fin l => Z ω s (Fin.castLE hl i)))
      (sampleLaw n fIn W) := hG.comp_aemeasurable hzl
  have hdm := trkH4b_hdens_measurable φ m N b M0 T E hl α u Gfun mfun fIn W Z t s
  calc ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E l hl α u Gfun mfun Z t s ω)
        * G (fun i : Fin l => Z ω s (Fin.castLE hl i)) ∂(sampleLaw n fIn W)
      = ∫⁻ ω, G (fun i : Fin l => Z ω s (Fin.castLE hl i))
          ∂((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
            (trkH4_weight φ m N b M0 T E l hl α u Gfun mfun Z t s ω))) := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hWm hGz]
        rfl
    _ = ∫⁻ z, G z ∂(trkH4_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) := by
        unfold trkH4_hk
        exact (lintegral_map' hG.aemeasurable
          (hzl.mono_ac (withDensity_absolutelyContinuous _ _))).symm
    _ = ∫⁻ z, G z ∂((volume : Measure (Fin l → Phase)).withDensity
          (fun z => ENNReal.ofReal (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z))) :=
        congrArg (fun μ' => ∫⁻ z, G z ∂μ') hrep
    _ = ∫⁻ z, ENNReal.ofReal (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
          * G z ∂(volume : Measure (Fin l → Phase)) :=
        lintegral_withDensity_eq_lintegral_mul₀ hdm.aemeasurable hG.aemeasurable
    _ = ∫⁻ z, G z * ENNReal.ofReal
          (trkH4_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)
          ∂(volume : Measure (Fin l → Phase)) :=
        lintegral_congr fun z => mul_comm _ _

/-- Domination: the tilted cut-off marginal at level `k` is bounded by `e^{jL}` times the
integral of `F` against the density of the level-`(k+j)` marginal over `A × (Fin j → Phase)`. -/
theorem trkH4b_domination (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k j : ℕ} (hkn : k ≤ n) (hkj : k + j ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ)
    (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {L : ℝ}
    (hL : ∀ z : Phase, |α * (u s z - mfun t)| ≤ L)
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s)] {D : ℝ≥0∞}
    (hle : trkH4_hk φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
      ≤ D • (volume : Measure (Fin (k + j) → Phase)))
    (hZm : ∀ i : Fin (k + j), AEMeasurable (fun ω => Z ω s (Fin.castLE hkj i))
      (sampleLaw n fIn W))
    (hWm : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    {A : Set (Fin k → Phase)} (hA : MeasurableSet A)
    (F : (Fin k → Phase) × (Fin j → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
        * A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
        * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
            (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i))))
        ∂(sampleLaw n fIn W)
      ≤ ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * ∫⁻ z in A,
          (∫⁻ y, F (z, y) * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
              fIn W Z t s (Fin.append z y)) ∂(volume : Measure (Fin j → Phase)))
          ∂(volume : Measure (Fin k → Phase)) := by
  have : SigmaFinite (volume : Measure Phase) := inferInstance
  have : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure (Fin j → Phase)) := by
    rw [volume_pi]; infer_instance
  let G0 : (Fin (k + j) → Phase) → ℝ≥0∞ := fun x =>
    A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => x (Fin.castAdd j i)) *
      F ((fun i : Fin k => x (Fin.castAdd j i)), (fun i : Fin j => x (Fin.natAdd k i)))
  have hG0 : Measurable G0 := by
    have h1 : Measurable (fun x : Fin (k + j) → Phase => (fun i : Fin k => x (Fin.castAdd j i))) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    have h2 : Measurable (fun x : Fin (k + j) → Phase => (fun i : Fin j => x (Fin.natAdd k i))) :=
      Measurable.of_eval fun i => measurable_pi_apply _
    have hind : Measurable (fun y : Fin k → Phase => A.indicator (fun _ => (1 : ℝ≥0∞)) y) :=
      measurable_const.indicator hA
    exact (hind.comp h1).mul (hF.comp (h1.prodMk h2))
  have hdm := trkH4b_hdens_measurable φ m N b M0 T E hkj α u Gfun mfun fIn W Z t s
  have hmeas : Measurable (fun z : Fin (k + j) → Phase => G0 z * ENNReal.ofReal
      (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s z)) :=
    hG0.mul hdm
  have hG0app : ∀ p : (Fin k → Phase) × (Fin j → Phase),
      G0 (Fin.append p.1 p.2) = A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * F p := by
    intro p
    have e1 : (fun i : Fin k => Fin.append p.1 p.2 (Fin.castAdd j i)) = p.1 :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (fun i : Fin j => Fin.append p.1 p.2 (Fin.natAdd k i)) = p.2 :=
      funext fun i => Fin.append_right _ _ i
    simp only [G0]
    rw [e1, e2]
  have hmeasProd : Measurable (fun p : (Fin k → Phase) × (Fin j → Phase) =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * F p * ENNReal.ofReal
        (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
          (Fin.append p.1 p.2))) :=
    (((measurable_const.indicator hA).comp measurable_fst).mul hF).mul
      (hdm.comp (trkH4b_append_measurable k j))
  have hpt : ∀ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
        * A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
        * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
            (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i))))
      ≤ ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * (ENNReal.ofReal
          (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω)
          * G0 (fun i : Fin (k + j) => Z ω s (Fin.castLE hkj i))) := by
    intro ω
    have hw := trkH4b_weight_le_iter φ m N b M0 T E α u Gfun mfun (Z := Z) hL ω j k hkn hkj
    have hw' : ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
        ≤ ENNReal.ofReal (Real.exp ((j : ℝ) * L))
          * ENNReal.ofReal (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hw
    have hG : G0 (fun i : Fin (k + j) => Z ω s (Fin.castLE hkj i))
        = A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
          * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
            (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i)))) := rfl
    rw [hG]
    calc _ = ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * (A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
            * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
              (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i))))) := mul_assoc _ _ _
      _ ≤ (ENNReal.ofReal (Real.exp ((j : ℝ) * L))
            * ENNReal.ofReal (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω))
          * (A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
            * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
              (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i))))) :=
          mul_le_mul_of_nonneg_right hw' (zero_le)
      _ = ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * (ENNReal.ofReal
            (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω)
            * (A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i : Fin k => Z ω s (Fin.castLE hkn i))
              * F ((fun i : Fin k => Z ω s (Fin.castLE hkn i)),
                (fun i : Fin j => Z ω s (Fin.castLE hkj (Fin.natAdd k i)))))) := by
          rw [mul_assoc]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * (ENNReal.ofReal
          (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω)
          * G0 (fun i : Fin (k + j) => Z ω s (Fin.castLE hkj i))) ∂(sampleLaw n fIn W) :=
        lintegral_mono fun ω => hpt ω
    _ = ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * ∫⁻ ω, ENNReal.ofReal
          (trkH4_weight φ m N b M0 T E (k + j) hkj α u Gfun mfun Z t s ω)
          * G0 (fun i : Fin (k + j) => Z ω s (Fin.castLE hkj i)) ∂(sampleLaw n fIn W) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * ∫⁻ z, G0 z * ENNReal.ofReal
          (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s z)
          ∂(volume : Measure (Fin (k + j) → Phase)) := by
        rw [trkH4b_density_id φ m N b M0 T E hkj α u Gfun mfun (D := D) hle hZm hWm G0 hG0]
    _ = ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * ∫⁻ p, A.indicator (fun _ => (1 : ℝ≥0∞)) p.1
          * F p * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun fIn W Z t s
            (Fin.append p.1 p.2))
          ∂((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin j → Phase))) := by
        congr 1
        rw [← (trkH4b_measurePreserving_append k j).lintegral_comp hmeas]
        exact lintegral_congr fun p => by rw [hG0app p]
    _ = ENNReal.ofReal (Real.exp ((j : ℝ) * L)) * ∫⁻ z in A,
          (∫⁻ y, F (z, y) * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
              fIn W Z t s (Fin.append z y)) ∂(volume : Measure (Fin j → Phase)))
          ∂(volume : Measure (Fin k → Phase)) := by
        congr 1
        rw [lintegral_prod _ hmeasProd.aemeasurable, ← lintegral_indicator hA]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ A
        · simp [hz]
        · simp [hz]

end VPFPChaos.Tracking.H4.Close
