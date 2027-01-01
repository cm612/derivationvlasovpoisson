module

public import VPFPChaos.Tracking.A4.FlowAdapter
public import VPFPChaos.Tracking.S2.VolumePreserve
public import VPFPChaos.Tracking.S2.SpatialDensityMain

/-!
# A4 support: spatial images of the A4 weights under the reference flow

The `eq:back` proof uses (TeX L244) that for fixed noise the spatial image of
`⟨v⟩² w`, with `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}`, has a bounded density and finite mass.
Here we transport the completed S2 density theorem to the path-valued A4 flow via the
endpoint adapter `trkA4_end`.  The S2 hypotheses are kept exact: the field is assumed
`C¹` in space on `[0,T]` (which is the regularity used in the paper's mollification
remark) and measurable in time.  We also record the change-of-variables formula for
nonnegative measurable functions of the spatial endpoint and the explicit density.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S2

/-- The A4 weight is the S2 weight with `κ = lam`. -/
lemma trkA4_w_eq_trkS2_weight (m lam : ℝ) : trkA4_w m lam = trkS2_weight m lam := rfl

/-- The time-measurability hypothesis of S2 follows from joint measurability of the field. -/
lemma trkA4_time_measurable {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2)) :
    ∀ x : Pos, Measurable (fun t : ℝ => E t x) := by
  intro x
  have hpair : Measurable (fun t : ℝ => (t, x)) := measurable_id.prodMk measurable_const
  simpa [Function.comp_def] using hE_meas.comp hpair

/-- Under the A4 flow and the exact S2 spatial `C¹` hypothesis on `E`, the spatial
image of `(1+|v|²) w` has the S2 bounded density and finite mass uniformly in the noise
path and `s ≤ t`. -/
theorem trkA4_weight_densityMass
    {T C₀ m κ lam ν : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    trkS2_densityMass
      (trkS2_spatialImage (trkA4_end Φ) p s t
        (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z))
      (trkS2_weightDensityConst T C₀ m lam) := by
  have hTle : 0 ≤ T := hT.le
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hTle hE_meas hE_bdd hE_lip
  have hΦS2 : trkS2FlowEq ν E T (trkA4_end Φ) := trkA4_flowToS2FlowEq hΦ
  have hcont : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Continuous (trkA4_end Φ p s t) := by
    intro p s t hs hst htT
    exact trkA4_end_continuous hTle hν0 hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hvol : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (trkA4_end Φ p s t) volume = volume := by
    intro p s t hs hst htT
    exact trkS2_flowEq_volumePreserving_of_contDiff hTle hν0 hEdata hE_cd hΦS2 p hs hst htT
  have h := trkS2_weight_densityMass hT hm hκ hlam hν0 hν1
    hE_bdd hE_lip hE_cd (trkA4_time_measurable hE_meas) hΦS2 hcont hvol p hs hst htT
  simpa [trkA4_w_eq_trkS2_weight] using h

/-- The spatial image of an initial density dominated by `C₀ ⟨x⟩^{-m} e^{-κ|v|²}`
under the A4 reference flow has the S2 bounded density and finite mass. -/
theorem trkA4_fIn_densityMass
    {T C₀ m κ ν : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    {fIn : Phase → ℝ} (hfInm : Measurable fIn)
    (hfInnn : ∀ z : Phase, 0 ≤ fIn z)
    (hfInb : ∀ z : Phase, fIn z ≤ C₀ * trkA4_w m κ z)
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    trkS2_densityMass
      (trkS2_spatialImage (trkA4_end Φ) p s t fIn)
      (trkS2_fInDensityConst T C₀ m κ) := by
  have hTle : 0 ≤ T := hT.le
  have hEdata : trkS2_FieldData T C₀ E :=
    trkA4_fieldData hTle hE_meas hE_bdd hE_lip
  have hΦS2 : trkS2FlowEq ν E T (trkA4_end Φ) := trkA4_flowToS2FlowEq hΦ
  have hcont : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Continuous (trkA4_end Φ p s t) := by
    intro p s t hs hst htT
    exact trkA4_end_continuous hTle hν0 hE_meas hE_bdd hE_lip hΦ p hs hst htT
  have hvol : ∀ (p : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      Measure.map (trkA4_end Φ p s t) volume = volume := by
    intro p s t hs hst htT
    exact trkS2_flowEq_volumePreserving_of_contDiff hTle hν0 hEdata hE_cd hΦS2 p hs hst htT
  have h := trkS2_fIn_densityMass hT hm hκ hν0 hν1
    hE_bdd hE_lip hE_cd (trkA4_time_measurable hE_meas) hfInm hfInnn
    (by simpa [trkA4_w_eq_trkS2_weight] using hfInb) hΦS2 hcont hvol p hs hst htT
  simpa using h

/-- Explicit density form of `trkA4_weight_densityMass`: there is a measurable `ρ` with
`0 ≤ ρ ≤ C` whose Lebesgue density is the spatial image of the weighted A4 weight. -/
theorem trkA4_weight_density
    {T C₀ m κ lam ν : ℝ}
    (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) (hlam : 0 < lam)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (hE_cd : ∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E t x))
    {W : Measure C(ℝ≥0, Pos)}
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    (hΦ : trkA4_Flow ν T E W Φ)
    (p : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    ∃ ρ : Pos → ℝ, Measurable ρ ∧
      (∀ x : Pos, 0 ≤ ρ x ∧ ρ x ≤ trkS2_weightDensityConst T C₀ m lam) ∧
      trkS2_spatialImage (trkA4_end Φ) p s t
          (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)
        = volume.withDensity (fun x : Pos => ENNReal.ofReal (ρ x)) ∧
      trkS2_spatialImage (trkA4_end Φ) p s t
          (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) Set.univ
        ≤ ENNReal.ofReal (trkS2_weightDensityConst T C₀ m lam) := by
  have hdm := trkA4_weight_densityMass hT hm hκ hlam hν0 hν1 hE_meas hE_bdd hE_lip hE_cd
    hΦ p hs hst htT
  obtain ⟨⟨ρ, hρm, hρb, hμ⟩, hmass⟩ := hdm
  exact ⟨ρ, hρm, hρb, hμ, hmass⟩

/-- Change of variables for the spatial image of the weighted A4 weight: for a measurable
nonnegative `F` on positions,
`∫ F(X_t(z)) (1+|v|²) w(z) dz = ∫ F(x) dμ_w(x)`. -/
lemma trkA4_lintegral_spatialImage
    {Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase}
    {p : C(ℝ≥0, Pos)} {s t : ℝ}
    (hXmeas : Measurable (fun z : Phase => (trkA4_end Φ p s t z).1))
    {m lam : ℝ} {F : Pos → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Pos, F x ∂(trkS2_spatialImage (trkA4_end Φ) p s t
        (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z))) =
      ∫⁻ z : Phase,
        F ((trkA4_end Φ p s t z).1) *
          ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) ∂volume := by
  have hGmeas : Measurable (fun z : Phase =>
      ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) := by
    have hw : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    have h1 : Measurable (fun z : Phase => 1 + ‖z.2‖ ^ 2) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (h1.mul hw)
  have hFX : Measurable (fun z : Phase => F ((trkA4_end Φ p s t z).1)) :=
    hF.comp hXmeas
  unfold trkS2_spatialImage
  rw [lintegral_map hF hXmeas]
  rw [lintegral_withDensity_eq_lintegral_mul _ hGmeas hFX]
  apply lintegral_congr
  intro z
  simp [Pi.mul_apply, mul_comm]

end VPFPChaos.Tracking.A4
