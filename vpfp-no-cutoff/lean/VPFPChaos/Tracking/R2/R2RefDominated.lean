module

public import VPFPChaos.Tracking.R2.R2RefLaw
public import VPFPChaos.Tracking.S3.RhoDominated
public import VPFPChaos.Hierarchy.InitialDens

/-!
# Block R2: joint density domination of the reference configuration

From the one-particle domination `trkS3_rho_dominated` and the product structure
`trkR2_ref_law_pi`, the time-`t` reference configuration is dominated by
`M^N` times product Lebesgue measure.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Hierarchy

/-- Measurability of `w ↦ Fin.cons x0 w` on configurations of positions. -/
lemma trkR2_measurable_finCons_pos {n : ℕ} (x0 : Pos) :
    Measurable (fun w : Fin n → Pos => (Fin.cons x0 w : Fin (n + 1) → Pos)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply i

/-- Splitting off the first coordinate of a product measure on configurations of
positions. -/
lemma trkR2_lintegral_pi_cons_pos (μ : Measure Pos) [SigmaFinite μ] {n : ℕ}
    (G : (Fin (n + 1) → Pos) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have hsymm : ∀ p : Pos × (Fin n → Pos),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Pos) 0).symm p =
        Fin.cons p.1 p.2 := by
    intro p
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_zero' _ _
  rw [← hm.lintegral_comp hG, lintegral_prod]
  · simp only [hsymm]
  · exact (hG.comp (MeasurableEquiv.measurable _)).aemeasurable

/-- Product of `n` copies of `μ ≤ c • volume` is bounded by `c^n` times product
Lebesgue measure, in lintegral form. -/
lemma trkR2_lintegral_pi_le_pow_pos (μ : Measure Pos) [SigmaFinite μ]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hμ : μ ≤ c • (volume : Measure Pos)) (n : ℕ)
    (G : (Fin n → Pos) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(Measure.pi fun _ : Fin n => μ) ≤
      c ^ n * ∫⁻ z, G z ∂(volume : Measure (Fin n → Pos)) := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), volume_pi,
        Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure Pos))]
      simp
  | succ n ih =>
      rw [trkR2_lintegral_pi_cons_pos μ G hG, volume_pi,
        trkR2_lintegral_pi_cons_pos (volume : Measure Pos) G hG]
      have hI : ∀ x0 : Pos,
          ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ≤
            c ^ n * ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Pos)) :=
        fun x0 => ih (fun w => G (Fin.cons x0 w))
          (hG.comp (trkR2_measurable_finCons_pos x0))
      calc ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ∂μ
          ≤ ∫⁻ x0, c ^ n * ∫⁻ w, G (Fin.cons x0 w)
              ∂(volume : Measure (Fin n → Pos)) ∂μ :=
            lintegral_mono fun x0 => hI x0
        _ = c ^ n * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w)
              ∂(volume : Measure (Fin n → Pos)) ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)
        _ ≤ c ^ n * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w)
              ∂(volume : Measure (Fin n → Pos)) ∂(c • (volume : Measure Pos)) := by
            gcongr
        _ = c ^ n * (c * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w)
              ∂(volume : Measure (Fin n → Pos)) ∂(volume : Measure Pos)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ = c ^ (n + 1) * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w)
              ∂(volume : Measure (Fin n → Pos)) ∂(volume : Measure Pos) := by
            ring

/-- The joint law of the reference configuration at a fixed time is dominated by
`M^N` times product Lebesgue measure. -/
lemma trkR2_ref_law_dominated {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ (N : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) T →
            (sampleLaw N fIn W).map
                (fun ω : Config N × Noise N => fun i : Fin N =>
                  (γ (ω.1 i, ω.2 i) t).1) ≤
              (ENNReal.ofReal M) ^ N • (volume : Measure (Fin N → Pos)) := by
  obtain ⟨M, hMpos, hM⟩ := trkS3_rho_dominated (T := T) (C₀ := C0) (m := m) (κ := κ) hT hm hκ
  refine ⟨M, hMpos, ?_⟩
  intro ν hν0 hν1 fIn W E γ hD N t ht
  have hρ : trkR2Rho fIn W γ t ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    simpa [trkR2Rho, trkS3_rho] using hM ν hν0 hν1 fIn W E γ hD t ht
  have hOne : IsProbabilityMeasure (oneLaw fIn W) :=
    trkKit_oneLaw_isProbability_of_isData hD
  have : IsProbabilityMeasure (oneLaw fIn W) := hOne
  have hProb : IsProbabilityMeasure (trkR2Rho fIn W γ t) := by
    unfold trkR2Rho
    infer_instance
  have : IsProbabilityMeasure (trkR2Rho fIn W γ t) := hProb
  have : SigmaFinite (trkR2Rho fIn W γ t) := inferInstance
  have hPi : (Measure.pi fun _ : Fin N => trkR2Rho fIn W γ t) ≤
      (ENNReal.ofReal M) ^ N • (volume : Measure (Fin N → Pos)) := by
    have hvol : (volume : Measure (Fin N → Pos)) =
        Measure.pi fun _ : Fin N => (volume : Measure Pos) := by
      rw [volume_pi]
    rw [hvol]
    refine le_smul_of_lintegral_le _ _ _ ?_
    intro G hG
    exact trkR2_lintegral_pi_le_pow_pos _ _ ENNReal.ofReal_ne_top hρ N G hG
  rw [trkR2_ref_law_pi (N := N) hD ht]
  exact hPi

end VPFPChaos.Tracking.R2
