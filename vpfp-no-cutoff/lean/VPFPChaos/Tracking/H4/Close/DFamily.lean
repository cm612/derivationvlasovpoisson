module

public import VPFPChaos.Tracking.H4.Close.Defs
public import VPFPChaos.Tracking.H4.Close.DKernel

/-!
# Joint densities of weighted push-forwards dominated by a reference family

Let `X (s,ω)` be a jointly measurable configuration, `G (s,ω) ≥ 0` a reference weight and
`F (s,ω) ≥ 0` a weight with `F ≤ c G` almost surely for `s ∈ [0,t]`. The push-forwards
`(P.withDensity F_s).map X_s` are then dominated by `c • (P.withDensity G_s).map X_s`. If the
reference push-forwards are dominated by `D • volume` and concentrated on `K`, the family has a
jointly measurable density `g`, and `∫ ψ g_s = ∫ F_s ψ(X_s) dP` for `s ∈ [0,t]`.

Main declarations: `trkH4d_family`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set Filter
open CoulombCutoff
open scoped NNReal ENNReal

/-- Domination of weighted measures: `P.withDensity f ≤ c • P.withDensity g` if `f ≤ c g` a.e. -/
lemma trkH4d_dom_withDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {f g : Ω → ℝ≥0∞}
    (c : ℝ≥0∞) (hg : Measurable g) (h : ∀ᵐ ω ∂P, f ω ≤ c * g ω) :
    P.withDensity f ≤ c • P.withDensity g := by
  have h1 : P.withDensity f ≤ P.withDensity (c • g) :=
    withDensity_mono (h.mono fun ω hω => by simpa [Pi.smul_apply, smul_eq_mul] using hω)
  rw [withDensity_smul c hg] at h1
  exact h1

/-- The time dependence of a weighted push-forward, tested on a measurable set, is measurable. -/
lemma trkH4d_meas_family {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ × Ω → (Fin k → Phase)) (hX : Measurable X) (F : ℝ × Ω → ℝ) (hF : Measurable F)
    (A : Set (Fin k → Phase)) (hA : MeasurableSet A) :
    Measurable (fun s : ℝ => ((P.withDensity fun ω => ENNReal.ofReal (F (s, ω))).map
      (fun ω => X (s, ω))) A) := by
  have hS : MeasurableSet {p : ℝ × Ω | X p ∈ A} := hX hA
  have hf : Measurable ({p : ℝ × Ω | X p ∈ A}.indicator (fun p => ENNReal.ofReal (F p))) :=
    (ENNReal.measurable_ofReal.comp hF).indicator hS
  have heq : ∀ s : ℝ, ((P.withDensity fun ω => ENNReal.ofReal (F (s, ω))).map
      (fun ω => X (s, ω))) A
      = ∫⁻ ω, {p : ℝ × Ω | X p ∈ A}.indicator (fun p => ENNReal.ofReal (F p)) (s, ω) ∂P := by
    intro s
    have hXs : Measurable (fun ω => X (s, ω)) := hX.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hXs hA, withDensity_apply _ (hXs hA), ← lintegral_indicator (hXs hA)]
    congr 1
  have hfun : (fun s : ℝ => ((P.withDensity fun ω => ENNReal.ofReal (F (s, ω))).map
      (fun ω => X (s, ω))) A)
      = fun s : ℝ => ∫⁻ ω, {p : ℝ × Ω | X p ∈ A}.indicator (fun p => ENNReal.ofReal (F p)) (s, ω) ∂P :=
    funext heq
  rw [hfun]
  exact hf.lintegral_prod_right'

/-- The push-forward of the weighted measure `F` at time `s`. -/
noncomputable def trkH4d_pf {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω)
    (X : ℝ × Ω → (Fin k → Phase)) (F : ℝ × Ω → ℝ) (s : ℝ) : Measure (Fin k → Phase) :=
  (P.withDensity fun ω => ENNReal.ofReal (F (s, ω))).map (fun ω => X (s, ω))

/-- **(A)** Joint density of a family dominated by a reference family. -/
theorem trkH4d_family {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (X : ℝ × Ω → (Fin k → Phase)) (hX : Measurable X)
    (G F : ℝ × Ω → ℝ) (hG : Measurable G) (hF : Measurable F)
    (hG0 : ∀ p, 0 ≤ G p) (hF0 : ∀ p, 0 ≤ F p)
    (hFG : ∀ᵐ ω ∂P, ∀ s ∈ Icc (0 : ℝ) t, F (s, ω) ≤ c * G (s, ω))
    (K : Set (Fin k → Phase)) (hK : MeasurableSet K) (hKfin : volume K ≠ ⊤)
    (D : ℝ≥0∞) (hD : D ≠ ⊤)
    (hle : ∀ s ∈ Icc (0 : ℝ) t,
      (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) ≤ D • volume)
    (hK0 : ∀ s ∈ Icc (0 : ℝ) t,
      (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) Kᶜ = 0) :
    ∃ g : ℝ → (Fin k → Phase) → ℝ, Measurable (fun p : ℝ × (Fin k → Phase) => g p.1 p.2) ∧
      (∀ s z, 0 ≤ g s z ∧ g s z ≤ (ENNReal.ofReal c * D).toReal) ∧
      (∀ s z, z ∉ K → g s z = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) t, trkH4d_pf P X F s = volume.withDensity (fun z => ENNReal.ofReal (g s z))) ∧
      ∀ s ∈ Icc (0 : ℝ) t, ∀ ψ : (Fin k → Phase) → ℝ, Measurable ψ → (∃ C : ℝ, ∀ z, |ψ z| ≤ C) →
        Integrable (fun z => ψ z * g s z) ∧
        Integrable (fun ω => F (s, ω) * ψ (X (s, ω))) P ∧
        ∫ z, ψ z * g s z = ∫ ω, F (s, ω) * ψ (X (s, ω)) ∂P := by
  have hXs : ∀ s : ℝ, Measurable (fun ω => X (s, ω)) :=
    fun s => hX.comp (measurable_const.prodMk measurable_id)
  have hcD : ENNReal.ofReal c * D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD
  have hGm : ∀ s : ℝ, Measurable (fun ω => ENNReal.ofReal (G (s, ω))) := fun s =>
    ENNReal.measurable_ofReal.comp (hG.comp (measurable_const.prodMk measurable_id))
  -- domination of the push-forward of `F` by the one of `G`
  have hdom1 : ∀ s ∈ Icc (0 : ℝ) t, trkH4d_pf P X F s ≤ ENNReal.ofReal c •
      (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) := by
    intro s hs
    have h1 : P.withDensity (fun ω => ENNReal.ofReal (F (s, ω)))
        ≤ ENNReal.ofReal c • P.withDensity (fun ω => ENNReal.ofReal (G (s, ω))) := by
      apply trkH4d_dom_withDensity P _ (hGm s)
      filter_upwards [hFG] with ω hω
      rw [← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hω s hs)
    calc trkH4d_pf P X F s
        ≤ (ENNReal.ofReal c • P.withDensity (fun ω => ENNReal.ofReal (G (s, ω)))).map
            (fun ω => X (s, ω)) := Measure.map_mono h1 (hXs s)
      _ = _ := Measure.map_smul _ (hXs s).aemeasurable
  have hdom2 : ∀ s ∈ Icc (0 : ℝ) t, trkH4d_pf P X F s ≤ (ENNReal.ofReal c * D) • volume := by
    intro s hs
    refine Measure.le_iff'.2 fun B => ?_
    calc trkH4d_pf P X F s B
        ≤ (ENNReal.ofReal c • (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map
            (fun ω => X (s, ω))) B := Measure.le_iff'.1 (hdom1 s hs) B
      _ = ENNReal.ofReal c * ((P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map
            (fun ω => X (s, ω))) B := by rw [smul_apply, smul_eq_mul]
      _ ≤ ENNReal.ofReal c * (D * volume B) := by
          gcongr
          have := Measure.le_iff'.1 (hle s hs) B
          simpa [smul_apply, smul_eq_mul] using this
      _ = ((ENNReal.ofReal c * D) • volume) B := by rw [smul_apply, smul_eq_mul, mul_assoc]
  have hc0 : ∀ s ∈ Icc (0 : ℝ) t, trkH4d_pf P X F s Kᶜ = 0 := by
    intro s hs
    have := Measure.le_iff'.1 (hdom1 s hs) Kᶜ
    rw [smul_apply, smul_eq_mul, hK0 s hs, mul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  have hfinite : ∀ s ∈ Icc (0 : ℝ) t, IsFiniteMeasure (trkH4d_pf P X F s) := by
    intro s hs
    refine ⟨?_⟩
    have h1 : trkH4d_pf P X F s univ = trkH4d_pf P X F s K := by
      rw [← measure_add_measure_compl (μ := trkH4d_pf P X F s) hK, hc0 s hs, add_zero]
    rw [h1]
    have hKtop : (ENNReal.ofReal c * D) * volume K < ⊤ :=
      lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hcD hKfin)
    refine lt_of_le_of_lt ?_ hKtop
    have := Measure.le_iff'.1 (hdom2 s hs) K
    rwa [smul_apply, smul_eq_mul] at this
  have hmeasA : ∀ A : Set (Fin k → Phase), MeasurableSet A →
      Measurable (fun s => trkH4d_pf P X F s A) := fun A hA =>
    trkH4d_meas_family P X hX F hF A hA
  obtain ⟨g, hgm, hgb, hgK, hgeq⟩ := trkH4d_density (ρ := volume) hK hKfin t hcD
    (fun s => trkH4d_pf P X F s) hmeasA hfinite (fun s hs => hdom2 s hs) hc0
  refine ⟨g, hgm, fun s z => hgb s z, fun s z hz => hgK s z hz, fun s hs => hgeq s hs, ?_⟩
  intro s hs ψ hψm hψb
  obtain ⟨C, hC⟩ := hψb
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hgs : Measurable (fun z => g s z) := hgm.comp (measurable_const.prodMk measurable_id)
  have hFs : ∀ᵐ ω ∂P, F (s, ω) ≤ c * G (s, ω) := by
    filter_upwards [hFG] with ω hω
    exact hω s hs
  have hψX : Measurable (fun ω => ψ (X (s, ω))) := hψm.comp (hXs s)
  -- the reference push-forward has finite mass
  have hhfin : (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) univ ≠ ⊤ := by
    have h1 : (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) univ
        = (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) K := by
      rw [← measure_add_measure_compl (μ := (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map
        (fun ω => X (s, ω))) hK, hK0 s hs, add_zero]
    rw [h1]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hKfin)
      (by simpa [smul_apply, smul_eq_mul] using Measure.le_iff'.1 (hle s hs) K)
  have hGint : Integrable (fun ω => G (s, ω)) P := by
    have e : ∫⁻ ω, ENNReal.ofReal (G (s, ω)) ∂P
        = (P.withDensity fun ω => ENNReal.ofReal (G (s, ω))).map (fun ω => X (s, ω)) univ := by
      rw [Measure.map_apply (hXs s) MeasurableSet.univ, preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfi : ∫⁻ ω, ENNReal.ofReal (G (s, ω)) ∂P ≠ ⊤ := by rw [e]; exact hhfin
    have := integrable_toReal_of_lintegral_ne_top (hGm s).aemeasurable hfi
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp [ENNReal.toReal_ofReal (hG0 _)]
  have hintg : Integrable (fun z => ψ z * g s z) := by
    have hind : (fun z => ψ z * g s z) = K.indicator (fun z => ψ z * g s z) := by
      funext z
      by_cases hz : z ∈ K
      · simp [hz]
      · simp [hz, hgK s z hz]
    rw [hind, integrable_indicator_iff hK]
    refine Measure.integrableOn_of_bounded hKfin ((hψm.mul hgs)).aestronglyMeasurable
      (M := C * (ENNReal.ofReal c * D).toReal) ?_
    · refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have h2 := hgb s z
      rw [abs_of_nonneg h2.1]
      exact mul_le_mul (hC z) h2.2 h2.1 (le_trans (abs_nonneg _) (hC z))
  have hintF : Integrable (fun ω => F (s, ω) * ψ (X (s, ω))) P := by
    refine Integrable.mono' (hGint.const_mul (c * C)) ?_ ?_
    · exact ((hF.comp (measurable_const.prodMk measurable_id)).mul hψX).aestronglyMeasurable
    · filter_upwards [hFs] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF0 _)]
      calc F (s, ω) * |ψ (X (s, ω))| ≤ (c * G (s, ω)) * C :=
            mul_le_mul hω (hC _) (abs_nonneg _) (mul_nonneg hc (hG0 _))
        _ = c * C * G (s, ω) := by ring
  have e1 : ∫ z, ψ z * g s z = ∫ z, ψ z ∂(trkH4d_pf P X F s) := by
    have hμ : trkH4d_pf P X F s = volume.withDensity (fun z => ENNReal.ofReal (g s z)) :=
      hgeq s hs
    have hm1 : Measurable (fun z => ENNReal.ofReal (g s z)) := ENNReal.measurable_ofReal.comp hgs
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hm1
      (ae_of_all _ fun z => ENNReal.ofReal_lt_top) ψ]
    congr 1
    funext z
    rw [ENNReal.toReal_ofReal (hgb s z).1, smul_eq_mul, mul_comm]
  have e2 : ∫ z, ψ z ∂(trkH4d_pf P X F s) = ∫ ω, F (s, ω) * ψ (X (s, ω)) ∂P := by
    unfold trkH4d_pf
    have hm2 : Measurable (fun ω => ENNReal.ofReal (F (s, ω))) :=
      ENNReal.measurable_ofReal.comp (hF.comp (measurable_const.prodMk measurable_id))
    rw [integral_map (hXs s).aemeasurable hψm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm2 (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
    congr 1
    funext ω
    rw [ENNReal.toReal_ofReal (hF0 _), smul_eq_mul, mul_comm]
  exact ⟨hintg, hintF, e1.trans e2⟩

end VPFPChaos.Tracking.H4.Close
