module

public import ChaosF.Final.Proofs.ThpAp1
public import ChaosF.Final.Proofs.ThpTail
public import CoulombCutoff.Infra.VP.BoundsParts.Stages

/-! # Job T3: zeroth-order bounds for the tail class (ported from `BoundsParts/Stages.lean`) -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology

/-- Zeroth-order bounds on `[-(T+1), T+1]` (M, ~100 lines; rev4 L276--284): uniform field
bound, velocity displacement of the characteristics, exponential velocity decay, bounded
integrable density of unit mass. Hint: `vp_field_apriori_bound` gives `CE`; the velocity equation
and `norm_image_sub_le_of_norm_deriv_le_segment'` give `‖(φ s t z).2 - z.2‖ ≤ CE |s - t|`, so
`P = 2 (T + 1) CE`; `f t z = f_in (φ 0 t z)` (`vpSolution_comp_characteristic`),
`IsShortDatum.exists_le_exp` and `|(φ 0 t z).2| ≥ |z.2| - P` give `A₁ = A e^{cP}`; integrability
in `v` from the decay and `integrable_exp_neg_const_mul_norm`; `ρ_t ≤ Cρ` by
`integral_le_of_le_exp_tail` (as in `IsVPFlowOn.density_field_le`); unit mass from
`IsVlasovCharacteristic.measurePreserving_of_classical` and `integral_prod`. -/
theorem thp_zeroth_order {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ CE P Cρ A₁ : ℝ, 0 ≤ CE ∧ 0 ≤ P ∧ 0 ≤ Cρ ∧ 0 ≤ A₁ ∧
      ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      TheTail c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ → ∀ t ∈ Icc (-(T + 1)) (T + 1),
        (∀ x, ‖selfField ω f t x‖ ≤ CE) ∧
        (∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ z, ‖(φ s t z).2 - z.2‖ ≤ P) ∧
        (∀ z, f t z ≤ A₁ * Real.exp (-(c * ‖z.2‖))) ∧
        (∀ x, Integrable fun v => f t (x, v)) ∧
        (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cρ) ∧
        Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 := by
  by_cases hc : 0 < c
  swap
  · exact ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
      fun fin f φ hfin => absurd hfin.c_pos hc⟩
  obtain ⟨CE₀, hCE₀⟩ := vp_field_apriori_bound ω (by rcases hω with h | h <;> simp [h]) T c M B
  obtain ⟨A, hA0, hA⟩ := TheTail.exists_le_exp c M B
  obtain ⟨Ct, hCt0, hCt⟩ := integral_le_of_le_exp_tail hc
  set CE := max CE₀ 0 with hCE
  have hCE0 : 0 ≤ CE := le_max_right _ _
  set P := 2 * |T + 1| * CE with hP
  have hP0 : 0 ≤ P := by positivity
  set A₁ := A * Real.exp (c * P) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  refine ⟨CE, P, Ct * A₁, A₁, hCE0, hP0, mul_nonneg hCt0 hA₁0, hA₁0, ?_⟩
  intro fin f φ hfin hf hf0 hφ t ht
  have hE : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f τ x‖ ≤ CE := fun τ hτ x =>
    (hCE₀ fin hfin f hf hf0 τ hτ x).trans (le_max_left _ _)
  -- velocity displacement
  have hdisp : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ z, ‖(φ s t z).2 - z.2‖ ≤ P := by
    intro s hs z
    have h1 := norm_sub_le_of_hasDerivAt_Icc (γ := fun r => (φ r t z).2)
      (γ' := fun r => selfField ω f r (φ r t z).1) (T := T + 1) (B := CE)
      (fun r _ => (hφ.deriv t z r).snd)
      (fun r hr => hE r hr _) ht hs
    simp only [hφ.self] at h1
    refine h1.trans ?_
    have h2 : |s - t| ≤ 2 * |T + 1| := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, le_abs_self (T + 1)]
    calc CE * |s - t| ≤ CE * (2 * |T + 1|) := mul_le_mul_of_nonneg_left h2 hCE0
      _ = P := by rw [hP]; ring
  have h0 : (0 : ℝ) ∈ Icc (-(T + 1)) (T + 1) :=
    ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  -- exponential velocity decay
  have hdec : ∀ z, f t z ≤ A₁ * Real.exp (-(c * ‖z.2‖)) := by
    intro z
    rw [← vpSolution_comp_characteristic hω hf hφ 0 t z, hf0]
    refine (hA fin hfin _).trans ?_
    have h1 := hdisp 0 h0 z
    have h2 : ‖z.2‖ - P ≤ ‖(φ 0 t z).2‖ := by
      linarith [norm_sub_norm_le z.2 (φ 0 t z).2, norm_sub_rev z.2 (φ 0 t z).2]
    rw [hA₁, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0.le
    nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]
  have hFc : Continuous (f t) := by
    show Continuous fun z => f t z
    exact hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  -- integrability in the velocity
  have hint : ∀ x, Integrable fun v => f t (x, v) := by
    intro x
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul A₁)
      (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t _)]
    exact hdec (x, v)
  -- the density
  have htail : ∀ x v, f t (x, v) ≤ A₁ * Real.exp (-(c * max 0 (‖v‖ - 1))) := by
    intro x v
    refine (hdec (x, v)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA₁0)
    have : max 0 (‖v‖ - 1) ≤ ‖v‖ := max_le (norm_nonneg _) (by linarith)
    have : c * max 0 (‖v‖ - 1) ≤ c * ‖v‖ := mul_le_mul_of_nonneg_left this hc.le
    simp only
    linarith
  have hρ : ∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Ct * A₁ := by
    intro x
    refine ⟨integral_nonneg fun v => hf.nonneg t _, ?_⟩
    have := hCt A₁ 1 (fun v => f t (x, v)) hA₁0 le_rfl (fun v => hf.nonneg t _) (htail x)
    rw [one_pow, mul_one] at this
    exact this
  -- unit mass
  have hmp := hφ.measurePreserving_of_classical hω hf 0 t
  have hft : f t = fin ∘ φ 0 t := funext fun z => by
    rw [Function.comp_apply, ← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
  have hint1 : ∫ z, f t z = 1 := by
    rw [hft]
    exact (hmp.integral_comp (hφ.measurableEmbedding hω hf 0 t) fin).trans hfin.integral_eq_one
  have hρi : Integrable (spatialDensity f t) :=
    Integrable.integral_prod_left (μ := volume) (ν := volume) (f := fun z : Pos × Pos => f t z)
      (hf.integrable t)
  have hρ1 : ∫ x, spatialDensity f t x = 1 := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume)
      (hf.integrable t)
    rw [← hint1]
    exact this.symm
  exact ⟨hE t ht, hdisp, hdec, hint, hρ, hρi, hρ1⟩

/-- Propagation of the exponential moment (L-M, ~50 lines; rev4 L284): if the velocity
displacement of `φ t 0` is at most `P`, then `∫ e^{c|v|} f_t ≤ e^{cP} M`. Hint:
`MeasurePreserving.lintegral_comp_emb` for `φ t 0`
(`IsVlasovCharacteristic.measurePreserving_of_classical`, a homeomorphism with inverse `φ 0 t`),
`f t (φ t 0 w) = f_in w`, `e^{c|V|} ≤ e^{cP} e^{c|w.2|}`, `ofReal_integral_eq_lintegral_ofReal`
and `exp_moment_le`. -/
theorem thp_lintegral_exp_moment_le {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : TheTail c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {t P : ℝ}
    (hP : ∀ z, ‖(φ t 0 z).2 - z.2‖ ≤ P) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z.2‖) * f t z) ≤
      ENNReal.ofReal (Real.exp (c * P) * M) := by
  have hmp := hφ.measurePreserving_of_classical hω hf t 0
  have hemb := hφ.measurableEmbedding hω hf t 0
  have hc := hfin.c_pos
  have hM : 0 ≤ M := (integral_nonneg fun z => by
    have := hfin.pos z; positivity).trans hfin.exp_moment_le
  have h1 : ∀ w, f t (φ t 0 w) = fin w := fun w => by
    rw [vpSolution_comp_characteristic hω hf hφ t 0 w, hf0]
  have hE : ENNReal.ofReal (Real.exp (c * P)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z.2‖) * f t z)
      = ∫⁻ w, ENNReal.ofReal (Real.exp (c * ‖(φ t 0 w).2‖) * f t (φ t 0 w)) :=
        (hmp.lintegral_comp_emb hemb
          (fun z => ENNReal.ofReal (Real.exp (c * ‖z.2‖) * f t z))).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (c * P)) *
          ENNReal.ofReal (Real.exp (c * ‖w.2‖) * fin w) := by
        refine lintegral_mono fun w => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [h1, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hfin.pos w).le
        have h2 := hP w
        have h3 := norm_sub_norm_le (φ t 0 w).2 w.2
        nlinarith
    _ = ENNReal.ofReal (Real.exp (c * P)) *
          ∫⁻ w, ENNReal.ofReal (Real.exp (c * ‖w.2‖) * fin w) := lintegral_const_mul' _ _ hE
    _ = ENNReal.ofReal (Real.exp (c * P)) *
          ENNReal.ofReal (∫ w, Real.exp (c * ‖w.2‖) * fin w) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfin.exp_integrable
          (Filter.Eventually.of_forall fun w => by have := hfin.pos w; positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (c * P)) * ENNReal.ofReal M := by
        gcongr; exact hfin.exp_moment_le
    _ = ENNReal.ofReal (Real.exp (c * P) * M) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm


end CoulombCutoff.Thp
