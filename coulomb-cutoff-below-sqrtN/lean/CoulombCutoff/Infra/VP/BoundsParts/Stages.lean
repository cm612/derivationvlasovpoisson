module

public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools
public import CoulombCutoff.Infra.VP.AprioriBound
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

/-!
# `eq:bounds` (A.I4.3--A.I4.7): the steps for the Vlasov--Poisson characteristics

Part of the decomposition of A.I4.3--A.I4.7 (route in `harness/notes/A.I4.md`, statement layer
`Infra/VP/Bounds.lean`, assembly `BoundsParts/Chain.lean`). Each statement is one step of the
bootstrap `ρ ∈ L¹ ∩ L^∞ ⇒ E log-Lipschitz ⇒ φ Hölder ⇒ ρ Hölder ⇒ ∇E Hölder ⇒ ∇φ Hölder ⇒
∇ρ Hölder ⇒ ∇²E Hölder ⇒ φ ∈ C²`, for a classical solution `f`, its self field `E` and its
characteristics `φ` (rev4 L276--295). The flow statements are transferred from the global flow of
the self field clamped in time to the interval at hand (`BoundsParts/StagesAux.lean`).

Main declarations: `IsVlasovCharacteristic.measurePreserving_of_classical`, `vp_zeroth_order`,
`lintegral_exp_moment_le`, `characteristic_holder_of_logLipschitz`, `log_vpSolution_holder`,
`characteristic_C1_of_bound`, `characteristic_fderiv_holder`, `fderiv_log_vpSolution_holder`,
`characteristic_C2_of_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Liouville for the characteristics of a classical solution, with no Lipschitz hypothesis
(M, ~80 lines; A.I4.3). Hint: for `a = min s t`, `b = max s t`, the clamped field
`G τ = E (max a (min b τ))` is continuous, bounded (`field_bounded`) and Lipschitz on balls
uniformly in `τ` (as in `IsClassicalVPSolutionOn.frozenField_props`);
`exists_flow_of_bounded_lipschitzOnBall` gives a measure-preserving flow `ψ` of `(v, G)`, and
`φ s t = ψ s t` by uniqueness, as in `measurePreserving_characteristic_of_lipschitzOn`
(`dist_le_of_solutions_Icc` with the local Lipschitz bound on the compact set swept by the two
curves, or `vlasov_solutions_eq_Icc`). -/
theorem IsVlasovCharacteristic.measurePreserving_of_classical {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) : MeasurePreserving (φ s t) volume volume := by
  obtain ⟨ψ, hψ, hmp⟩ := hf.exists_clampedFlow (a := min s t) (b := max s t) min_le_max
  rw [h.eq_of_clampedFlow hf hψ ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩]
  exact hmp s t

/-- Zeroth-order bounds on `[-(T+1), T+1]` (M, ~100 lines; rev4 L276--284): uniform field
bound, velocity displacement of the characteristics, exponential velocity decay, bounded
integrable density of unit mass. Hint: `vp_field_apriori_bound` gives `CE`; the velocity equation
and `norm_image_sub_le_of_norm_deriv_le_segment'` give `‖(φ s t z).2 - z.2‖ ≤ CE |s - t|`, so
`P = 2 (T + 1) CE`; `f t z = f_in (φ 0 t z)` (`vpSolution_comp_characteristic`),
`IsShortDatum.exists_le_exp` and `|(φ 0 t z).2| ≥ |z.2| - P` give `A₁ = A e^{cP}`; integrability
in `v` from the decay and `integrable_exp_neg_const_mul_norm`; `ρ_t ≤ Cρ` by
`integral_le_of_le_exp_tail` (as in `IsVPFlowOn.density_field_le`); unit mass from
`IsVlasovCharacteristic.measurePreserving_of_classical` and `integral_prod`. -/
theorem vp_zeroth_order {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ CE P Cρ A₁ : ℝ, 0 ≤ CE ∧ 0 ≤ P ∧ 0 ≤ Cρ ∧ 0 ≤ A₁ ∧
      ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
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
  obtain ⟨A, hA0, hA⟩ := IsShortDatum.exists_le_exp c M B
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
theorem lintegral_exp_moment_le {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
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

/-- Hölder continuity of the characteristics from a log-Lipschitz field (M-H, ~150 lines;
A.I4.5, rev4 L285--286). Hint: for `z ≠ z'` the curves `Z r = φ r t z`, `Z' r = φ r t z'` never
meet (`hinv`); `δ r = ‖ΔX‖² + ‖ΔV‖²` (Euclidean in each factor) has
`δ' = 2⟪ΔX, ΔV⟫ + 2⟪ΔV, ΔE⟫`, so `|δ'| ≤ δ + 2 √δ L m(√δ) ≤ (1 + 2L) δ (1 + |log δ|)` with
`m(r) = r (1 + |log r|)` increasing; apply `osgood_rpow_bound` to `δ / 2` (`δ ≤ 2 ‖z - z'‖²` in
the max norm of `Phase`, `‖·‖² ≤ δ`), take square roots. -/
theorem characteristic_holder_of_logLipschitz (CE L T' : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase), IsVlasovCharacteristic ω f φ →
      (∀ s t z, φ t s (φ s t z) = z) → ∀ a b : ℝ, b - a ≤ T' →
      (∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ CE) →
      (∀ τ ∈ Icc a b, ∀ x y, ‖selfField ω f τ x - selfField ω f τ y‖ ≤
        L * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
        ‖φ s t z - φ s t z'‖ ≤ C * ‖z - z'‖ ^ α := by
  set L' := max L 0 with hL'
  have hL'0 : 0 ≤ L' := le_max_right _ _
  obtain ⟨α, K, hα, hα1, hK, hosg⟩ :=
    osgood_rpow_bound (C := 1 + 3 * L') (T' := max T' 0) (by positivity) (le_max_right _ _)
  refine ⟨α, Real.sqrt (2 * K), hα, hα1, Real.sqrt_nonneg _, ?_⟩
  intro ω f φ hφ hinv a b hab hE hLL s hs t ht z z' hzz
  by_cases hzz' : z = z'
  · subst hzz'
    rw [sub_self, sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero]
  -- the two characteristics and their squared distance `η`
  set X : ℝ → Pos := fun r => (φ r t z).1 - (φ r t z').1 with hX
  set V : ℝ → Pos := fun r => (φ r t z).2 - (φ r t z').2 with hV
  set ΔE : ℝ → Pos := fun r => selfField ω f r (φ r t z).1 - selfField ω f r (φ r t z').1
    with hΔE
  set η : ℝ → ℝ := fun r => (‖X r‖ ^ 2 + ‖V r‖ ^ 2) / 2 with hη
  set η' : ℝ → ℝ := fun r => inner ℝ (X r) (V r) + inner ℝ (V r) (ΔE r) with hη'
  have hXd : ∀ r, HasDerivAt X (V r) r := fun r => by
    have h1 : HasDerivAt (fun r => (φ r t z).1) (φ r t z).2 r := (hφ.deriv t z r).fst
    have h2 : HasDerivAt (fun r => (φ r t z').1) (φ r t z').2 r := (hφ.deriv t z' r).fst
    exact h1.sub h2
  have hVd : ∀ r, HasDerivAt V (ΔE r) r := fun r => by
    have h1 : HasDerivAt (fun r => (φ r t z).2) (selfField ω f r (φ r t z).1) r :=
      (hφ.deriv t z r).snd
    have h2 : HasDerivAt (fun r => (φ r t z').2) (selfField ω f r (φ r t z').1) r :=
      (hφ.deriv t z' r).snd
    exact h1.sub h2
  have hηd : ∀ r, HasDerivAt η (η' r) r := fun r => by
    have := ((hXd r).norm_sq.add (hVd r).norm_sq).div_const 2
    convert this using 1
    simp only [hη']; ring
  -- comparison with the max norm of `Phase`
  have hcmp : ∀ r, ‖φ r t z - φ r t z'‖ ^ 2 ≤ 2 * η r ∧ η r ≤ ‖φ r t z - φ r t z'‖ ^ 2 := by
    intro r
    have h1 : ‖X r‖ ≤ ‖φ r t z - φ r t z'‖ := norm_fst_le (φ r t z - φ r t z')
    have h2 : ‖V r‖ ≤ ‖φ r t z - φ r t z'‖ := norm_snd_le (φ r t z - φ r t z')
    have h3 : ‖φ r t z - φ r t z'‖ = max ‖X r‖ ‖V r‖ := Prod.norm_def _
    have hx0 := norm_nonneg (X r)
    have hv0 := norm_nonneg (V r)
    simp only [hη]
    constructor
    · rw [h3]
      rcases le_total ‖X r‖ ‖V r‖ with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    · nlinarith [pow_le_pow_left₀ hx0 h1 2, pow_le_pow_left₀ hv0 h2 2]
  -- the two curves never meet
  have hpos : ∀ r, 0 < η r := by
    intro r
    by_contra hneg
    have hx0 := sq_nonneg ‖X r‖
    have hv0 := sq_nonneg ‖V r‖
    have hX0 : ‖X r‖ ^ 2 = 0 := by simp only [hη] at hneg; linarith
    have hV0 : ‖V r‖ ^ 2 = 0 := by simp only [hη] at hneg; linarith
    have hX0' : X r = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hX0)
    have hV0' : V r = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hV0)
    have heq : φ r t z = φ r t z' := Prod.ext (sub_eq_zero.1 hX0') (sub_eq_zero.1 hV0')
    exact hzz' (by rw [← hinv r t z, heq, hinv r t z'])
  -- the differential inequality `|η'| ≤ (1 + 3L') η (1 + |log η|)`
  have hbound : ∀ r ∈ Icc a b, |η' r| ≤ (1 + 3 * L') * η r * (1 + |Real.log (η r)|) := by
    intro r hr
    have hηr := hpos r
    have hηeq : η r = (‖X r‖ ^ 2 + ‖V r‖ ^ 2) / 2 := rfl
    set d := Real.sqrt (2 * η r) with hd
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hdd : d * d = 2 * η r := Real.mul_self_sqrt (by linarith)
    have hx0 := norm_nonneg (X r)
    have hv0 := norm_nonneg (V r)
    have hXd' : ‖X r‖ ≤ d := (Real.le_sqrt hx0 (by linarith)).2 (by nlinarith)
    have hVd' : ‖V r‖ ≤ d := (Real.le_sqrt hv0 (by linarith)).2 (by nlinarith)
    have hEr : ‖ΔE r‖ ≤ L' * (d * (1 + |Real.log d|)) := by
      have h1 := hLL r hr (φ r t z).1 (φ r t z').1
      have hm0 : 0 ≤ ‖X r‖ * (1 + |Real.log ‖X r‖|) := by positivity
      calc ‖ΔE r‖ ≤ L * ‖X r‖ * (1 + |Real.log ‖X r‖|) := h1
        _ = L * (‖X r‖ * (1 + |Real.log ‖X r‖|)) := by ring
        _ ≤ L' * (‖X r‖ * (1 + |Real.log ‖X r‖|)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
        _ ≤ L' * (d * (1 + |Real.log d|)) :=
          mul_le_mul_of_nonneg_left (mul_one_add_abs_log_le hx0 hXd') hL'0
    have hlog : |Real.log d| ≤ (1 + |Real.log (η r)|) / 2 := by
      rw [hd, Real.log_sqrt (by linarith), Real.log_mul two_ne_zero hηr.ne', abs_div,
        abs_two]
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
      have h4 := abs_add_le (Real.log 2) (Real.log (η r))
      rw [abs_of_nonneg h2] at h4
      linarith
    have hℓ := abs_nonneg (Real.log (η r))
    have hld := abs_nonneg (Real.log d)
    have hA : |inner ℝ (X r) (V r)| ≤ η r := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hηeq]; nlinarith [sq_nonneg (‖X r‖ - ‖V r‖)]
    have hB : |inner ℝ (V r) (ΔE r)| ≤ L' * (2 * η r) * (1 + |Real.log d|) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖V r‖ * ‖ΔE r‖ ≤ d * (L' * (d * (1 + |Real.log d|))) :=
            mul_le_mul hVd' hEr (norm_nonneg _) hd0
        _ = L' * (d * d) * (1 + |Real.log d|) := by ring
        _ = L' * (2 * η r) * (1 + |Real.log d|) := by rw [hdd]
    have hB' : L' * (2 * η r) * (1 + |Real.log d|) ≤
        L' * (2 * η r) * (1 + (1 + |Real.log (η r)|) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |η' r| ≤ |inner ℝ (X r) (V r)| + |inner ℝ (V r) (ΔE r)| := abs_add_le _ _
      _ ≤ η r + L' * (2 * η r) * (1 + (1 + |Real.log (η r)|) / 2) := by linarith
      _ ≤ (1 + 3 * L') * η r * (1 + |Real.log (η r)|) := by
        nlinarith [mul_nonneg hL'0 (mul_nonneg hηr.le hℓ), mul_nonneg hηr.le hℓ]
  -- the Osgood comparison
  have hηt : η t ≤ ‖z - z'‖ ^ 2 := by
    have := (hcmp t).2
    rwa [hφ.self, hφ.self] at this
  have hηt1 : η t ≤ 1 := hηt.trans (by
    have := norm_nonneg (z - z'); nlinarith)
  have hosg' := hosg η η' a b (hab.trans (le_max_left _ _)) (fun r _ => hηd r)
    (fun r _ => hpos r) hbound t ht s hs hηt1
  have hpow : η t ^ α ≤ (‖z - z'‖ ^ α) ^ 2 := by
    rw [Real.rpow_pow_comm (norm_nonneg _)]
    exact Real.rpow_le_rpow (hpos t).le hηt hα.le
  have hsq : ‖φ s t z - φ s t z'‖ ^ 2 ≤ 2 * K * (‖z - z'‖ ^ α) ^ 2 := by
    have := (hcmp s).1
    nlinarith [mul_le_mul_of_nonneg_left hpow hK]
  have hR0 : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have := Real.abs_le_sqrt hsq
  rw [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hR0] at this
  exact this

/-- `log f_t` is Hölder (L, ~40 lines; rev4 L287): `log f_t = log f_in ∘ φ_{0,t}` and
`log f_in` is `B`-Lipschitz. Hint: `vpSolution_comp_characteristic`,
`Convex.norm_image_sub_le_of_norm_fderiv_le` with `grad_log_le` on `univ`. -/
theorem log_vpSolution_holder {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {t α Cφ : ℝ}
    (hHol : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ 0 t z - φ 0 t z'‖ ≤ Cφ * ‖z - z'‖ ^ α) :
    ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      |Real.log (f t z) - Real.log (f t z')| ≤ B * Cφ * ‖z - z'‖ ^ α := by
  intro z z' hzz
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfin.grad_log_le 0)
  have hfz : ∀ w, f t w = fin (φ 0 t w) := fun w => by
    rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t w]
  rw [hfz z, hfz z']
  have hd : ∀ x, DifferentiableAt ℝ (fun z => Real.log (fin z)) x := fun x =>
    ((hfin.contDiff.differentiable (by norm_num)) x).log (hfin.pos x).ne'
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun z => Real.log (fin z)) (s := univ) (x := φ 0 t z') (y := φ 0 t z) (C := B)
    (fun x _ => hd x) (fun x _ => hfin.grad_log_le x) convex_univ trivial trivial
  rw [Real.norm_eq_abs] at hmv
  refine hmv.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hHol z z' hzz) hB

/-- `C¹` characteristics with the Gronwall bound when `‖∇E_τ‖ ≤ K` on `[a, b]` (M, ~90 lines;
A.I4.5). Hint: clamp the field, `G τ = E (max a (min b τ))`; `vlasovField G` is jointly
continuous, differentiable in `z` with `∇` jointly continuous (`field_fderiv_continuous`) and
`‖∇(vlasovField G τ)‖ ≤ max 1 K ≤ 1 + K` (`fderiv_vlasovField`-style computation);
`exists_flow_of_lipschitz_timedep` gives its flow `ψ`, equal to `φ` on `[a, b]²` by uniqueness
(as in `measurePreserving_characteristic_of_lipschitzOn`); conclude by
`flow_fderiv_continuous_bound`. -/
theorem characteristic_C1_of_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K : ℝ}
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Differentiable ℝ (φ s t) ∧ Continuous (fderiv ℝ (φ s t)) ∧
      ∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ Real.exp ((1 + K) * |s - t|) := by
  intro s hs t ht
  have hab : a ≤ b := hs.1.trans hs.2
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩ 0)
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  set K' : NNReal := ⟨1 + K, by linarith⟩ with hK'
  have hKb : ∀ τ z, ‖fderiv ℝ (vlasovField (clampedSelfField ω f a b) τ) z‖ ≤ K' := by
    intro τ z
    refine (norm_fderiv_vlasovField_le (hf.differentiable_clampedSelfField τ) z).trans ?_
    have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) z.1‖ ≤ K := hK _ (clamp_mem_Icc hab τ) z.1
    show 1 + ‖fderiv ℝ (clampedSelfField ω f a b τ) z.1‖ ≤ 1 + K
    linarith
  obtain ⟨h1, h2, h3⟩ := flow_fderiv_continuous_bound (K := K') hf.continuous_vlasovField_clamped
    hf.differentiable_vlasovField_clamped hf.continuous_fderiv_vlasovField_clamped hKb hψ s t
  rw [hφ.eq_of_clampedFlow hf hψ hs ht]
  exact ⟨h1, h2, h3⟩

/-- The derivative of the characteristics is Hölder (M, ~80 lines; A.I4.5, rev4 L291).
Hint: the clamped flow of `characteristic_C1_of_bound` and `flow_fderiv_holder`;
`‖∇(vlasovField G τ) z - ∇(vlasovField G τ) z'‖ = ‖∇E_τ x - ∇E_τ x'‖ ≤ Λ ‖z - z'‖^β`
(`‖x - x'‖ ≤ ‖z - z'‖` in the max norm, `Real.rpow_le_rpow`). -/
theorem characteristic_fderiv_holder {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K Λ β α Cφ : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hCφ : 0 ≤ Cφ) (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K)
    (hH : ∀ τ ∈ Icc a b, ∀ x y,
      ‖fderiv ℝ (selfField ω f τ) x - fderiv ℝ (selfField ω f τ) y‖ ≤ Λ * ‖x - y‖ ^ β)
    (hHol : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖φ s t z - φ s t z'‖ ≤ Cφ * ‖z - z'‖ ^ α) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ s t) z - fderiv ℝ (φ s t) z'‖ ≤
        Λ * Cφ ^ β * |s - t| * Real.exp (2 * (1 + K) * |s - t|) * ‖z - z'‖ ^ (α * β) := by
  intro s hs t ht z z' hzz
  have hab : a ≤ b := hs.1.trans hs.2
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩ 0)
  have hΛ : 0 ≤ Λ := by
    obtain ⟨e, he⟩ := exists_norm_eq Pos zero_le_one
    have h1 := hH a ⟨le_rfl, hab⟩ e 0
    rw [sub_zero, he, Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  set K' : NNReal := ⟨1 + K, by linarith⟩ with hK'
  have hKb : ∀ τ z, ‖fderiv ℝ (vlasovField (clampedSelfField ω f a b) τ) z‖ ≤ K' := by
    intro τ z
    refine (norm_fderiv_vlasovField_le (hf.differentiable_clampedSelfField τ) z).trans ?_
    have h1 : ‖fderiv ℝ (clampedSelfField ω f a b τ) z.1‖ ≤ K := hK _ (clamp_mem_Icc hab τ) z.1
    show 1 + ‖fderiv ℝ (clampedSelfField ω f a b τ) z.1‖ ≤ 1 + K
    linarith
  have hH' : ∀ τ ∈ Icc a b, ∀ y y' : Phase,
      ‖fderiv ℝ (vlasovField (clampedSelfField ω f a b) τ) y -
        fderiv ℝ (vlasovField (clampedSelfField ω f a b) τ) y'‖ ≤ Λ * ‖y - y'‖ ^ β := by
    intro τ hτ y y'
    rw [fderiv_vlasovField_eq (hf.differentiable_clampedSelfField τ), add_sub_add_left_eq_sub,
      ← map_sub]
    refine (norm_vlasovLinPart_apply_le _).trans ?_
    rw [clampedSelfField_eq hτ]
    refine (hH τ hτ y.1 y'.1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le (y - y')) hβ) hΛ)
  have hψH : ∀ τ ∈ Icc a b, ∀ x x' : Phase, ‖x - x'‖ ≤ 1 →
      ‖ψ τ t x - ψ τ t x'‖ ≤ Cφ * ‖x - x'‖ ^ α := fun τ hτ x x' h => by
    rw [← hφ.eq_of_clampedFlow hf hψ hτ ht]; exact hHol τ hτ t ht x x' h
  have := flow_fderiv_holder (K := K') hf.continuous_vlasovField_clamped
    hf.differentiable_vlasovField_clamped hf.continuous_fderiv_vlasovField_clamped hKb hψ hβ hα hCφ
    hH' ht hψH s hs z z' hzz
  rw [hφ.eq_of_clampedFlow hf hψ hs ht]
  exact this

/-- `∇ log f_t` is bounded and Hölder (M, ~70 lines; A.I4.6, rev4 L292). Hint:
`log f_t = log f_in ∘ φ_{0,t}`, `∇ log f_t (z) = ∇ log f_in (φ z) ∘ ∇φ z` (`fderiv_comp`);
`∇ log f_in` is `B`-Lipschitz (`hess_log_le`, `norm_iteratedFDeriv_fderiv`, mean value
inequality); split the difference; `‖z - z'‖^α ≤ ‖z - z'‖^γ` for `‖z - z'‖ ≤ 1`, `γ ≤ α`. -/
theorem fderiv_log_vpSolution_holder {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {t α γ Cφ D₁ CD : ℝ} (hγ : 0 < γ) (hγα : γ ≤ α) (hd : Differentiable ℝ (φ 0 t))
    (hD₁ : ∀ z, ‖fderiv ℝ (φ 0 t) z‖ ≤ D₁)
    (hHol : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ 0 t z - φ 0 t z'‖ ≤ Cφ * ‖z - z'‖ ^ α)
    (hHolD : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ 0 t) z - fderiv ℝ (φ 0 t) z'‖ ≤ CD * ‖z - z'‖ ^ γ) :
    (∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B * D₁) ∧
    ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (fun z => Real.log (f t z)) z - fderiv ℝ (fun z => Real.log (f t z)) z'‖ ≤
        B * (Cφ * D₁ + CD) * ‖z - z'‖ ^ γ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfin.grad_log_le 0)
  have hD₁0 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0)
  have hCφ : 0 ≤ Cφ := by
    obtain ⟨w, hw⟩ := exists_norm_eq Phase zero_le_one
    have h1 := hHol w 0 (by rw [sub_zero, hw])
    rw [sub_zero, hw, Real.one_rpow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  set g : Phase → ℝ := fun z => Real.log (fin z) with hg
  have hgC : ContDiff ℝ 2 g := hfin.contDiff.log fun z => (hfin.pos z).ne'
  have hgd : Differentiable ℝ g := hgC.differentiable (by norm_num)
  have hgd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hgC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfeq : (fun z => Real.log (f t z)) = g ∘ φ 0 t := funext fun z => by
    simp only [Function.comp_apply, hg]
    rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
  have hfd : ∀ z, fderiv ℝ (fun z => Real.log (f t z)) z =
      (fderiv ℝ g (φ 0 t z)).comp (fderiv ℝ (φ 0 t) z) := fun z => by
    rw [hfeq]; exact fderiv_comp z (hgd _) (hd z)
  have hg1 : ∀ y, ‖fderiv ℝ g y‖ ≤ B := hfin.grad_log_le
  have hgL : ∀ y y', ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ B * ‖y - y'‖ := by
    intro y y'
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ g) (s := univ)
      (x := y') (y := y) (C := B) (fun x _ => hgd2 x) (fun x _ => ?_) convex_univ trivial trivial
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ g), norm_iteratedFDeriv_fderiv]
    exact hfin.hess_log_le x
  refine ⟨fun z => ?_, fun z z' hzz => ?_⟩
  · rw [hfd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hg1 _) (hD₁ z) (norm_nonneg _) hB)
  · rw [hfd, hfd]
    set A := fderiv ℝ g (φ 0 t z)
    set A' := fderiv ℝ g (φ 0 t z')
    set X := fderiv ℝ (φ 0 t) z
    set X' := fderiv ℝ (φ 0 t) z'
    have e : A.comp X - A'.comp X' = (A - A').comp X + A'.comp (X - X') := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
    rw [e]
    have hr : ‖z - z'‖ ^ α ≤ ‖z - z'‖ ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hzz hγ.le hγα
    have h1 : ‖(A - A').comp X‖ ≤ B * (Cφ * ‖z - z'‖ ^ α) * D₁ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((hgL _ _).trans (mul_le_mul_of_nonneg_left (hHol z z' hzz) hB)) (hD₁ z) (norm_nonneg _)
        (mul_nonneg hB (mul_nonneg hCφ (Real.rpow_nonneg (norm_nonneg _) _))))
    have h2 : ‖A'.comp (X - X')‖ ≤ B * (CD * ‖z - z'‖ ^ γ) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg1 _) (hHolD z z' hzz) (norm_nonneg _) hB)
    have h3 : 0 ≤ B * Cφ * D₁ * (‖z - z'‖ ^ γ - ‖z - z'‖ ^ α) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB hCφ) hD₁0) (sub_nonneg.2 hr)
    calc ‖(A - A').comp X + A'.comp (X - X')‖
        ≤ ‖(A - A').comp X‖ + ‖A'.comp (X - X')‖ := norm_add_le _ _
      _ ≤ B * (Cφ * ‖z - z'‖ ^ α) * D₁ + B * (CD * ‖z - z'‖ ^ γ) := add_le_add h1 h2
      _ ≤ B * (Cφ * D₁ + CD) * ‖z - z'‖ ^ γ := by nlinarith

/-- `C²` characteristics when `E_τ ∈ C²` with bounded, jointly continuous `∇²E` on `[a, b]`
(M, ~100 lines; A.I4.5, rev4 L294). Hint: the clamped field of `characteristic_C1_of_bound`
satisfies the hypotheses of `flow_contDiff_two` with `K := 1 + K`, `K₂`
(`∇²(vlasovField G τ) z = (∇²E x) ∘ (fst, fst)` up to the embedding into the second factor);
uniqueness transfers the result to `φ` on `[a, b]²`. -/
theorem characteristic_C2_of_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K K₂ : ℝ}
    (hC2 : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (selfField ω f τ))
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K)
    (hK₂ : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x‖ ≤ K₂)
    (hcont : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (selfField ω f p.1)) p.2)
      (Icc a b ×ˢ univ)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ContDiff ℝ 2 (φ s t) ∧ ∀ z,
      ‖fderiv ℝ (φ s t) z‖ ≤ Real.exp ((1 + K) * |s - t|) ∧
      ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ K₂ * |s - t| * Real.exp (3 * (1 + K) * |s - t|) := by
  intro s hs t ht
  have hab : a ≤ b := hs.1.trans hs.2
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩ 0)
  have hK₂0 : 0 ≤ K₂ :=
    (ContinuousLinearMap.opNorm_nonneg _).trans (hK₂ a ⟨le_rfl, hab⟩ 0)
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  set K' : NNReal := ⟨1 + K, by linarith⟩ with hK'
  set K₂' : NNReal := ⟨K₂, hK₂0⟩ with hK₂'
  set G := clampedSelfField ω f a b with hG
  have hKb : ∀ τ z, ‖fderiv ℝ (vlasovField G τ) z‖ ≤ K' := by
    intro τ z
    refine (norm_fderiv_vlasovField_le (hf.differentiable_clampedSelfField τ) z).trans ?_
    have h1 : ‖fderiv ℝ (G τ) z.1‖ ≤ K := hK _ (clamp_mem_Icc hab τ) z.1
    show 1 + ‖fderiv ℝ (G τ) z.1‖ ≤ 1 + K
    linarith
  have hGC2 : ∀ τ, ContDiff ℝ 2 (G τ) := fun τ => hC2 _ (clamp_mem_Icc hab τ)
  have hGd2 : ∀ τ, Differentiable ℝ (fderiv ℝ (G τ)) := fun τ =>
    ((hGC2 τ).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hF2 : ∀ τ, ContDiff ℝ 2 (vlasovField G τ) := fun τ => by
    show ContDiff ℝ 2 (fun z : Phase => (z.2, G τ z.1))
    exact contDiff_snd.prodMk ((hGC2 τ).comp contDiff_fst)
  have hD2 : ∀ τ (z : Phase), fderiv ℝ (fderiv ℝ (vlasovField G τ)) z =
      vlasovLinPart.comp ((fderiv ℝ (fderiv ℝ (G τ)) z.1).comp
        (ContinuousLinearMap.fst ℝ Pos Pos)) := fun τ z =>
    (hasFDerivAt_fderiv_vlasovField (hf.differentiable_clampedSelfField τ)
      ((hGd2 τ) z.1).hasFDerivAt).fderiv
  have hD2F : Continuous fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (vlasovField G p.1)) p.2 := by
    rw [show (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (vlasovField G p.1)) p.2) =
      fun p => vlasovLinPart.comp ((fderiv ℝ (fderiv ℝ (G p.1)) p.2.1).comp
        (ContinuousLinearMap.fst ℝ Pos Pos)) from funext fun p => hD2 p.1 p.2]
    have hc : Continuous fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (G p.1)) p.2.1 :=
      hcont.comp_continuous (f := fun p : ℝ × Phase => (max a (min b p.1), p.2.1))
        (by fun_prop) (fun p => ⟨clamp_mem_Icc hab p.1, mem_univ _⟩)
    exact continuous_const.clm_comp (hc.clm_comp continuous_const)
  have hK₂b : ∀ τ z, ‖fderiv ℝ (fderiv ℝ (vlasovField G τ)) z‖ ≤ K₂' := by
    intro τ z
    rw [hD2]
    have h1 : ‖fderiv ℝ (fderiv ℝ (G τ)) z.1‖ ≤ K₂ := hK₂ _ (clamp_mem_Icc hab τ) z.1
    have h2 := ContinuousLinearMap.norm_fst_le ℝ Pos Pos
    calc _ ≤ ‖vlasovLinPart‖ * ‖(fderiv ℝ (fderiv ℝ (G τ)) z.1).comp
          (ContinuousLinearMap.fst ℝ Pos Pos)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (K₂ * 1) := mul_le_mul norm_vlasovLinPart_le
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hK₂0))
          (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = K₂' := by rw [one_mul, mul_one]; rfl
  obtain ⟨hC, hb⟩ := flow_contDiff_two (K := K') (K₂ := K₂') hf.continuous_vlasovField_clamped hF2
    hf.continuous_fderiv_vlasovField_clamped hD2F hKb hK₂b hψ s t
  rw [hφ.eq_of_clampedFlow hf hψ hs ht]
  exact ⟨hC, hb⟩

end CoulombCutoff
