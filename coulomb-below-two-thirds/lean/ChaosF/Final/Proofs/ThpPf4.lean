module

public import ChaosF.Final.Proofs.ThpPf3
public import CoulombCutoff.Infra.VP.Apriori.Energy
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter Topology Metric
section Pfaffelmoser
variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}
/-- Good set, `lintegral` form (H): for every `z₁`, the time `lintegral` of the good-set integrals
along the characteristic of `z₁` over `(s₁ - Δ, s₁]` is at most `12 KE(s₁)/r`. Proof: change of
variables by `φ s s₁` (Liouville, `f_s ∘ φ_{s,s₁} = f_{s₁}`), Tonelli in `(s, z)`, and
`lintegral_good_time_le` for each `z`. -/
theorem IsVPFlowOn.lintegral_pfSet₃_le (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t Eb p r Δ s₁ : ℝ} (ht : t ≤ T₀)
    (hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) (hp : 0 < p) (hr : 0 < r)
    (hΔ : 0 ≤ Δ) (hΔE : Δ * Eb ≤ p / 8) (hs₁ : s₁ ∈ Icc Δ t) (z₁ : Phase) :
    ∫⁻ s in Ioc (s₁ - Δ) s₁, ∫⁻ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
        ENNReal.ofReal (f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ))) ≤
      ENNReal.ofReal (12 * kineticEnergy f s₁ / r) := by
  have hs₁T : s₁ ∈ Icc 0 T₀ := ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hIcc : ∀ s ∈ Icc (s₁ - Δ) s₁, s ∈ Icc 0 t := fun s hs =>
    ⟨by linarith [hs.1, hs₁.1], hs.2.trans hs₁.2⟩
  -- transport at `s₁`
  have hf₁ : ∀ z, f s₁ z = fin (φ 0 s₁ z) := fun z => hfl.transport s₁ hs₁T z
  have hf₁0 : ∀ z, 0 ≤ f s₁ z := fun z => by rw [hf₁]; exact (hfin.pos _).le
  have hf₁m : Measurable (f s₁) := by
    have : f s₁ = fun z => fin (φ 0 s₁ z) := funext hf₁
    rw [this]
    exact hfin.contDiff.continuous.measurable.comp (hfl.continuous_flow 0 s₁).measurable
  -- pointwise rewriting of the inner integral
  have hfs : ∀ s ∈ Icc (s₁ - Δ) s₁, ∀ z, f s (φ s s₁ z) = f s₁ z := by
    intro s hs z
    have hsT : s ∈ Icc 0 T₀ := let h := hIcc s hs; ⟨h.1, h.2.trans ht⟩
    rw [hfl.transport s hsT, hf₁, hfl.comp]
  set Xf : ℝ → Pos := fun s => (φ s s₁ z₁).1 with hXf
  set Vf : ℝ → Pos := fun s => (φ s s₁ z₁).2 with hVf
  classical
  set Ψ : ℝ → Phase → ENNReal := fun s z =>
    if φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s) then
      ENNReal.ofReal (f s₁ z * ‖Xf s - (φ s s₁ z).1‖ ^ (-(2 : ℝ))) else 0 with hΨ
  -- step 1: change of variables
  have hstep1 : ∀ s ∈ Ioc (s₁ - Δ) s₁, ∫⁻ ζ in pfSet₃ p r (Xf s) (Vf s),
      ENNReal.ofReal (f s ζ * ‖Xf s - ζ.1‖ ^ (-(2 : ℝ))) = ∫⁻ z, Ψ s z := by
    intro s hs
    have hs' : s ∈ Icc (s₁ - Δ) s₁ := ⟨hs.1.le, hs.2⟩
    rw [← lintegral_indicator (measurableSet_pfSet₃ p r (Xf s) (Vf s)),
      ← (hfl.measurePreserving s s₁).lintegral_comp_emb (hfl.measurableEmbedding s s₁)]
    refine lintegral_congr fun z => ?_
    by_cases hz : φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s)
    · simp only [Set.indicator_of_mem hz, hΨ, hz, ite_true, hfs s hs' z]
    · simp only [Set.indicator_of_notMem hz, hΨ, hz, ite_false]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => hstep1 s hs))]
  -- step 2: measurability and Tonelli
  have hYc : Continuous (fun q : ℝ × Phase => (φ q.1 s₁ q.2).1) :=
    continuous_fst.comp (hfl.continuous.comp (by fun_prop : Continuous fun q : ℝ × Phase => (q.1, s₁, q.2)))
  have hWc : Continuous (fun q : ℝ × Phase => (φ q.1 s₁ q.2).2) :=
    continuous_snd.comp (hfl.continuous.comp (by fun_prop : Continuous fun q : ℝ × Phase => (q.1, s₁, q.2)))
  have hφz₁ : Continuous (fun s : ℝ => φ s s₁ z₁) :=
    hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z₁))
  have hXc : Continuous (fun q : ℝ × Phase => Xf q.1) :=
    (continuous_fst.comp hφz₁).comp continuous_fst
  have hVc : Continuous (fun q : ℝ × Phase => Vf q.1) :=
    (continuous_snd.comp hφz₁).comp continuous_fst
  have hΨm : Measurable (fun q : ℝ × Phase => Ψ q.1 q.2) := by
    have hset : MeasurableSet {q : ℝ × Phase | φ q.1 s₁ q.2 ∈ pfSet₃ p r (Xf q.1) (Vf q.1)} := by
      have e : {q : ℝ × Phase | φ q.1 s₁ q.2 ∈ pfSet₃ p r (Xf q.1) (Vf q.1)} =
          {q | p ≤ ‖(φ q.1 s₁ q.2).2‖ ∧ p ≤ ‖(φ q.1 s₁ q.2).2 - Vf q.1‖ ∧
            r / (‖(φ q.1 s₁ q.2).2‖ ^ 2 * ‖(φ q.1 s₁ q.2).2 - Vf q.1‖) <
              ‖(φ q.1 s₁ q.2).1 - Xf q.1‖} := rfl
      rw [e]
      have m1 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).2‖ := hWc.measurable.norm
      have m2 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).2 - Vf q.1‖ :=
        (hWc.sub hVc).measurable.norm
      have m3 : Measurable fun q : ℝ × Phase => ‖(φ q.1 s₁ q.2).1 - Xf q.1‖ :=
        (hYc.sub hXc).measurable.norm
      exact (measurableSet_le measurable_const m1).inter
        ((measurableSet_le measurable_const m2).inter
          (measurableSet_lt (measurable_const.div ((m1.pow_const 2).mul m2)) m3))
    refine Measurable.ite hset ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    refine (hf₁m.comp measurable_snd).mul ?_
    exact ((hXc.sub hYc).measurable.norm).pow_const _
  rw [lintegral_lintegral_swap hΨm.aemeasurable]
  -- step 3: the time integral for fixed `z`
  have hΔE' : (s₁ - (s₁ - Δ)) * Eb ≤ p / 8 := by
    have : s₁ - (s₁ - Δ) = Δ := by ring
    rw [this]; exact hΔE
  have hstep3 : ∀ z : Phase, ∫⁻ s in Ioc (s₁ - Δ) s₁, Ψ s z ≤
      ENNReal.ofReal (f s₁ z * (12 * ‖z.2‖ ^ 2 / r)) := by
    intro z
    have hX : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z₁).1) (φ s s₁ z₁).2 s :=
      fun s _ => (hfl.deriv s₁ z₁ s).fst
    have hY : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z).1) (φ s s₁ z).2 s :=
      fun s _ => (hfl.deriv s₁ z s).fst
    have hV : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z₁).2)
        (G s (φ s s₁ z₁).1) s := fun s _ => (hfl.deriv s₁ z₁ s).snd
    have hW : ∀ s ∈ Icc (s₁ - Δ) s₁, HasDerivAt (fun s => (φ s s₁ z).2)
        (G s (φ s s₁ z).1) s := fun s _ => (hfl.deriv s₁ z s).snd
    have hGb : ∀ s ∈ Icc (s₁ - Δ) s₁, ∀ x, ‖G s x‖ ≤ Eb := by
      intro s hs x
      have hsT : s ∈ Icc 0 T₀ := let h := hIcc s hs; ⟨h.1, h.2.trans ht⟩
      rw [hfl.field_eq s hsT]
      exact hEb s (hIcc s hs) x
    have hZA := lintegral_good_time_le (X := fun s => (φ s s₁ z₁).1) (V := fun s => (φ s s₁ z₁).2)
      (Y := fun s => (φ s s₁ z).1) (W := fun s => (φ s s₁ z).2)
      (aV := fun s => G s (φ s s₁ z₁).1) (bW := fun s => G s (φ s s₁ z).1) hle hp hr hΔE'
      hX hY hV hW (fun s hs => hGb s hs _) (fun s hs => hGb s hs _)
    rw [hfl.self] at hZA
    have hpt : ∀ s, Ψ s z = ENNReal.ofReal (f s₁ z) * ENNReal.ofReal
        (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := by
      intro s
      by_cases hz : φ s s₁ z ∈ pfSet₃ p r (Xf s) (Vf s)
      · have hz' : p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ := hz
        simp only [hΨ, hz, hz', and_self, ite_true]
        rw [← ENNReal.ofReal_mul (hf₁0 z), norm_sub_rev (φ s s₁ z₁).1]
      · have hz' : ¬ (p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖) := hz
        simp only [hΨ, hz, hz', ite_false, ENNReal.ofReal_zero, mul_zero]
    calc ∫⁻ s in Ioc (s₁ - Δ) s₁, Ψ s z = ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal (f s₁ z) *
          ENNReal.ofReal (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := lintegral_congr hpt
      _ = ENNReal.ofReal (f s₁ z) * ∫⁻ s in Ioc (s₁ - Δ) s₁, ENNReal.ofReal
          (if p ≤ ‖(φ s s₁ z).2‖ ∧ p ≤ ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖ ∧
          r / (‖(φ s s₁ z).2‖ ^ 2 * ‖(φ s s₁ z).2 - (φ s s₁ z₁).2‖) <
            ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ then ‖(φ s s₁ z).1 - (φ s s₁ z₁).1‖ ^ (-(2 : ℝ))
          else 0) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (f s₁ z) * ENNReal.ofReal (12 * ‖z.2‖ ^ 2 / r) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (hf₁0 z)]
  refine (lintegral_mono hstep3).trans ?_
  -- step 4: integrate in `z`
  have hkin := hfl.integrable_kinetic hfin hs₁T
  have hi : Integrable (fun z : Phase => f s₁ z * (12 * ‖z.2‖ ^ 2 / r)) := by
    refine (hkin.const_mul (12 / r)).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only; field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun z =>
    mul_nonneg (hf₁0 z) (by positivity))]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  have : ∫ z : Phase, f s₁ z * (12 * ‖z.2‖ ^ 2 / r) = (12 / r) * ∫ z : Phase, ‖z.2‖ ^ 2 * f s₁ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only; field_simp
  rw [this]
  unfold kineticEnergy
  field_simp
/-- Good set (H): along the characteristic `(X, V)(s) = φ s s₁ z₁`,
`∫_{s₁-Δ}^{s₁} ∫_{pfSet₃(s)} f_s |X(s) - y|^{-2} ≤ 12 KE(s₁) / r` if `Δ sup|E| ≤ p/8`. Hint: for
each `s` substitute `ζ = φ s s₁ z` (`measurePreserving`, `f_s ∘ φ_{s,s₁} = f_{s₁}`), swap
`ds dz` (`lintegral_lintegral_swap`); for fixed `z = (y, w)`, if `pfSet₃(s)` holds for some `s`
then `|u(s₁)| ≥ 3p/4`, `|u(s) - u(s₁)| ≤ p/4 ≤ |u(s₁)|/3`, `|W(s)| ≤ (8/7)|w|`, and on
`pfSet₃(s)` `|Y - X| ≥ δ := r / ((64/49)(4/3)|w|² |u(s₁)|)`; `intervalIntegral_inv_sq_le` gives
`≤ 6 (256/147) |w|² / r ≤ 12 |w|² / r`; integrate against `f_{s₁}`. -/
theorem IsVPFlowOn.integral_pfSet₃_le (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t Eb p r Δ s₁ : ℝ} (ht : t ≤ T₀)
    (hEb : ∀ s ∈ Icc 0 t, ∀ x, ‖selfField ω f s x‖ ≤ Eb) (hp : 0 < p) (hr : 0 < r)
    (hΔ : 0 ≤ Δ) (hΔE : Δ * Eb ≤ p / 8) (hs₁ : s₁ ∈ Icc Δ t) (z₁ : Phase) :
    ∫ s in (s₁ - Δ)..s₁, ∫ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
        f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ)) ≤ 12 * kineticEnergy f s₁ / r := by
  have hs₁T : s₁ ∈ Icc 0 T₀ := ⟨by linarith [hs₁.1], hs₁.2.trans ht⟩
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hIcc : ∀ s ∈ Ioc (s₁ - Δ) s₁, s ∈ Icc 0 T₀ := fun s hs =>
    ⟨by linarith [hs.1, hs₁.1], hs.2.trans (hs₁.2.trans ht)⟩
  set I : ℝ → ℝ := fun s => ∫ ζ in pfSet₃ p r (φ s s₁ z₁).1 (φ s s₁ z₁).2,
    f s ζ * ‖(φ s s₁ z₁).1 - ζ.1‖ ^ (-(2 : ℝ)) with hI
  have hKE0 : 0 ≤ kineticEnergy f s₁ := by
    unfold kineticEnergy
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) ((hfl.mass hfin hs₁T).1 z)
  have hB0 : 0 ≤ 12 * kineticEnergy f s₁ / r := by positivity
  rw [intervalIntegral.integral_of_le hle]
  by_cases hm : AEStronglyMeasurable I (volume.restrict (Ioc (s₁ - Δ) s₁))
  · have hI0 : 0 ≤ᵐ[volume.restrict (Ioc (s₁ - Δ) s₁)] I := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
      exact setIntegral_nonneg (measurableSet_pfSet₃ _ _ _ _) fun ζ _ =>
        mul_nonneg ((hfl.mass hfin (hIcc s hs)).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [integral_eq_lintegral_of_nonneg_ae hI0 hm]
    refine ENNReal.toReal_le_of_le_ofReal hB0 ?_
    refine le_trans ?_ (hfl.lintegral_pfSet₃_le hfin ht hEb hp hr hΔ hΔE hs₁ z₁)
    refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_)
    exact ofReal_setIntegral_le_lintegral (fun ζ =>
      mul_nonneg ((hfl.mass hfin (hIcc s hs)).1 ζ) (Real.rpow_nonneg (norm_nonneg _) _))
  · rw [integral_non_aestronglyMeasurable hm]
    exact hB0

/-- Velocity increment along a characteristic (L): `|V(s₁) - V(s₁ - Δ)| ≤ ∫ |E(s, X(s))| ds`.
Hint: `deriv`, `field_eq`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` on the velocity
component and `intervalIntegral.norm_integral_le_integral_norm`. -/
theorem IsVPFlowOn.norm_velocity_sub_le (hfl : IsVPFlowOn ω f fin T₀ G φ) {s₁ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (h0 : 0 ≤ s₁ - Δ) (hs₁ : s₁ ≤ T₀) (z : Phase) :
    ‖z.2 - (φ (s₁ - Δ) s₁ z).2‖ ≤ ∫ s in (s₁ - Δ)..s₁, ‖selfField ω f s (φ s s₁ z).1‖ := by
  have hle : s₁ - Δ ≤ s₁ := by linarith
  have hd : ∀ s, HasDerivAt (fun r => (φ r s₁ z).2) (G s (φ s s₁ z).1) s := fun s =>
    (hfl.deriv s₁ z s).snd
  have hcont : Continuous (fun s => G s (φ s s₁ z).1) := by
    have h1 : Continuous (fun s : ℝ => (φ s s₁ z)) :=
      hfl.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, s₁, z))
    exact hfl.field_continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, (φ s s₁ z).1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s₁ - Δ) (b := s₁)
    (fun s _ => hd s) (hcont.intervalIntegrable _ _)
  rw [hfl.self] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le hle] at hs
  rw [hfl.field_eq s ⟨by linarith [hs.1], by linarith [hs.2]⟩]

end Pfaffelmoser

/-- Pointwise split of the field over the three Pfaffelmoser sets (L-M):
`|E_s(X)| ≤ ∫ ρ_s(y)|X-y|^{-2} = Σᵢ ∫_{pfSetᵢ} f_s |X-y|^{-2}` (`norm_integral_le_integral_norm`,
`norm_coulombKernel_eq` with `|ω| = 1`, `integral_prod`; the three sets partition `Phase`,
`integral_union`). -/
theorem norm_selfField_le_split {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (f : ℝ → Phase → ℝ) (s : ℝ)
    (hf0 : ∀ z, 0 ≤ f s z) (hfi : Integrable (f s)) (p r : ℝ) (X V : Pos)
    (hint : Integrable (fun ζ : Phase => f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)))) :
    ‖selfField ω f s X‖ ≤ (∫ ζ in pfSet₁ p V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) +
      (∫ ζ in pfSet₂ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ))) +
      ∫ ζ in pfSet₃ p r X V, f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) := by
  set h : Phase → ℝ := fun ζ => f s ζ * ‖X - ζ.1‖ ^ (-(2 : ℝ)) with hh
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  have h0 : ∀ ζ, 0 ≤ h ζ := fun ζ => mul_nonneg (hf0 ζ) (Real.rpow_nonneg (norm_nonneg _) _)
  -- the field is bounded by the integral of `h`
  have hfield : ‖selfField ω f s X‖ ≤ ∫ ζ, h ζ := by
    have h1 : ‖selfField ω f s X‖ ≤ ∫ y, ‖spatialDensity f s y • coulombKernel ω (X - y)‖ :=
      norm_integral_le_integral_norm _
    refine h1.trans (le_of_eq ?_)
    have e : ∫ ζ : Phase, h ζ = ∫ x, ∫ y, h (x, y) := MeasureTheory.integral_prod h hint
    rw [e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hρ : 0 ≤ spatialDensity f s y := integral_nonneg fun v => hf0 _
    simp only [norm_smul, Real.norm_eq_abs, norm_coulombKernel_eq, hω1, one_mul,
      spatialDensity, hh]
    rw [abs_of_nonneg (integral_nonneg fun v => hf0 _), ← integral_mul_const]
  -- the three sets partition `Phase`
  have mw : Measurable fun ζ : Phase => ‖ζ.2‖ := by fun_prop
  have mu : Measurable fun ζ : Phase => ‖ζ.2 - V‖ := by fun_prop
  have my : Measurable fun ζ : Phase => ‖ζ.1 - X‖ := by fun_prop
  have mq : Measurable fun ζ : Phase => r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖) := by fun_prop
  have hm1 : MeasurableSet (pfSet₁ p V) := by
    unfold pfSet₁
    exact (measurableSet_lt mw measurable_const).union (measurableSet_lt mu measurable_const)
  have hm2 : MeasurableSet (pfSet₂ p r X V) := by
    unfold pfSet₂
    exact (measurableSet_le measurable_const mw).inter
      ((measurableSet_le measurable_const mu).inter (measurableSet_le my mq))
  have hm3 : MeasurableSet (pfSet₃ p r X V) := by
    unfold pfSet₃
    exact (measurableSet_le measurable_const mw).inter
      ((measurableSet_le measurable_const mu).inter (measurableSet_lt mq my))
  have hd12 : Disjoint (pfSet₁ p V) (pfSet₂ p r X V) := by
    rw [Set.disjoint_left]
    rintro ζ h1 ⟨h2, h3, -⟩
    rcases h1 with h1 | h1 <;> linarith
  have hd3 : Disjoint (pfSet₁ p V ∪ pfSet₂ p r X V) (pfSet₃ p r X V) := by
    rw [Set.disjoint_left]
    rintro ζ (h1 | ⟨-, -, h1⟩) ⟨h2, h3, h4⟩
    · rcases h1 with h1 | h1 <;> linarith
    · linarith
  have hu : pfSet₁ p V ∪ pfSet₂ p r X V ∪ pfSet₃ p r X V = Set.univ := by
    refine Set.eq_univ_of_forall fun ζ => ?_
    by_cases a : ‖ζ.2‖ < p
    · exact Or.inl (Or.inl (Or.inl a))
    by_cases b : ‖ζ.2 - V‖ < p
    · exact Or.inl (Or.inl (Or.inr b))
    push Not at a b
    by_cases c : ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)
    · exact Or.inl (Or.inr ⟨a, b, c⟩)
    · exact Or.inr ⟨a, b, not_le.1 c⟩
  have hi : ∀ S : Set Phase, IntegrableOn h S := fun S => hint.integrableOn
  have hsplit : ∫ ζ, h ζ = (∫ ζ in pfSet₁ p V, h ζ) + (∫ ζ in pfSet₂ p r X V, h ζ) +
      ∫ ζ in pfSet₃ p r X V, h ζ := by
    rw [← setIntegral_univ, ← hu, setIntegral_union hd3 hm3 (hi _) (hi _),
      setIntegral_union hd12 hm2 (hi _) (hi _)]
  rw [hsplit] at hfield
  exact hfield


end CoulombCutoff.Thp
