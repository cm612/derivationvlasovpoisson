module

public import VPFPChaos.Hierarchy.Flux
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Group D1, G2, P3: lemmas on the norm `Y_k` (blueprint `HIERARCHY.md`)

* `Ynorm_mono` (D1): `Y_k` is monotone in the measure, for measures `μ ≤ μ'` with `μ' ≪ dz`;
* `Ynorm_iSup_le` (G2, monotone limit): an increasing sequence of measures with `Y_k` bounded by `B`
  has a limit `μ ≪ dz` with `Y_k(μ) ≤ B`;
* `dual_estimate` (P3, `eq:dual`): Hölder's inequality between the density and the weight `w_k`.

**Statement issue.** `Ynorm` is built from `Measure.rnDeriv μ volume`, which is the Radon-Nikodym density only when
`HaveLebesgueDecomposition μ volume` holds. Mathlib provides this for s-finite `μ`
(`Measure.haveLebesgueDecomposition_of_sigmaFinite`), and the blueprint statements have no finiteness hypothesis.
The three results are therefore stated with `SFinite` hypotheses on the measures whose densities occur (all such
measures in the application are finite); the blueprint names carry these corrected statements.

Main declarations: `Ynorm_mono`, `Ynorm_iSup_le`, `dual_estimate`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal
open VPFPChaos

/-- The density of an absolutely continuous measure integrates back to it on measurable sets. -/
theorem lintegral_rnDeriv_restrict {k : ℕ} (μ : Measure (Fin k → Phase)) [SFinite μ]
    (hμ : μ ≪ volume) {s : Set (Fin k → Phase)} (hs : MeasurableSet s) :
    ∫⁻ x in s, μ.rnDeriv volume x ∂volume = μ s := by
  rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq _ _ hμ]

variable (I : Interaction) (N : ℕ)

/-- **Monotonicity of `Y_k`** (paper D1, `Ynorm_mono`): `μ ≤ μ' ≪ dz` implies `Y_k(μ) ≤ Y_k(μ')`. -/
theorem Ynorm_mono {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {μ μ' : Measure (Fin k → Phase)} [SFinite μ]
    [SFinite μ'] (hle : μ ≤ μ') (hμ' : μ' ≪ volume) :
    Ynorm I N hk l0 κ t μ ≤ Ynorm I N hk l0 κ t μ' := by
  have hμ : μ ≪ volume := (Measure.absolutelyContinuous_of_le hle).trans hμ'
  have hae : μ.rnDeriv volume ≤ᵐ[volume] μ'.rnDeriv volume := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (fun s hs _ => ?_)
    rw [lintegral_rnDeriv_restrict μ hμ hs, lintegral_rnDeriv_restrict μ' hμ' hs]
    exact (Measure.le_iff'.1 hle) s
  unfold Ynorm
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with z hz
  gcongr

/-- **Monotone limit** (paper G2, `Ynorm_iSup_le`): if `μ_n ≪ dz` increase to `μ` (setwise), and
`Y_k(μ_n) ≤ B`, then `μ ≪ dz` and `Y_k(μ) ≤ B`. The densities `rnDeriv μ_n` increase a.e. to `rnDeriv μ`
(they are identified by their integrals over measurable sets), and `Y_k` is a lower-semicontinuous
monotone limit (`lintegral_iSup'`, `ENNReal.iSup_rpow_of_pos`). -/
theorem Ynorm_iSup_le {I : Interaction} {N : ℕ} {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ)
    (μs : ℕ → Measure (Fin k → Phase)) [∀ n, SFinite (μs n)]
    (hmono : Monotone μs) (hac : ∀ n, μs n ≪ volume) (μ : Measure (Fin k → Phase)) [SFinite μ]
    (hlim : ∀ s, MeasurableSet s → μ s = ⨆ n, μs n s) {B : ℝ≥0∞} (hB : ∀ n, Ynorm I N hk l0 κ t (μs n) ≤ B) :
    μ ≪ volume ∧ Ynorm I N hk l0 κ t μ ≤ B := by
  have hμac : μ ≪ volume := by
    intro s hs
    have hm := measurableSet_toMeasurable volume s
    have h0 : volume (toMeasurable volume s) = 0 := by
      rw [measure_toMeasurable]
      exact hs
    have hμ0 : μ (toMeasurable volume s) = 0 := by
      rw [hlim _ hm]
      exact nonpos_iff_eq_zero.1 (iSup_le fun n => (hac n h0).le)
    exact measure_mono_null (subset_toMeasurable _ _) hμ0
  refine ⟨hμac, ?_⟩
  have hdens_mono : ∀ᵐ x ∂volume, ∀ n, (μs n).rnDeriv volume x ≤ (μs (n + 1)).rnDeriv volume x := by
    rw [ae_all_iff]
    intro n
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (fun s hs _ => ?_)
    rw [lintegral_rnDeriv_restrict _ (hac n) hs, lintegral_rnDeriv_restrict _ (hac (n + 1)) hs]
    exact (Measure.le_iff'.1 (hmono (Nat.le_succ n))) s
  have hset : ∀ s, MeasurableSet s → ∫⁻ x in s, (⨆ n, (μs n).rnDeriv volume x) ∂volume = μ s := by
    intro s hs
    calc ∫⁻ x in s, (⨆ n, (μs n).rnDeriv volume x) ∂volume
        = ⨆ n, ∫⁻ x in s, (μs n).rnDeriv volume x ∂volume :=
          lintegral_iSup' (μ := volume.restrict s)
            (fun n => (Measure.measurable_rnDeriv _ _).aemeasurable)
            (ae_restrict_of_ae (hdens_mono.mono fun x hx => monotone_nat_of_le_succ hx))
      _ = ⨆ n, μs n s := iSup_congr fun n => lintegral_rnDeriv_restrict _ (hac n) hs
      _ = μ s := (hlim s hs).symm
  have hdens_eq : μ.rnDeriv volume =ᵐ[volume] fun x => ⨆ n, (μs n).rnDeriv volume x :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (Measurable.iSup fun n => Measure.measurable_rnDeriv _ _)
      (fun s hs _ => by rw [lintegral_rnDeriv_restrict μ hμac hs, hset s hs])
  have hfun : ∀ᵐ z ∂volume, (μ.rnDeriv volume z) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) =
      ⨆ n, ((μs n).rnDeriv volume z) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) := by
    filter_upwards [hdens_eq] with z hz
    rw [hz, ENNReal.iSup_rpow_of_pos (by norm_num : (0:ℝ) < 256), ENNReal.iSup_mul]
  have hwm : Measurable (fun z : Fin k → Phase => ENNReal.ofReal (wk I N hk l0 κ t z)) :=
    ENNReal.measurable_ofReal.comp (measurable_wk I N hk l0 κ t)
  unfold Ynorm
  rw [lintegral_congr_ae hfun, lintegral_iSup']
  · exact iSup_le fun n => hB n
  · intro n
    exact (((Measure.measurable_rnDeriv _ _).pow_const _).mul hwm).aemeasurable
  · filter_upwards [hdens_mono] with z hz
    refine monotone_nat_of_le_succ fun n => ?_
    gcongr
    exact hz n

/-- **`eq:dual`** (paper P3): for `h ≥ 0` measurable and `μ ≪ dz`, `∫ h dμ ≤ Y_k(μ)^{1/256} (∫ h^{256/255} w_k^{-1/255})^{255/256}`
(Hölder with the factorisation `h g = (h w^{-1/256})(g w^{1/256})`, `w_k > 0`). -/
theorem dual_estimate (I : Interaction) (N : ℕ) [NeZero N] {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ)
    (μ : Measure (Fin k → Phase)) [SFinite μ] (hμ : μ ≪ volume) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂μ ≤ (Ynorm I N hk l0 κ t μ) ^ (1 / (256 : ℝ)) *
      (∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by
  have hwm : Measurable (fun z : Fin k → Phase => ENNReal.ofReal (wk I N hk l0 κ t z)) :=
    ENNReal.measurable_ofReal.comp (measurable_wk I N hk l0 κ t)
  have hw0 : ∀ z : Fin k → Phase, ENNReal.ofReal (wk I N hk l0 κ t z) ≠ 0 := fun z =>
    (ENNReal.ofReal_pos.2 (wk_pos I N hk l0 κ t z)).ne'
  have hwtop : ∀ z : Fin k → Phase, ENNReal.ofReal (wk I N hk l0 κ t z) ≠ ⊤ := fun z =>
    ENNReal.ofReal_ne_top
  have hgm : Measurable (μ.rnDeriv volume) := Measure.measurable_rnDeriv _ _
  have hL : ∫⁻ z, h z ∂μ = ∫⁻ z, (μ.rnDeriv volume * h) z := by
    have := lintegral_withDensity_eq_lintegral_mul volume hgm hm
    rwa [Measure.withDensity_rnDeriv_eq _ _ hμ] at this
  have hpq : Real.HolderConjugate (256 / 255 : ℝ) 256 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hpt : ∀ z, (μ.rnDeriv volume * h) z =
      (h z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ))) *
        (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ)) := by
    intro z
    have hcancel : ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ)) *
        ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ) = 1 := by
      rw [← ENNReal.rpow_add _ _ (hw0 z) (hwtop z)]
      norm_num
    simp only [Pi.mul_apply]
    calc μ.rnDeriv volume z * h z
        = μ.rnDeriv volume z * h z * (ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ)) *
            ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ)) := by rw [hcancel, mul_one]
      _ = _ := by ring
  have hF : ∀ z, (h z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ))) ^ (256 / 255 : ℝ) =
      h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ)) := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hG : ∀ z, (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ)) ^ (256 : ℝ) =
      μ.rnDeriv volume z ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
    norm_num
  have hYeq : ∫⁻ z, (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ)) ^ (256 : ℝ)
      = Ynorm I N hk l0 κ t μ := by
    unfold Ynorm
    exact lintegral_congr fun z => hG z
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    (f := fun z => h z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ)))
    (g := fun z => μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (1 / 256 : ℝ))
    (hm.mul (hwm.pow_const _)).aemeasurable (((hgm.mul (hwm.pow_const _)))).aemeasurable
  have hF' : ∫⁻ z, (h z * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 256 : ℝ))) ^ (256 / 255 : ℝ) =
      ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ)) :=
    lintegral_congr hF
  rw [hF', hYeq, show (1 : ℝ) / (256 / 255) = 255 / 256 by norm_num] at hHolder
  rw [hL, lintegral_congr hpt]
  exact hHolder.trans (le_of_eq (mul_comm _ _))

end VPFPChaos.Hierarchy
