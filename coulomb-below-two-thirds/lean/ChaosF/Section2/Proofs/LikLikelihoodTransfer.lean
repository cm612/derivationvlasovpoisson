module

public import ChaosF.Section2.Proofs.LikStopTimeFacts

/-! # Part F, Section 2: change of density before the stopping time (`Coulomb-739.tex` L425-427, node F-L3)

Proof of `likelihood_transfer`.  Change variables by the volume preserving flow `Φ_t`: on `{t ≤ σ}` the density of
`F_N(0)` pulled back by `Φ_{-t}` is `F_N(t,·) = e^{Λ_t} G_t` with `Λ_t ≤ H` (`stopTime_facts`), so the mass of the event is at
most `e^H` times the `G_t`-mass of its image.  A non-measurable `A` is replaced by `toMeasurable (productLaw f t N) A`.
Helper prefix `lk_lt_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open ChaosF.BarrierProofs

/-- The pointwise density bound on good configurations: if `Λ_t(Z) ≤ H` for `Z = Φ_{-t} Y` and `Y ∈ A`, the initial density at
`Z` is at most `e^H` times the reference density at `Y`. -/
lemma lk_lt_density_bound {T pad C c H : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {K : Pos → Pos}
    {N : ℕ} (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {Y : Config N} (hY : Y ∈ General.goodInitial K)
    (hΛ : General.likelihood K f t (General.flow K (-t) Y) ≤ H) :
    ∏ i, f 0 (General.flow K (-t) Y i) ≤ Real.exp H * ∏ i, f t (Y i) := by
  have hZ : General.flow K (-t) Y ∈ General.goodInitial K := bf_flow_good hY (-t)
  have hfl : General.flow K t (General.flow K (-t) Y) = Y := by
    rw [hgrp, add_neg_cancel, bf_flow_zero]
  have hL : General.likelihood K f t (General.flow K (-t) Y) =
      Real.log (∏ i, f 0 (General.flow K (-t) Y i)) - Real.log (∏ i, f t (Y i)) := by
    unfold General.likelihood
    rw [if_pos hZ, hfl]
    unfold General.particleDensity
    rw [if_pos hY]
    rfl
  have ha : 0 < ∏ i, f 0 (General.flow K (-t) Y i) :=
    Finset.prod_pos fun i _ => hf.positive 0 ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩ _
  have hb : 0 < ∏ i, f t (Y i) :=
    Finset.prod_pos fun i _ => hf.positive t ht _
  have hlog : Real.log (∏ i, f 0 (General.flow K (-t) Y i)) ≤ Real.log (Real.exp H * ∏ i, f t (Y i)) := by
    rw [Real.log_mul (Real.exp_pos H).ne' hb.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff ha (mul_pos (Real.exp_pos H) hb)).mp hlog

/-- **F-L3**, change of density at a fixed time (L425-427): an event of probability `m` under `G_t = f_t^{⊗N}` has probability at most `e^{H} m` for
`Z(t)` on `{t ≤ σ}`. -/
theorem likelihood_transfer_proof {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c H : ℝ} (hH : 0 < H) {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) (A : Set (Config N)) :
    productLaw f 0 N {Z | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A} ≤
      ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
  have hfl := bf_flow_general K hK N hN
  have hgm : MeasurableSet (General.goodInitial (N := N) K) := hfl.1
  have hnull : volume (General.goodInitial (N := N) K)ᶜ = 0 := hfl.2.1
  have hgrp := hfl.2.2.2.2.1
  have hpres := hfl.2.2.2.2.2
  have hσm := (stopTime_facts_proof hK hH hf hN).1
  have hσb := (stopTime_facts_proof hK hH hf hN).2.2.1
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have htP : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hm0 : Measurable (f 0) := (lk_sp_slice_cont hf hmem0).measurable
  have hmt : Measurable (f t) := (lk_sp_slice_cont hf htP).measurable
  have hP0 : productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hm0
  have hPt : productLaw f t N = volume.withDensity (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
    CoulombCutoff.initialLaw_eq_withDensity hmt
  -- the measurable enlargement of `A`
  set A' := toMeasurable (productLaw f t N) A with hA'def
  have hA'm : MeasurableSet A' := measurableSet_toMeasurable _ _
  have hAA' : productLaw f t N A = productLaw f t N A' := (measure_toMeasurable A).symm
  have hmeasS : MeasurableSet {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} :=
    (measurableSet_le measurable_const hσm).inter ((lk_sp_flow_meas hK hN t) hA'm)
  have hsub : {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A} ⊆
      {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} :=
    fun Z hZ => ⟨hZ.1, subset_toMeasurable _ _ hZ.2⟩
  set g0 : Config N → ENNReal := fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i)) with hg0
  set S' := {Z : Config N | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A'} with hS'
  have hg0m : Measurable g0 :=
    Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hm0).comp (measurable_pi_apply i)
  have hFm : Measurable (S'.indicator g0) := hg0m.indicator hmeasS
  -- change of variables
  have hcov : productLaw f 0 N S' = ∫⁻ Y, S'.indicator g0 (General.flow K (-t) Y) ∂volume := by
    rw [hP0, withDensity_apply _ hmeasS, ← lintegral_indicator hmeasS,
      ← (hpres (-t)).lintegral_comp hFm]
  -- pointwise bound, almost everywhere
  have hae : ∀ᵐ Y ∂(volume : Measure (Config N)),
      S'.indicator g0 (General.flow K (-t) Y) ≤
        A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y := by
    have hgood : ∀ᵐ Y ∂(volume : Measure (Config N)), Y ∈ General.goodInitial K := ae_iff.mpr hnull
    filter_upwards [hgood] with Y hY
    by_cases hc : t ≤ General.stopTime K f T H (General.flow K (-t) Y) ∧
        General.flow K t (General.flow K (-t) Y) ∈ A'
    · have hfl : General.flow K t (General.flow K (-t) Y) = Y := by
        rw [hgrp, add_neg_cancel, bf_flow_zero]
      have hYA : Y ∈ A' := hfl ▸ hc.2
      have hmemS : General.flow K (-t) Y ∈ S' := hc
      rw [indicator_of_mem hmemS, indicator_of_mem hYA]
      have hΛ : General.likelihood K f t (General.flow K (-t) Y) ≤ H := hσb _ t ⟨ht.1, hc.1⟩
      have hb := lk_lt_density_bound hf hgrp htP hY hΛ
      have e1 : ∏ i, ENNReal.ofReal (f 0 (General.flow K (-t) Y i)) =
          ENNReal.ofReal (∏ i, f 0 (General.flow K (-t) Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive 0 hmem0 _).le).symm
      have e2 : ∏ i, ENNReal.ofReal (f t (Y i)) = ENNReal.ofReal (∏ i, f t (Y i)) :=
        (ENNReal.ofReal_prod_of_nonneg fun i _ => (hf.positive t htP _).le).symm
      show ∏ i, ENNReal.ofReal (f 0 (General.flow K (-t) Y i)) ≤
        ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))
      rw [e1, e2, ← ENNReal.ofReal_mul (Real.exp_pos H).le]
      exact ENNReal.ofReal_le_ofReal hb
    · have hmemS : General.flow K (-t) Y ∉ S' := hc
      rw [indicator_of_notMem hmemS]
      exact zero_le
  calc productLaw f 0 N {Z | t ≤ General.stopTime K f T H Z ∧ General.flow K t Z ∈ A}
      ≤ productLaw f 0 N S' := measure_mono hsub
    _ = ∫⁻ Y, S'.indicator g0 (General.flow K (-t) Y) ∂volume := hcov
    _ ≤ ∫⁻ Y, A'.indicator (fun Y => ENNReal.ofReal (Real.exp H) * ∏ i, ENNReal.ofReal (f t (Y i))) Y ∂volume :=
        lintegral_mono_ae hae
    _ = ENNReal.ofReal (Real.exp H) * productLaw f t N A := by
        have hgtm : Measurable (fun Y : Config N => ∏ i, ENNReal.ofReal (f t (Y i))) :=
          Finset.measurable_prod _ fun i _ => (ENNReal.measurable_ofReal.comp hmt).comp (measurable_pi_apply i)
        rw [hAA', lintegral_indicator hA'm, lintegral_const_mul _ hgtm, hPt, withDensity_apply _ hA'm]

end ChaosF.Proofs
