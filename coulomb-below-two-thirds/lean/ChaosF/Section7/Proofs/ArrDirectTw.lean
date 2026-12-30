module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import ChaosF.Section6.Proofs.CoarseScales

/-! # Conditional tail bound for the direct coarse kernel -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

private theorem arr_direct_tw_markov (μ : Measure Phase) (f : Phase → ℝ)
    (hf : Measurable f) (r M : ℝ) (hr : 0 < r)
    (hm : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) ≤ ENNReal.ofReal M) :
    μ {z | r ≤ f z} ≤ ENNReal.ofReal (M/r) := by
  have hsub : {z | r ≤ f z} ⊆ {z | ENNReal.ofReal r ≤ ENNReal.ofReal (f z)} :=
    fun _ hz => ENNReal.ofReal_le_ofReal hz
  rw [ENNReal.ofReal_div_of_pos hr]
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hm _))

private theorem arr_direct_tw_scalar (N : ℕ) (hn : 2 ≤ N) (m : ℝ) (hm : 0 ≤ m) :
    8*1*m*(Real.logb 2 (1/scRf N)+2)+1 ≤ (32*max 0 m+1)*logScale N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,hlogR⟩ := coarse_scale_bounds N hn
  rw [max_eq_right hm]
  have hR := mul_le_mul_of_nonneg_left
    (show Real.logb 2 (1/scRf N)+2 ≤ 4*logScale N by linarith only [hlog,hlogR]) hm
  linarith only [hR,hlog]

theorem arr_direct_tw (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ r : ℝ, 0 < r →
      MeasurableSet {w : Phase × Phase | r ≤ coarseB F N s w.1 w.2} ∧
      ∀ x, RepulsiveChaos.markLaw F.E.f s {z | r ≤ coarseB F N s x z} ≤
        ENNReal.ofReal (C*logScale N*charge N*scTau N^2/r) := by
  obtain ⟨N₀,hwin⟩ := arr_probe_window P Bs T pad Cf cf
  let M := max 0 (coarseMassK Cf cf)
  let C := 32*M+1
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨C, by dsimp [C]; positivity, N₀, ?_⟩
  intro F N s hN h r hr
  have hpad := (hwin F N s hN h).1
  have hmeas := (coarseBC_meas s P Bs T pad Cf cf h hpad).1
  refine ⟨measurableSet_le measurable_const hmeas, ?_⟩
  intro x
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1], by linarith [h.ok.stop,h.mem.2]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s hs).1
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by simp [μ]
  have hmean := coarseB_mean s P Bs T pad Cf cf h hpad μ 1 zero_le_one hμ x
  have hscalar := arr_direct_tw_scalar N h.two (coarseMassK Cf cf)
    (coarseMassK_nonneg Cf cf h.env.data.C_pos.le)
  have hmn : (∫⁻ z, ENNReal.ofReal (coarseB F N s x z) ∂μ) ≤
      ENNReal.ofReal (C*logScale N*charge N*scTau N^2) := by
    refine hmean.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show C*logScale N*charge N*scTau N^2 = (charge N*scTau N^2)*(C*logScale N) by ring]
    exact mul_le_mul_of_nonneg_left hscalar (by unfold charge; positivity)
  exact arr_direct_tw_markov μ (coarseB F N s x) (hmeas.of_uncurry_left (x := x))
    r (C*logScale N*charge N*scTau N^2) hr hmn

end ChaosF.Proofs
