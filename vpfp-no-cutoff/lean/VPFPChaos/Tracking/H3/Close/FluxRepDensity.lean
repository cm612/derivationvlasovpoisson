module

public import VPFPChaos.Tracking.H3.Close.FluxRepPath
public import VPFPChaos.Tracking.H3.Close.FinDensityRep
public import VPFPChaos.Tracking.H3.Close.FiniteDensity
public import VPFPChaos.Tracking.H3.Close.FiniteWeight
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.FluxH3

/-!
# Flux representation: density integrability and `c`-part construction

Support-measure finiteness and integrability of the stopped density, the
weighted-measure integral conversion, and the vector Radon--Nikodym `c`-part
density of the H3 flux.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support
open VPFPChaos.Tracking.F1
open VPFPChaos.Tracking.F3

namespace VPFPChaos.Tracking.H3Close

/-- The compact stopped support has finite Lebesgue measure. -/
lemma trkH3M_support_volume_lt_top (N : ℕ) (m : ℝ) (l : ℕ) :
    (volume : Measure (Fin l → Phase)) (trkH3Fin_support N m l) < ⊤ := by
  let B : Set Phase := trkH3Fin_box N m
  let BL : Set (Fin l → Phase) := Set.univ.pi fun _ : Fin l => B
  have hBvol_lt : (volume : Measure Phase) B < ⊤ := by
    dsimp [B, trkH3Fin_box]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hBL_vol_lt : (volume : Measure (Fin l → Phase)) BL < ⊤ := by
    have hvolBL : (volume : Measure (Fin l → Phase)) BL = (volume B) ^ l := by
      dsimp [BL]
      change (Measure.pi fun _ : Fin l => (volume : Measure Phase))
          (Set.univ.pi fun _ => B) = _
      rw [Measure.pi_pi]
      simp
    rw [hvolBL]
    exact ENNReal.pow_lt_top hBvol_lt
  have hS_subset : trkH3Fin_support N m l ⊆ BL := fun z hz i _ => hz.1 i
  exact lt_of_le_of_lt (measure_mono hS_subset) hBL_vol_lt

/-- The stopped density `trkH3_hdens` is integrable against Lebesgue measure. -/
lemma trkH3M_hdens_integrable
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 : ℝ} {b : ℝ} {L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    Integrable (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)
      (volume : Measure (Fin l → Phase)) := by
  classical
  obtain ⟨D, hDne, _hle, _hfin, hdens_le, hdens_zero⟩ :=
    trkH3Fin_density_bound (M0 := M0) (L0 := L0) hT hm hκ hφ hL0pos hN hrange
      hD hnlow hZ ht hB mfun hs hl hα
  have hdens_le_real : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z ≤ D.toReal := by
    filter_upwards [hdens_le] with z hz
    unfold trkH3_hdens
    exact ENNReal.toReal_mono hDne hz
  have hdens_zero_real : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∉ trkH3Fin_support N m l →
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z = 0 := by
    filter_upwards [hdens_zero] with z hz hnot
    unfold trkH3_hdens
    rw [hz hnot]
    simp
  have hmeas : Measurable (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s
  have hnn : ∀ z, 0 ≤ trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z :=
    fun z => trkSupport_trkH3_hdens_nonneg φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z
  have hSmeas : MeasurableSet (trkH3Fin_support N m l) :=
    trkH3Fin_support_measurable N m l
  have hSvol := trkH3M_support_volume_lt_top N m l
  have hlint_le : (∫⁻ z : Fin l → Phase,
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z))
      ≤ ENNReal.ofReal D.toReal * volume (trkH3Fin_support N m l) := by
    calc (∫⁻ z : Fin l → Phase,
          ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z))
        ≤ ∫⁻ z : Fin l → Phase,
            (trkH3Fin_support N m l).indicator (fun _ => ENNReal.ofReal D.toReal) z := by
          refine lintegral_mono_ae ?_
          filter_upwards [hdens_le_real, hdens_zero_real] with z hz_le hz_zero
          by_cases hzS : z ∈ trkH3Fin_support N m l
          · rw [Set.indicator_of_mem hzS]
            exact ENNReal.ofReal_le_ofReal hz_le
          · rw [Set.indicator_of_notMem hzS, hz_zero hzS]
            simp
      _ = ENNReal.ofReal D.toReal * volume (trkH3Fin_support N m l) := by
          rw [lintegral_indicator hSmeas (fun _ => ENNReal.ofReal D.toReal), setLIntegral_const]
  have hlin_lt : (∫⁻ z : Fin l → Phase,
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)) < ⊤ :=
    lt_of_le_of_lt hlint_le
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) hSvol)
  exact trkH3_m6_integrable_of_lintegral_ofReal_ne_top hmeas hnn hlin_lt.ne

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- Integral against the weighted sample measure rewritten as an integral of the
real weight against `sampleLaw`. -/
lemma trkH3M_integral_muw
    {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {hk : k ≤ n} {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hwt : AEMeasurable (fun ω : Config n × Noise n =>
        trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
      (sampleLaw n fIn W))
    (g : Config n × Noise n → ℝ) :
    (∫ ω, g ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) =
      ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
        ∂(sampleLaw n fIn W) := by
  unfold trkH3_m6_μw
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (f := fun ω => ENNReal.ofReal
      (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
    (ENNReal.measurable_ofReal.comp_aemeasurable hwt)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hnn : 0 ≤ trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω :=
    trkH3_m6_weight_nonneg φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  change (ENNReal.ofReal
    (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)).toReal •
      g ω = trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- Construction of the `c`-part density of the H3 flux for a jointly measurable
path: a measurable vector field bounded by `B h_k`, whose pairing against every
bounded measurable test field equals the sample-space integral of the `c`-flux. -/
lemma trkH3M_c_density_exists
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 : ℝ} {b : ℝ} {L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlow : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    (hZmeas : Measurable (Function.uncurry Z))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    ∃ Jc : Fin k → (Fin k → Phase) → Pos,
      (∀ i, Measurable (Jc i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ Y : Fin k → (Fin k → Phase) → Pos,
        (∀ i, Measurable (Y i)) →
        (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
            ∂(volume : Measure (Fin k → Phase))) =
          ∫ ω, ∑ i : Fin k, inner ℝ
              (trkH3_m6_fluxC φ N E k Z s hk ω i)
              (Y i (fun l : Fin k => Z ω s (Fin.castLE hk l)))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  haveI : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    haveI hPh : SigmaFinite (volume : Measure Phase) := by
      change SigmaFinite ((volume : Measure Pos).prod (volume : Measure Pos))
      infer_instance
    infer_instance
  have hwt : AEMeasurable (fun ω : Config n × Noise n =>
      trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
      (sampleLaw n fIn W) :=
    trkH3_weight_aemeasurable (φ := φ) hφ hT hm hκ hN hL0pos hrange hnlow hD hZ
      hk hB ht hs
  have hwt_ofReal : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      (sampleLaw n fIn W) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hwt
  have hμwfin : trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      Set.univ ≠ ⊤ :=
    trkH3_m6_μw_univ_ne_top (φ := φ) (b := b) (M0 := M0) (E := E) (n := n)
      hT hN hL0pos hrange hnlow hD hk hB ht hs
  haveI : IsFiniteMeasure (trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s) := ⟨lt_top_iff_ne_top.mpr hμwfin⟩
  have hdens_rep := trkH3Fin_hk_density_rep (M0 := M0) (b := b) (L0 := L0) hT hm hκ
    hφ hL0pos hN hrange hD hnlow hZ ht hB mfun hs hk hα
  have hproj_meas : Measurable (fun ω : Config n × Noise n =>
      fun i : Fin k => Z ω s (Fin.castLE hk i)) :=
    trkH3M_proj_measurable hk hZmeas s
  have hc_meas : ∀ (i : Fin k) (r : Fin 3),
      Measurable (fun ω : Config n × Noise n =>
        (trkH3_m6_fluxC φ N E k Z s hk ω i).ofLp r) :=
    trkH3M_fluxC_measurable (φ := φ) hφ hN1 hD.E_smooth.continuous hk hZmeas s
  have hB_nn : 0 ≤ trkH3_B b N :=
    mul_nonneg (trkSupport_trkH3_a_pos hN1).le (Real.exp_pos _).le
  have hchi_ae : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s), trkH3_chi φ m N b M0 T E (Z ω) s = 1 :=
    trkH3_m6_muW_chi_ae (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) (n := n) (k := k) hk (α := α) (u := u) (Gfun := Gfun)
      (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s) hwt_ofReal
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hc_bound : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun
      fIn W Z t s), ∀ i : Fin k,
      ‖trkH3_m6_fluxC φ N E k Z s hk ω i‖ ≤ trkH3_B b N := by
    filter_upwards [hchi_ae] with ω hchi i
    unfold trkH3_m6_fluxC
    exact trkH3Close_c_bound_of_chi (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (Z := Z ω) hsT hchi (Fin.castLE hk i)
  obtain ⟨Jc, hJc_meas, hJc_bound, hJc_pair⟩ :=
    VPFPChaos.Tracking.M6.trkH3_flux_vector_density_exists
      (μ := trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      (φ := fun ω (i : Fin k) => Z ω s (Fin.castLE hk i)) hproj_meas
      (trkSupport_trkH3_hdens_nonneg φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      (trkSupport_trkH3_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s)
      hdens_rep
      (F := fun ω i => trkH3_m6_fluxC φ N E k Z s hk ω i) hc_meas hB_nn hc_bound
  exact ⟨Jc, hJc_meas, hJc_bound, hJc_pair⟩

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- The exterior-flux density is measurable as a `Pos`-valued map. -/
lemma trkH3M_fluxExt_vec_measurable
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {n k : ℕ} (hk : k ≤ n) {Z : Config n × Noise n → ℝ → Config n}
    (hZ : Measurable (Function.uncurry Z)) (s : ℝ) (i : Fin k) :
    Measurable (fun ω : Config n × Noise n =>
      trkH3_m6_fluxExt φ N k Z s hk ω i) := by
  have hpi : Measurable (fun ω : Config n × Noise n => fun r : Fin 3 =>
      (trkH3_m6_fluxExt φ N k Z s hk ω i).ofLp r) :=
    measurable_pi_iff.2 fun r =>
      trkH3M_fluxExt_measurable (φ := φ) hφ hN hk hZ s i r
  exact (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp hpi

end VPFPChaos.Tracking.H3Close
