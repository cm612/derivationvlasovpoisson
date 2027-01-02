module

public import VPFPChaos.Tracking.H2.Close.AsmRate2
public import VPFPChaos.Tracking.H2.Close.AsmTransfer

/-!
# H2 closing, Asm5b: the `hk`-marginal as a killed integral

The weight `trkH2_weight` agrees, on paths that are not yet stopped, with the measurable
killed weight `trkH2a_wR`. Hence the density in `trkH2_hk` may be replaced by `trkH2a_wR` and the
marginal integral becomes the killed integral over the sample space.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- The measurable killed weight: `exp(-A_q)` times the exponential of the external potential
at the regular configuration, on the event `{q < ζ}`; zero otherwise. -/
noncomputable def trkH2a_wR (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (k : ℕ)
    (Gfun : ℝ → Phase → Pos) (α t q : ℝ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ)
    (p : Config n × Noise n) : ℝ :=
  if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
    Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
      Real.exp (α * trkH2_extPhi k u mfun t q (trkH2a_R N n hN0 hn ν hν p q.toNNReal))
  else 0

/-- On paths whose stopping behaviour is as in the stopped system, the weight equals `trkH2a_wR`. -/
lemma trkH2a_weight_eq_wR {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} {E : ℝ → Pos → Pos} {n : ℕ}
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : k ≤ n) {α t q : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {Z : Config n × Noise n → ℝ → Config n} (hq0 : 0 ≤ q) (hqt : q ≤ t) (htT : t ≤ T)
    (ω : Config n × Noise n)
    (hω : ∀ s ∈ Icc (0 : ℝ) T,
      (trkH2_chi φ m N b M0 T E (Z ω) s = 1 ↔
          ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) ∧
        (ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω →
          Z ω s = trkH2a_R N n hN0 hn ν hν ω s.toNNReal)) :
    trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω =
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω := by
  unfold trkH2a_wR
  have hqT : q ∈ Icc (0 : ℝ) T := ⟨hq0, hqt.trans htT⟩
  by_cases hlt : ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω
  · rw [if_pos hlt]
    have hchi : trkH2_chi φ m N b M0 T E (Z ω) q = 1 := ((hω q hqT).1).mpr hlt
    have hZq : Z ω q = trkH2a_R N n hN0 hn ν hν ω q.toNNReal := (hω q hqT).2 hlt
    have hA : trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q ω
        = α * ∫ r in (0 : ℝ)..q, ∑ j : Fin n,
            inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j) (Gfun r (Z ω r j)) := by
      rw [← intervalIntegral.integral_const_mul]
      unfold trkH2a_A
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hq0] at hr
      obtain ⟨hr0, hrq⟩ := hr
      have hlive : (r.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
        have hle : (r.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal q :=
          ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hrq)
        exact lt_of_le_of_lt hle hlt
      have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr0, hrq.trans (hqt.trans htT)⟩
      have hZr : Z ω r = trkH2a_R N n hN0 hn ν hν ω r.toNNReal := (hω r hrT).2 hlive
      have hc := fun j => trkH2a_c_congr (φ := φ) (N := N) (E := E) (Z ω)
        (fun _ => trkH2a_R N n hN0 hn ν hν ω r.toNNReal) r hZr j
      have hlive' : live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) r := hlive
      show (if live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω) r then
          trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t r.toNNReal ω else 0)
        = α * ∑ j : Fin n, inner ℝ (trkH2_c φ (trkH2_a N) N E (Z ω) r j)
            (Gfun r (Z ω r j))
      rw [if_pos hlive', trkH2a_cQ_of_live hr0 (hrq.trans hqt) ω hlive]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, hZr]
    unfold trkH2_weight
    rw [hchi, one_mul, hZq, hA]
    unfold trkH2_extPhi
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [if_neg hlt]
    have hchi0 : trkH2_chi φ m N b M0 T E (Z ω) q = 0 := by
      by_cases hτ : q < trkH2_tau φ m N b M0 T E (Z ω)
      · exact absurd (((hω q hqT).1).mp (by unfold trkH2_chi; rw [if_pos hτ])) hlt
      · unfold trkH2_chi; rw [if_neg hτ]
    unfold trkH2_weight
    rw [hchi0, zero_mul]

/-- Asm5b: the `k`-particle marginal `trkH2_hk` tested against a continuous `g` equals the killed
integral over the sample space of `g` composed with the regular configuration. -/
theorem trkH2a_hk_integral {φ : Pos → ℝ} {m b M0 T : ℝ} {N : ℕ} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {n : ℕ} (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (htT : t ≤ T) {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH2_Backward ν t E u Gfun) (ht : 0 < t)
    {k : ℕ} (hk : k ≤ n) {α : ℝ} {mfun : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hqt : q ≤ t)
    (g : (Fin k → Phase) → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂(trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t q)
      = ∫ p, (if ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          Real.exp (-(trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q p)) *
            (Real.exp (α * trkH2_extPhi k u mfun t q
                (trkH2a_R N n hN0 hn ν hν p q.toNNReal)) *
              g (trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p q.toNNReal)))
        else 0) ∂(sampleLaw n fIn W) := by
  obtain ⟨-, hae⟩ := trkH2c_stopped_system hφ hN hE hN0 hn hν hT fIn W hW Z hsol
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
  have hAm : Measurable fun ω : Config n × Noise n =>
      trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t q ω := by
    have h := trkH2a_A_adapted (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE hN0 hn hν hB ht
      htT (α := α) (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW q.toNNReal
    rw [Real.coe_toNNReal q hq0] at h
    exact h.mono (filt_le _) le_rfl
  have hRq : Measurable fun ω : Config n × Noise n => trkH2a_R N n hN0 hn ν hν ω q.toNNReal :=
    (trkH2a_R_joint (trkH2c_I N n hN0 hn ν hν) hρ (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW).comp
      (measurable_const.prodMk measurable_id)
  have hu_cont : Continuous fun z : Phase => u q z := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => u p.1 p.2) (Icc 0 t ×ˢ univ) :=
      hB.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun z : Phase => ((q, z) : ℝ × Phase)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    have h3 := h1.comp h2 (fun z _ => ⟨⟨hq0, hqt⟩, mem_univ _⟩)
    exact continuousOn_univ.mp h3
  have hext : Measurable fun ω : Config n × Noise n =>
      trkH2_extPhi k u mfun t q (trkH2a_R N n hN0 hn ν hν ω q.toNNReal) := by
    unfold trkH2_extPhi
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hkj : k ≤ (j : ℕ)
    · simp only [if_pos hkj]
      exact ((hu_cont.measurable.comp ((measurable_pi_apply j).comp hRq))).sub_const _
    · simp only [if_neg hkj]
      exact measurable_const
  have hwRm : Measurable fun ω : Config n × Noise n =>
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω := by
    unfold trkH2a_wR
    exact Measurable.ite (measurableSet_lt measurable_const hζ)
      ((Real.measurable_exp.comp hAm.neg).mul
        (Real.measurable_exp.comp (measurable_const.mul hext))) measurable_const
  have hwt : ∀ᵐ ω ∂(sampleLaw n fIn W),
      ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω)
        = ENNReal.ofReal (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω) := by
    filter_upwards [hae] with ω hω
    rw [trkH2a_weight_eq_wR hN0 hn hν hk hq0 hqt htT ω hω]
  have hden : (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
      (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t q ω))
      = (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω)) :=
    withDensity_congr_ae hwt
  have hF' : Measurable fun ω : Config n × Noise n =>
      trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω q.toNNReal) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply (Fin.castLE hk i)).comp hRq
  have hFae : (fun ω : Config n × Noise n => fun i : Fin k => Z ω q (Fin.castLE hk i))
      =ᵐ[(sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω))]
      (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω q.toNNReal)) := by
    rw [EventuallyEq, ae_withDensity_iff' hwRm.ennreal_ofReal.aemeasurable]
    filter_upwards [hae] with ω hω hne
    have hlive : ENNReal.ofReal q < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
      by_contra hc
      apply hne
      simp [trkH2a_wR, hc]
    have hZq := (hω q ⟨hq0, hqt.trans htT⟩).2 hlive
    funext i
    show Z ω q (Fin.castLE hk i) = trkH2a_R N n hN0 hn ν hν ω q.toNNReal (Fin.castLE hk i)
    rw [hZq]
    rfl
  have hmap : Measure.map (fun ω : Config n × Noise n => fun i : Fin k => Z ω q (Fin.castLE hk i))
      ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω)))
      = Measure.map (fun ω : Config n × Noise n =>
          trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω q.toNNReal))
        ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
          (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t q u mfun ω))) :=
    Measure.map_congr hFae
  unfold trkH2_hk
  rw [hden, hmap, integral_map hF'.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hwRm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  unfold trkH2a_wR
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  · simp

end VPFPChaos.Tracking.H2.Close
