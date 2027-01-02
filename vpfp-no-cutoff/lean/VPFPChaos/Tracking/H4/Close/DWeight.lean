module

public import VPFPChaos.Tracking.H4.Close.DJoint
public import VPFPChaos.Tracking.H2.Close.AsmHk

/-!
# Joint measurability of the killed weight and of the regular configuration

For the regular process `R` of the H2 closing argument (`trkH2a_R`), the killed weight
`trkH2a_wR` and the restriction `trkH2_sub hk (R · s)` are jointly measurable in `(s, ω)`, with the
time clamped to `[0,t]`. The killing integral is handled by `trkH4d_integral_joint`.

Main declarations: `trkH4d_Fint_measurable`, `trkH4d_A_measurable`, `trkH4d_wR_measurable`,
`trkH4d_X_measurable`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- The clamped integrand `1_{live} cQ` of the killing integral is jointly measurable. -/
lemma trkH4d_Fint_measurable {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ × (Config n × Noise n) =>
      trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hset : MeasurableSet {q : ℝ × (Config n × Noise n) |
      ((q.1.toNNReal : ℝ≥0) : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν q.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
      measurable_fst)) (hζ.comp measurable_snd)
  have hcomp : Measurable fun q : ℝ × (Config n × Noise n) => (q.1.toNNReal, q.2) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  exact Measurable.ite hset
    ((trkH2a_cQ_measurable (m := m) (b := b) (M0 := M0) (T := T) (t := t) hφ hN hE hN0 hn hν
      hB ht htT α μ W hW).comp hcomp) measurable_const

/-- The killing integral `trkH2a_A` at the clamped time is jointly measurable in `(s, ω)`. -/
lemma trkH4d_A_measurable {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (max 0 (min t p.1)) p.2) := by
  have hF := trkH4d_Fint_measurable (m := m) (b := b) (M0 := M0) (T := T) (α := α) hφ hN hE
    hN0 hn hν hB ht htT μ W hW
  exact trkH4d_integral_joint t _ hF

/-- The regular configuration at the clamped time, jointly measurable in `(s, ω)`. -/
lemma trkH4d_R_measurable {N n : ℕ} {ν t : ℝ} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2a_R N n hN0 hn ν hν p.2 (max 0 (min t p.1)).toNNReal) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hm : Measurable (fun p : ℝ × (Config n × Noise n) =>
      ((max 0 (min t p.1)).toNNReal, p.2)) :=
    (measurable_real_toNNReal.comp (measurable_const.max (measurable_const.min measurable_fst))).prodMk
      measurable_snd
  exact (trkH2a_R_joint (trkH2c_I N n hN0 hn ν hν) hρ μ W hW).comp hm

/-- The regular restriction `trkH2_sub hk (R · s)` is jointly measurable in `(s, ω)`. -/
lemma trkH4d_X_measurable' {N n k : ℕ} {t ν : ℝ} (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    (hk : k ≤ n) (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2_sub hk (trkH2a_R N n hN0 hn ν hν p.2 (max 0 (min t p.1)).toNNReal)) := by
  have hR := trkH4d_R_measurable (t := t) hN0 hn hν μ W hW
  exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (Fin.castLE hk i)).comp hR

/-- The killed weight `trkH2a_wR` at the clamped time is jointly measurable in `(s, ω)`. -/
lemma trkH4d_wR_measurable' {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ}
    {E : ℝ → Pos → Pos} {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) {mfun : ℝ → ℝ} (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t (max 0 (min t p.1)) u mfun p.2) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hA := trkH4d_A_measurable (m := m) (b := b) (M0 := M0) (T := T) (α := α) hφ hN hE
    hN0 hn hν hB ht htT μ W hW
  have hũ : Continuous (fun x : ℝ × Phase => u (max 0 (min t x.1)) x.2) := by
    have hc : ContinuousOn (fun q : ℝ × Phase => u q.1 q.2) (Icc 0 t ×ˢ univ) :=
      hB.contDiffOn.continuousOn
    have hmap : Continuous (fun x : ℝ × Phase => (max 0 (min t x.1), x.2)) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
    have hmem : ∀ x : ℝ × Phase, (max 0 (min t x.1), x.2) ∈ Icc (0 : ℝ) t ×ˢ univ := by
      intro x
      exact ⟨⟨le_max_left _ _, max_le ht.le (min_le_left _ _)⟩, mem_univ _⟩
    exact hc.comp_continuous hmap hmem
  have hRm := trkH4d_R_measurable (t := t) hN0 hn hν μ W hW
  have hext : Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH2_extPhi k u mfun t (max 0 (min t p.1))
        (trkH2a_R N n hN0 hn ν hν p.2 (max 0 (min t p.1)).toNNReal)) := by
    unfold trkH2_extPhi
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hkj : k ≤ (j : ℕ)
    · simp only [if_pos hkj]
      have hj : Measurable (fun p : ℝ × (Config n × Noise n) =>
          u (max 0 (min t p.1)) ((trkH2a_R N n hN0 hn ν hν p.2 (max 0 (min t p.1)).toNNReal) j)) :=
        hũ.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp hRm))
      exact hj.sub_const _
    · simp only [if_neg hkj]
      exact measurable_const
  have hset : MeasurableSet {p : ℝ × (Config n × Noise n) |
      ENNReal.ofReal (max 0 (min t p.1)) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p.2} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.max
      (measurable_const.min measurable_fst))) (hζ.comp measurable_snd)
  unfold trkH2a_wR
  exact Measurable.ite hset
    ((Real.measurable_exp.comp hA.neg).mul (Real.measurable_exp.comp (measurable_const.mul hext)))
    measurable_const

/-- Gap 2c: for `s ∈ [0,t]`, the target marginal `trkH2_hk` is the pushforward of the killed
weight, as in the fixed-time proof of `trkH2a_hk_integral`, now for one `s` on a full-measure set
of paths. -/
theorem trkH4d_hk_eq_map {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν α : ℝ}
    {E : ℝ → Pos → Pos} {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hk : k ≤ n)
    {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    (htT : t ≤ T) (ht : 0 < t)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    {mfun : ℝ → ℝ} (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
    trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
          (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω))).map
        (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω s.toNNReal)) := by
  obtain ⟨-, hae⟩ := trkH2c_stopped_system hφ hN hE hN0 hn hν hT fIn W hW Z hsol
  have hq0 : 0 ≤ s := hs.1
  have hqt : s ≤ t := hs.2
  have hwt : ∀ᵐ ω ∂(sampleLaw n fIn W),
      ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)
        = ENNReal.ofReal (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω) := by
    filter_upwards [hae] with ω hω
    rw [trkH2a_weight_eq_wR hN0 hn hν hk hq0 hqt htT ω hω]
  have hden : (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
      (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      = (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω)) :=
    withDensity_congr_ae hwt
  have hcl : max 0 (min t s) = s := by
    rw [min_eq_right hqt, max_eq_right hq0]
  have hwRm : Measurable fun ω : Config n × Noise n =>
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω := by
    have h := (trkH4d_wR_measurable' (m := m) (b := b) (M0 := M0) (T := T) (α := α) (k := k) hφ hN hE
      hN0 hn hν hB ht htT (μ := Measure.pi fun _ : Fin n => initialMeasure fIn) (mfun := mfun)
      (W := W) hW).comp (measurable_const.prodMk measurable_id :
        Measurable fun ω : Config n × Noise n => (s, ω))
    have h' : Measurable fun ω : Config n × Noise n =>
        trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t (max 0 (min t s)) u mfun ω := h
    rw [hcl] at h'
    exact h'
  have hFae : (fun ω : Config n × Noise n => fun i : Fin k => Z ω s (Fin.castLE hk i))
      =ᵐ[(sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω))]
      (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω s.toNNReal)) := by
    rw [EventuallyEq, ae_withDensity_iff' hwRm.ennreal_ofReal.aemeasurable]
    filter_upwards [hae] with ω hω hne
    have hlive : ENNReal.ofReal s < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
      by_contra hc
      apply hne
      simp [trkH2a_wR, hc]
    have hZq := (hω s ⟨hq0, hqt.trans htT⟩).2 hlive
    funext i
    show Z ω s (Fin.castLE hk i) = trkH2a_R N n hN0 hn ν hν ω s.toNNReal (Fin.castLE hk i)
    rw [hZq]
    rfl
  have hmap : Measure.map (fun ω : Config n × Noise n => fun i : Fin k => Z ω s (Fin.castLE hk i))
      ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω)))
      = Measure.map (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω s.toNNReal))
        ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
          (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α t s u mfun ω))) :=
    Measure.map_congr hFae
  unfold trkH2_hk
  rw [hden, hmap]

end VPFPChaos.Tracking.H4.Close
