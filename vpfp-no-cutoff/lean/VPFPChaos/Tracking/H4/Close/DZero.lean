module

public import VPFPChaos.Tracking.H4.Close.DDens3
public import VPFPChaos.Tracking.H2.Close.FinM2

/-!
# Measurability at time zero

At time `0` every clamped object of the H4 closing is a function of the path variable only. This
file collects the measurability facts needed for the density data at `t = 0`: continuity of the
velocity gradient of a time-zero slice, measurability of the frozen source, and of the killed
weight.

Main declarations: `trkH4d_grad_cont`, `trkH4d_Gfun_zero_meas`, `trkH4d_source_time_meas`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.H2.Close VPFPChaos.Tracking.H2

/-- The velocity gradient of a `C^3` function on phase space is continuous in the phase. -/
lemma trkH4d_grad_cont {f : Phase → ℝ} (hf : ContDiff ℝ 3 f) :
    Continuous (fun z : Phase => gradient (fun v : Pos => f (z.1, v)) z.2) := by
  have hF : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hL : ∀ z : Phase, HasFDerivAt (fun v : Pos => f (z.1, v))
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 := by
    intro z
    have hd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.differentiable (by norm_num)) z).hasFDerivAt
    have hp : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    exact hd.comp z.2 hp
  have hgr : (fun z : Phase => gradient (fun v : Pos => f (z.1, v)) z.2)
      = fun z => (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext z
    unfold gradient
    rw [(hL z).fderiv]
  rw [hgr]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hF.clm_comp continuous_const)

/-- At time zero the frozen velocity gradient `Gfun 0` is measurable on phase space. -/
lemma trkH4d_Gfun_zero_meas {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun) (ht0 : 0 ≤ t) :
    Measurable (fun z : Phase => Gfun 0 z) := by
  obtain ⟨K, hK⟩ := hB.phase_reg
  have hu : ContDiff ℝ 3 (u 0) := (hK 0 ⟨le_rfl, ht0⟩).1
  have hGeq : (fun z : Phase => Gfun 0 z) = fun z => gradient (fun v : Pos => u 0 (z.1, v)) z.2 :=
    funext fun z => hB.grad_eq 0 z
  rw [hGeq]
  exact (trkH4d_grad_cont hu).measurable

/-- The frozen source, as a function of the path, for a time variable given by a measurable
clamp. The only input about the velocity gradient is its measurability in `(s, z)`. -/
lemma trkH4d_source_time_meas {φ : Pos → ℝ} {N n k : ℕ} {ν α T t : ℝ} {E : ℝ → Pos → Pos}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hk : k ≤ n)
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2)) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hGc : Measurable (fun x : ℝ × Phase => Gfun (trkH2f_cl t x.1) x.2)) :
    Measurable (fun x : ℝ × (Fin n → Phase) =>
      trkH2_sourceAt φ N ν E k hk α Gfun (trkH2f_cl t x.1) x.2) := by
  have hG : ∀ j : Fin n, Measurable (fun x : ℝ × (Fin n → Phase) =>
      Gfun (trkH2f_cl t x.1) (x.2 j)) := fun j =>
    hGc.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hS1 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ i : Fin k,
      inner ℝ (trkH2_c φ (trkH2_a N) N E (fun _ => x.2) (trkH2f_cl t x.1) (Fin.castLE hk i))
        (Gfun (trkH2f_cl t x.1) (x.2 (Fin.castLE hk i)))) :=
    Finset.measurable_sum _ fun i _ =>
      continuous_inner.measurable.comp ((trkH2f_c_meas hφ hN hE ht0 htT (Fin.castLE hk i)).prodMk
        (hG (Fin.castLE hk i)))
  have hS2 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ j : Fin n,
      if k ≤ (j : ℕ) then ∑ i : Fin n, if i ≠ j then
        inner ℝ (trkH2_A φ (trkH2_a N) ((x.2 j).1 - (x.2 i).1)) (Gfun (trkH2f_cl t x.1) (x.2 j))
        else 0 else 0) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine trkH2f_ite_meas _ ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine trkH2f_ite_meas _ ?_
    exact continuous_inner.measurable.comp (((trkH2f_A_meas hφ hN).comp
      ((trkH2f_coord_meas j).sub (trkH2f_coord_meas i))).prodMk (hG j))
  have hS3 : Measurable (fun x : ℝ × (Fin n → Phase) => ∑ j : Fin n,
      if k ≤ (j : ℕ) then ‖Gfun (trkH2f_cl t x.1) (x.2 j)‖ ^ 2 else 0) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact trkH2f_ite_meas _ ((hG j).norm.pow_const 2)
  unfold trkH2_sourceAt
  exact ((measurable_const.mul hS1).add (measurable_const.mul hS2)).add
    (measurable_const.mul hS3)

/-- The killed weight at time zero is measurable in the path. -/
lemma trkH4d_wR_zero_meas {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν 0 E u Gfun)
    {mfun : ℝ → ℝ} (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (fun ω : Config n × Noise n =>
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  obtain ⟨K, hK⟩ := hB.phase_reg
  have hu0 : Measurable (u 0) := (hK 0 ⟨le_rfl, le_rfl⟩).1.continuous.measurable
  have hRm : Measurable (fun ω : Config n × Noise n => trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal) :=
    (trkH2a_R_joint (n := n) (trkH2c_I N n hN0 hn ν hν) hρ μ W hW).comp
      (measurable_const.prodMk measurable_id :
        Measurable fun ω : Config n × Noise n => ((0:ℝ).toNNReal, ω))
  have hext : Measurable (fun ω : Config n × Noise n =>
      trkH2_extPhi k u mfun 0 0 (trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal)) := by
    unfold trkH2_extPhi
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hkj : k ≤ (j : ℕ)
    · simp only [if_pos hkj]
      exact (hu0.comp ((measurable_pi_apply j).comp hRm)).sub_const _
    · simp only [if_neg hkj]
      exact measurable_const
  have hset : MeasurableSet {ω : Config n × Noise n |
      ENNReal.ofReal 0 < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω} :=
    measurableSet_lt measurable_const (hζ)
  have heq : (fun ω : Config n × Noise n =>
      trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω)
      = fun ω => if ENNReal.ofReal 0 < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω then
          Real.exp (α * trkH2_extPhi k u mfun 0 0 (trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal))
        else 0 := by
    funext ω
    simp only [trkH2a_wR, trkH2a_A, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
      one_mul]
  rw [heq]
  exact Measurable.ite hset (Real.measurable_exp.comp (measurable_const.mul hext)) measurable_const

/-- The marginal at time zero is the pushforward of the killed weight at time zero. -/
lemma trkH4d_hk_zero {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hk : k ≤ n)
    {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν 0 E u Gfun)
    {mfun : ℝ → ℝ} :
    trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z 0 0
      = ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
          (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω))).map
        (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal)) := by
  obtain ⟨-, hae⟩ := trkH2c_stopped_system (m := m) (b := b) (M0 := M0) hφ hN hE hN0 hn hν hT
    fIn W hW Z hsol
  have hwt : ∀ᵐ ω ∂(sampleLaw n fIn W),
      ENNReal.ofReal (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z 0 0 ω)
        = ENNReal.ofReal (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω) := by
    filter_upwards [hae] with ω hω
    rw [trkH2a_weight_eq_wR hN0 hn hν hk (le_refl (0:ℝ)) (le_refl (0:ℝ)) hT ω hω]
  have hden : (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
      (trkH2_weight φ m N b M0 T E k hk α u Gfun mfun Z 0 0 ω))
      = (sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω)) :=
    withDensity_congr_ae hwt
  have hwRm := trkH4d_wR_zero_meas (m := m) (b := b) (M0 := M0) (T := T) (α := α) (k := k) hφ hN hE
    hN0 hn hν hB (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW (mfun := mfun)
  have hFae : (fun ω : Config n × Noise n => fun i : Fin k => Z ω 0 (Fin.castLE hk i))
      =ᵐ[(sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω))]
      (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal)) := by
    rw [EventuallyEq, ae_withDensity_iff' hwRm.ennreal_ofReal.aemeasurable]
    filter_upwards [hae] with ω hω hne
    have hlive : ENNReal.ofReal 0 < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν ω := by
      by_contra hc
      apply hne
      unfold trkH2a_wR
      rw [if_neg hc, ENNReal.ofReal_zero]
    have hZq := (hω 0 ⟨le_rfl, hT⟩).2 hlive
    funext i
    show Z ω 0 (Fin.castLE hk i) = trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal (Fin.castLE hk i)
    rw [hZq]
    rfl
  have hmap : Measure.map (fun ω : Config n × Noise n => fun i : Fin k => Z ω 0 (Fin.castLE hk i))
      ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
        (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω)))
      = Measure.map (fun ω => trkH2_sub hk (trkH2a_R N n hN0 hn ν hν ω (0:ℝ).toNNReal))
        ((sampleLaw n fIn W).withDensity (fun ω => ENNReal.ofReal
          (trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun ω))) :=
    Measure.map_congr hFae
  unfold trkH2_hk
  rw [hden, hmap]

/-- The five measurability and identity facts of the density data at time zero. -/
lemma trkH4d_facts_zero {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T ν α : ℝ} {E : ℝ → Pos → Pos}
    {n k : ℕ} {fIn : Phase → ℝ} [IsProbabilityMeasure (initialMeasure fIn)]
    (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hT : 0 ≤ T) (hk : k ≤ n)
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (Z : Config n × Noise n → ℝ → Config n)
    (hsol : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH2_IsSolN N ν T ω.1 ω.2 (Z ω))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν 0 E u Gfun)
    {mfun : ℝ → ℝ} {α : ℝ} :
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 u mfun p) ∧
    Measurable (trkH4d_Xs hk N hN0 hn ν hν 0) ∧
    Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_srcCl φ N ν E k hk α Gfun 0 hN0 hn hν p) ∧
    (∀ i : Fin k, Measurable (fun p : ℝ × (Config n × Noise n) =>
      trkH4d_Vp φ N E hk i 0 hN0 hn ν hν p)) ∧
    (∀ s ∈ Icc (0 : ℝ) 0, trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z 0 s
      = trkH4d_pf (sampleLaw n fIn W) (trkH4d_Xs hk N hN0 hn ν hν 0)
          (fun p => trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 u mfun p) s) := by
  have hμ : Measure (Config n) := Measure.pi fun _ : Fin n => initialMeasure fIn
  have hc : ∀ x : ℝ, max (0:ℝ) (min 0 x) = 0 := fun x => max_eq_left (min_le_left _ _)
  have hwRm := trkH4d_wR_zero_meas (m := m) (b := b) (M0 := M0) (T := T) (α := α) (k := k) hφ hN hE
    hN0 hn hν hB (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW (mfun := mfun)
  have hRcl := trkH4d_Rcl_meas hN0 hn hν (t := 0) (Measure.pi fun _ : Fin n => initialMeasure fIn)
    W hW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × (Config n × Noise n) =>
        trkH4d_Wcl φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 u mfun p)
        = fun p => trkH2a_wR φ m N b M0 T E n hN0 hn ν hν k Gfun α 0 0 u mfun p.2 := by
      funext p
      simp only [trkH4d_Wcl, hc]
    rw [e]
    exact hwRm.comp measurable_snd
  · unfold trkH4d_Xs trkH2_sub
    exact measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp hRcl
  · have hcl : ∀ y : ℝ, trkH2f_cl 0 y = 0 := fun y => max_eq_left (min_le_left _ _)
    have hGc : Measurable (fun x : ℝ × Phase => Gfun (trkH2f_cl 0 x.1) x.2) := by
      simp only [hcl]
      exact (trkH4d_Gfun_zero_meas hB le_rfl).comp measurable_snd
    have hS := trkH4d_source_time_meas (φ := φ) (N := N) (n := n) (k := k) (ν := ν) (α := α)
      (T := T) (t := 0) (E := E) (u := u) (Gfun := Gfun) hk hφ hN hE le_rfl hT hGc
    have hS0 : Measurable (fun z : Config n => trkH2_sourceAt φ N ν E k hk α Gfun 0 z) := by
      have h := hS.comp (measurable_const.prodMk measurable_id :
        Measurable fun z : Config n => ((0:ℝ), z))
      simpa only [Function.comp_def, hcl] using h
    have hsr : (fun p : ℝ × (Config n × Noise n) => trkH4d_srcCl φ N ν E k hk α Gfun 0 hN0 hn hν p)
        = fun p => trkH2_sourceAt φ N ν E k hk α Gfun 0 (trkH4d_Rcl N n hN0 hn ν hν 0 p) := by
      funext p
      simp only [trkH4d_srcCl, hc]
    rw [hsr]
    exact hS0.comp hRcl
  · intro i
    have hV := trkH4d_Vp_meas (t := 0) (T := T) hk hφ hN hE (le_refl (0:ℝ)) hT i hN0 hn hν
      (Measure.pi fun _ : Fin n => initialMeasure fIn) W hW
    exact hV
  · intro s hs
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hs0
    rw [trkH4d_hk_zero hφ hN hE hN0 hn hν hT hk W hW Z hsol hB (mfun := mfun)]
    have hc0 : max (0:ℝ) (min 0 0) = 0 := by simp
    simp only [trkH4d_pf, trkH4d_Xs, trkH4d_Rcl, trkH4d_Wcl, hc0]

end VPFPChaos.Tracking.H4.Close
