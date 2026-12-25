module

public import ChaosF.Gen.KernelShell

/-! # Part F, general velocity field: shell rows (time integrals along the reference flow)

General-`s` version of the rest of `RepulsiveChaos/Likelihood/ShellProof.lean` (generated from it by renaming). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

variable {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}


/-- Time integral of the pair score along two characteristics, from the visit bound. -/
theorem gen_shell_pair_time_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {Cball CK r Cvis : ℝ} (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (z z' : Phase)
    (hVis : ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) ≤ Cvis * r) :
    ∫ u in Icc 0 τ, ‖pairS s K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) := by
  have hcl : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hzc := shell_flow_cont hflow ht hcov z
  have hzc' := shell_flow_cont hflow ht hcov z'
  have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 τ) :=
    ((continuous_fst.comp_continuousOn hzc).sub (continuous_fst.comp_continuousOn hzc'))
  have hV : ContinuousOn (fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2) (Icc 0 τ) :=
    ((continuous_snd.comp_continuousOn hzc).sub (continuous_snd.comp_continuousOn hzc'))
  have hInt := (shell_visit_integrable (ρ := Cball * r) (r := r) hr.le hX hV).const_mul
    (2 * Cs * (1 + Cball) * (CK / r ^ 2))
  have hpt : ∀ u ∈ Icc (0:ℝ) τ, ‖pairS s K (t+u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) :=
    fun u hu => gen_shell_pair_bound hs hb hr hCK hKb hKs (hcl u hu) _ _
  calc ∫ u in Icc 0 τ, ‖pairS s K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ ∫ u in Icc 0 τ, 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hInt
          ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hpt u hu))
    _ = 2 * Cs * (1 + Cball) * (CK / r ^ 2) * ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) := integral_const_mul _ _
    _ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) :=
        mul_le_mul_of_nonneg_left hVis (by
          have := hs.C_nonneg ht
          exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) (by linarith))
            (div_nonneg hCK (sq_nonneg r)))

/-- Sup bound of a weighted time integral of the centred score, with weights bounded by one. -/
theorem gen_shell_Q_sup {T pad C c Cball CK r τ Cvis : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z z' : Phase)
    (hVis : ∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) ≤ Cvis * r)
    {w : ℝ → ℝ} (hw : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    ‖∫ u in Icc 0 τ, w u * centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * gen_shellD Cs C c Cball CK r * τ := by
  have hcl : ∀ u ∈ Icc (0:ℝ) τ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hzc := shell_flow_cont hflow ht hcov z
  have hzc' := shell_flow_cont hflow ht hcov z'
  have hX : ContinuousOn (fun u => (φ (t+u) t z).1 - (φ (t+u) t z').1) (Icc 0 τ) :=
    ((continuous_fst.comp_continuousOn hzc).sub (continuous_fst.comp_continuousOn hzc'))
  have hV : ContinuousOn (fun u => (φ (t+u) t z).2 - (φ (t+u) t z').2) (Icc 0 τ) :=
    ((continuous_snd.comp_continuousOn hzc).sub (continuous_snd.comp_continuousOn hzc'))
  have hI := shell_visit_integrable (ρ := Cball * r) (r := r) hr.le hX hV
  have hKp0 : 0 ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hs.C_nonneg ht)) (by linarith))
      (div_nonneg hCK (sq_nonneg r))
  have hUp : IntegrableOn (fun u => 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
      (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
        min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
      3 * gen_shellD Cs C c Cball CK r) (Icc 0 τ) :=
    (hI.const_mul _).add integrableOn_const
  have hbound : ∀ u ∈ Icc (0:ℝ) τ, ‖w u * centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
      3 * gen_shellD Cs C c Cball CK r := by
    intro u hu
    rw [norm_mul]
    have hc := gen_shell_centred_pt hf hs hb hr hCK hKc.measurable hKodd hKb hKs (hcl u hu) (φ (t+u) t z) (φ (t+u) t z')
    have hwb : ‖w u‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hw u hu
    have hn : 0 ≤ ‖centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ := norm_nonneg _
    calc ‖w u‖ * ‖centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
        ≤ 1 * ‖centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ :=
          mul_le_mul_of_nonneg_right hwb hn
      _ ≤ _ := by rw [one_mul]; exact hc
  have hvol : volume.real (Icc (0:ℝ) τ) = τ := by
    rw [Real.volume_real_Icc, sub_zero, max_eq_left hτ.le]
  calc ‖∫ u in Icc 0 τ, w u * centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖
      ≤ ∫ u in Icc 0 τ, ‖w u * centredS s f K (t + u) (φ (t+u) t z) (φ (t+u) t z')‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Icc 0 τ, (2 * Cs * (1 + Cball) * (CK / r ^ 2) *
        (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
          min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0) +
        3 * gen_shellD Cs C c Cball CK r) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) hUp
          ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hbound u hu))
    _ = 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
          (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1 - (φ (t+u) t z').1‖ ≤ Cball * r then
            min 1 (r + ‖(φ (t+u) t z).2 - (φ (t+u) t z').2‖) else 0)) +
        3 * gen_shellD Cs C c Cball CK r * τ := by
        rw [integral_add (hI.const_mul _) integrableOn_const, integral_const_mul, setIntegral_const,
          hvol, smul_eq_mul]
        ring
    _ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * gen_shellD Cs C c Cball CK r * τ := by
        have := mul_le_mul_of_nonneg_left hVis hKp0
        linarith

/-- The clamped centred kernel on `Phase × ℝ`; it is continuous and equals the time integrand
on `[0, τ]`. -/
noncomputable def gen_shellFc (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (φ : ℝ → ℝ → Phase → Phase)
    (t τ : ℝ) (z : Phase) (p : Phase × ℝ) : ℝ :=
  centredS s f K (t + tpClamp τ p.2) (φ (t + tpClamp τ p.2) t z) (φ (t + tpClamp τ p.2) t p.1)

theorem gen_shellFc_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) (hs : VelData T pad Cs s)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t τ : ℝ} (hτ : 0 < τ) (ht : t ∈ paddedWindow T pad)
    (hcov : Icc t (t + τ) ⊆ paddedWindow T pad) (z : Phase) :
    Continuous (fun p : Phase × ℝ => gen_shellFc s f K φ t τ z p) := by
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hphi' : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t q.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, q.1)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_fst)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphiz : ContinuousOn (fun q : Phase × ℝ => φ (t + tpClamp τ q.2) t z) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, t, z)) (s := univ) hflow.joint_continuous
      (((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).prodMk
        (continuous_const.prodMk continuous_const)).continuousOn)
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hcent := gen_centred_jointCont hf hs hKc hKodd hKb
  have hJ : ContinuousOn (fun q : Phase × ℝ => gen_shellFc s f K φ t τ z q) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredS s f K r.1 r.2.1 r.2.2)
      (f := fun q : Phase × ℝ => (t + tpClamp τ q.2, φ (t + tpClamp τ q.2) t z,
        φ (t + tpClamp τ q.2) t q.1)) (s := univ) hcent
      (ContinuousOn.prodMk
        ((continuous_const.add ((tpClamp_continuous τ).comp continuous_snd)).continuousOn)
        (ContinuousOn.prodMk hphiz hphi'))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  exact continuousOn_univ.mp hJ

/-- Transported row bound for the centred score at one time: the `μ_t`-integral over the second
argument (pushed to time `v`) is at most `4 shellD`. -/
theorem gen_shell_centred_row {T pad C c Cball CK r : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t v : ℝ}
    (ht : t ∈ paddedWindow T pad) (hv : v ∈ paddedWindow T pad)
    (hmap : (markLaw f t).map (φ v t) = markLaw f v) (z : Phase) :
    ∫ z', ‖centredS s f K v (φ v t z) (φ v t z')‖ ∂(markLaw f t) ≤ 4 * gen_shellD Cs C c Cball CK r := by
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  haveI : IsProbabilityMeasure (markLaw f v) := gen_markLaw_prob hf hv
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hφc : Continuous (fun z' : Phase => φ v t z') := tp_phi_continuous hflow hv ht
  have hcent := gen_centred_jointCont hf hs hKc hKodd hKb
  have hgc : Continuous (fun w : Phase => ‖centredS s f K v (φ v t z) w‖) := by
    have h := ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredS s f K r.1 r.2.1 r.2.2)
      (f := fun w : Phase => (v, φ v t z, w)) (s := univ) hcent
      (Continuous.continuousOn (by fun_prop)) (fun w _ => ⟨hv, Set.mem_univ _, Set.mem_univ _⟩)
    exact (continuousOn_univ.mp h).norm
  have htr : ∫ z', ‖centredS s f K v (φ v t z) (φ v t z')‖ ∂(markLaw f t) =
      ∫ w, ‖centredS s f K v (φ v t z) w‖ ∂(markLaw f v) := by
    rw [← hmap, integral_map hφc.aemeasurable hgc.aestronglyMeasurable]
  rw [htr]
  have hpair : Integrable (fun w : Phase => ‖pairS s K v (φ v t z) w‖) (markLaw f v) := by
    have hpc : Continuous (fun w : Phase => ‖pairS s K v (φ v t z) w‖) :=
      ((gen_pairS_continuous_phase hs hv hKc).comp (continuous_const.prodMk continuous_id)).norm
    refine Integrable.mono' (integrable_const (2 * Cs * (1 + Cball) * (CK / r ^ 2)))
      hpc.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h := gen_shell_pair_bound hs hb hr hCK hKb hKs hv (φ v t z) w
    have hite : (if ‖(φ v t z).1 - w.1‖ ≤ Cball * r then min 1 (r + ‖(φ v t z).2 - w.2‖) else 0) ≤ 1 := by
      split_ifs
      · exact min_le_left _ _
      · exact zero_le_one
    have hK0 : 0 ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) := by
      have := hs.C_nonneg ht
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)) hM0
    calc ‖pairS s K v (φ v t z) w‖ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) *
          (if ‖(φ v t z).1 - w.1‖ ≤ Cball * r then min 1 (r + ‖(φ v t z).2 - w.2‖) else 0) := h
      _ ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) * 1 := mul_le_mul_of_nonneg_left hite hK0
      _ = 2 * Cs * (1 + Cball) * (CK / r ^ 2) := mul_one _
  calc ∫ w, ‖centredS s f K v (φ v t z) w‖ ∂(markLaw f v)
      ≤ ∫ w, (‖pairS s K v (φ v t z) w‖ + 3 * gen_shellD Cs C c Cball CK r) ∂(markLaw f v) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _)
          (hpair.add (integrable_const _))
          (ae_of_all _ fun w => gen_shell_centred_bound hf hs hb hr hCK hKc.measurable hKodd hKb hKs hv _ w)
    _ = ∫ w, ‖pairS s K v (φ v t z) w‖ ∂(markLaw f v) + 3 * gen_shellD Cs C c Cball CK r := by
        rw [integral_add hpair (integrable_const _)]
        simp
    _ ≤ 4 * gen_shellD Cs C c Cball CK r := by
        have := gen_shell_row_bound hf hs hb hr hCK hKc.measurable hKb hKs hv (φ v t z)
        linarith

/-- Row bound for a weighted time integral of the centred score, at a fixed first point. -/
theorem gen_shell_row_generic {T pad C c Cball CK r τ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 ≤ Cball) (hr : 0 < r) (hCK : 0 ≤ CK)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2) (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t : ℝ} (hτ : 0 < τ)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hmap : ∀ v ∈ paddedWindow T pad, (markLaw f t).map (φ v t) = markLaw f v)
    (z : Phase) {w : ℝ → ℝ} (hwc : Continuous w) (hw : ∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) :
    ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖
      ∂(markLaw f t) ≤ τ * (4 * gen_shellD Cs C c Cball CK r) := by
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  haveI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) τ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hC : 0 ≤ C := hf.C_pos.le
  have hCs : 0 ≤ Cs := hs.C_nonneg ht
  have hM0 : 0 ≤ CK / r ^ 2 := div_nonneg hCK (sq_nonneg r)
  have hcl : ∀ u : ℝ, t + tpClamp τ u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hτ.le u).1], by linarith [(tpClamp_mem hτ.le u).2]⟩
  have hK0 : 0 ≤ 2 * Cs * (1 + Cball) * (CK / r ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs) (by linarith)) hM0
  have hHb : ∀ q : Phase × ℝ, ‖gen_shellFc s f K φ t τ z q‖ ≤
      2 * Cs * (1 + Cball) * (CK / r ^ 2) * 1 + 3 * gen_shellD Cs C c Cball CK r := by
    intro q
    have h := gen_shell_centred_pt hf hs hb hr hCK hKc.measurable hKodd hKb hKs (hcl q.2)
      (φ (t + tpClamp τ q.2) t z) (φ (t + tpClamp τ q.2) t q.1)
    have hite : (if ‖(φ (t + tpClamp τ q.2) t z).1 - (φ (t + tpClamp τ q.2) t q.1).1‖ ≤ Cball * r
        then min 1 (r + ‖(φ (t + tpClamp τ q.2) t z).2 - (φ (t + tpClamp τ q.2) t q.1).2‖)
        else 0) ≤ 1 := by
      split_ifs
      · exact min_le_left _ _
      · exact zero_le_one
    unfold gen_shellFc
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hite hK0
    linarith
  have hcont : Continuous (fun q : Phase × ℝ => ‖gen_shellFc s f K φ t τ z q‖) :=
    (gen_shellFc_continuous hf hs hKc hKodd hKb hM0 hflow hτ ht hcov z).norm
  have hint : Integrable (fun q : Phase × ℝ => ‖gen_shellFc s f K φ t τ z q‖)
      ((markLaw f t).prod (volume.restrict (Icc (0:ℝ) τ))) :=
    Integrable.mono' (integrable_const _) hcont.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [norm_norm]; exact hHb q)
  have hfc : ∀ (z' : Phase) (u : ℝ), u ∈ Icc (0:ℝ) τ →
      gen_shellFc s f K φ t τ z (z', u) = centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z') := by
    intro z' u hu
    dsimp only [gen_shellFc]
    rw [tpClamp_of_mem hu]
  have hstep3 : ∀ z' : Phase,
      ‖∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ ≤
        ∫ u in Icc (0:ℝ) τ, ‖gen_shellFc s f K φ t τ z (z', u)‖ := by
    intro z'
    have hcu : Continuous (fun u : ℝ => ‖gen_shellFc s f K φ t τ z (z', u)‖) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    refine norm_integral_le_of_norm_le hcu.integrableOn_Icc ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => ?_)
    rw [hfc z' u hu, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hw u hu)
  have hstep4 : ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
      (φ (t + u) t z')‖ ∂(markLaw f t) ≤
      ∫ z', (∫ u in Icc (0:ℝ) τ, ‖gen_shellFc s f K φ t τ z (z', u)‖) ∂(markLaw f t) :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => norm_nonneg _) hint.integral_prod_left
      (ae_of_all _ hstep3)
  have hswap : ∫ z', (∫ u in Icc (0:ℝ) τ, ‖gen_shellFc s f K φ t τ z (z', u)‖) ∂(markLaw f t) =
      ∫ u in Icc (0:ℝ) τ, (∫ z', ‖gen_shellFc s f K φ t τ z (z', u)‖ ∂(markLaw f t)) :=
    integral_integral_swap hint
  have hstep5 : ∀ u ∈ Icc (0:ℝ) τ,
      ∫ z', ‖gen_shellFc s f K φ t τ z (z', u)‖ ∂(markLaw f t) ≤ 4 * gen_shellD Cs C c Cball CK r := by
    intro u hu
    have hvW : t + u ∈ paddedWindow T pad := hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h := gen_shell_centred_row hf hs hb hr hCK hKc hKodd hKb hKs hflow ht hvW (hmap (t + u) hvW) z
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (ae_of_all _ fun z' => ?_)
    dsimp only
    rw [hfc z' u hu]
  have hstep6 : ∫ u in Icc (0:ℝ) τ, (∫ z', ‖gen_shellFc s f K φ t τ z (z', u)‖ ∂(markLaw f t)) ≤
      ∫ u in Icc (0:ℝ) τ, 4 * gen_shellD Cs C c Cball CK r :=
    integral_mono_of_nonneg (ae_of_all _ fun u => integral_nonneg fun z' => norm_nonneg _)
      (integrable_const _)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hstep5 u hu))
  have hvol : ∫ u in Icc (0:ℝ) τ, 4 * gen_shellD Cs C c Cball CK r = τ * (4 * gen_shellD Cs C c Cball CK r) := by
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hτ.le, smul_eq_mul]
  calc ∫ z', ‖∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
        (φ (t + u) t z')‖ ∂(markLaw f t)
      ≤ ∫ z', (∫ u in Icc (0:ℝ) τ, ‖gen_shellFc s f K φ t τ z (z', u)‖) ∂(markLaw f t) := hstep4
    _ = ∫ u in Icc (0:ℝ) τ, (∫ z', ‖gen_shellFc s f K φ t τ z (z', u)‖ ∂(markLaw f t)) := hswap
    _ ≤ ∫ u in Icc (0:ℝ) τ, 4 * gen_shellD Cs C c Cball CK r := hstep6
    _ = τ * (4 * gen_shellD Cs C c Cball CK r) := hvol

/-- Final shell estimates for one weight `w` bounded by one, with explicit constant
`2|Cs|(1+Cball)CK Cvis + 7 shellK2 + 1`. -/
theorem gen_shell_final {T pad C c Cball CK Cvis τ r t : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) (hb : 0 < Cball) (hCK : 0 < CK) (hCvis : 0 < Cvis)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    (hmap : ∀ v ∈ paddedWindow T pad, (markLaw f t).map (φ v t) = markLaw f v)
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + τ) ⊆ paddedWindow T pad)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrτ : r ≤ τ)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    (hKs : ∀ x, Cball * r < ‖x‖ → K x = 0) (hKb : ∀ x, ‖K x‖ ≤ CK / r ^ 2)
    (hV : ∀ z z' : Phase, (∫ u in Icc 0 τ, (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ Cball * r
        then min 1 (r + ‖(φ (t + u) t z).2 - (φ (t + u) t z').2‖) else 0)) ≤ Cvis * r)
    (N : ℕ) :
    ∀ w : ℝ → ℝ, Continuous w → (∀ u ∈ Icc (0:ℝ) τ, |w u| ≤ 1) →
      (∀ z z' : Phase, |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ≤
          (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) * charge N / r) ∧
      (∀ z : Phase, Integrable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) (markLaw f t) ∧
        ∫ z', |charge N * (∫ u in Icc (0:ℝ) τ, w u *
          centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ∂(markLaw f t) ≤
          (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) * charge N * τ * r) := by
  intro w hwc hw
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  have hC : 0 ≤ C := hf.C_pos.le
  have hCs : 0 ≤ Cs := hs.C_nonneg ht
  have hch : 0 ≤ charge N := by unfold charge; positivity
  have hK2 : 0 ≤ gen_shellK2 Cs C c Cball CK := gen_shellK2_nonneg hCs hC hb.le hCK.le
  have hSD : gen_shellD Cs C c Cball CK r = gen_shellK2 Cs C c Cball CK * r := gen_shellD_eq hr
  have h1 : 0 ≤ 1 + Cball := by linarith
  have hr1 : r ≤ 1 := hrτ.trans hτ1
  have hr2 : r ^ 2 * τ ≤ 1 := by nlinarith
  have hnn : 0 ≤ 2 * (1 + Cball) * CK * Cvis :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) hCK.le) hCvis.le
  have hkc0 : 0 ≤ 2 * |Cs| * (1 + Cball) * CK * Cvis :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg Cs)) h1) hCK.le)
      hCvis.le
  have hCabs : 2 * Cs * (1 + Cball) * CK * Cvis ≤ 2 * |Cs| * (1 + Cball) * CK * Cvis := by
    calc 2 * Cs * (1 + Cball) * CK * Cvis = Cs * (2 * (1 + Cball) * CK * Cvis) := by ring
      _ ≤ |Cs| * (2 * (1 + Cball) * CK * Cvis) := mul_le_mul_of_nonneg_right (le_abs_self Cs) hnn
      _ = 2 * |Cs| * (1 + Cball) * CK * Cvis := by ring
  have hsup : ∀ z z' : Phase, |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ≤
      (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) * charge N / r := by
    intro z z'
    have hX := gen_shell_Q_sup hf hs hb.le hr hCK.le hKc hKodd hKb hKs hflow hτ ht hcov z z' (hV z z') hw
    rw [Real.norm_eq_abs] at hX
    have hXr : (2 * Cs * (1 + Cball) * (CK / r ^ 2) * (Cvis * r) + 3 * gen_shellD Cs C c Cball CK r * τ) * r
        = 2 * Cs * (1 + Cball) * CK * Cvis + 3 * gen_shellK2 Cs C c Cball CK * (r ^ 2 * τ) := by
      rw [hSD]; field_simp
    have h3 : gen_shellK2 Cs C c Cball CK * (r ^ 2 * τ) ≤ gen_shellK2 Cs C c Cball CK * 1 :=
      mul_le_mul_of_nonneg_left hr2 hK2
    have h4 := mul_le_mul_of_nonneg_right hX hr.le
    have hbnd : |∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')|
        ≤ (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) / r := by
      rw [le_div_iff₀ hr]
      linarith
    rw [abs_mul, abs_of_nonneg hch]
    calc charge N * |∫ u in Icc (0:ℝ) τ, w u * centredS s f K (t + u) (φ (t + u) t z)
          (φ (t + u) t z')|
        ≤ charge N * ((2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) / r) :=
          mul_le_mul_of_nonneg_left hbnd hch
      _ = (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) * charge N / r := by
          ring
  have hmeas : Measurable (fun p : Phase × Phase => ∫ u in Icc (0:ℝ) τ, w u *
      centredS s f K (t + u) (φ (t + u) t p.1) (φ (t + u) t p.2)) :=
    gen_prim_measurable hf hs hKc hKodd hKb (div_nonneg hCK.le (sq_nonneg r)) hflow hτ ht hcov hwc
  have hQm : ∀ z : Phase, Measurable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) := fun z =>
    continuous_abs.measurable.comp
      ((hmeas.comp (measurable_const.prodMk measurable_id)).const_mul (charge N))
  have hint : ∀ z : Phase, Integrable (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) (markLaw f t) := fun z =>
    Integrable.mono' (integrable_const _) (hQm z).aestronglyMeasurable
      (ae_of_all _ fun z' => by simp only [Real.norm_eq_abs, abs_abs]; exact hsup z z')
  have hrow : ∀ z : Phase, ∫ z', |charge N * (∫ u in Icc (0:ℝ) τ, w u *
      centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))| ∂(markLaw f t) ≤
      (2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1) * charge N * τ * r := by
    intro z
    have hfun : (fun z' : Phase => |charge N * (∫ u in Icc (0:ℝ) τ, w u *
        centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z'))|) =
        fun z' : Phase => charge N * ‖∫ u in Icc (0:ℝ) τ, w u *
          centredS s f K (t + u) (φ (t + u) t z) (φ (t + u) t z')‖ := by
      funext z'
      rw [abs_mul, abs_of_nonneg hch, Real.norm_eq_abs]
    rw [hfun, integral_const_mul]
    have hR := gen_shell_row_generic hf hs hb.le hr hCK.le hKc hKodd hKb hKs hflow hτ ht hcov
      (fun v hv => hmap v hv) z hwc hw
    have hR' := mul_le_mul_of_nonneg_left hR hch
    rw [hSD] at hR'
    have hd : 0 ≤ charge N * τ * r * ((2 * |Cs| * (1 + Cball) * CK * Cvis + 7 * gen_shellK2 Cs C c Cball CK + 1)
        - 4 * gen_shellK2 Cs C c Cball CK) :=
      mul_nonneg (mul_nonneg (mul_nonneg hch hτ.le) hr.le) (by linarith)
    nlinarith [hd, hR']
  exact ⟨hsup, fun z => ⟨hint z, hrow z⟩⟩


end ChaosF
