module

public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Likelihood.PrimitiveProof
public import RepulsiveChaos.Likelihood.ShellProof
public import RepulsiveChaos.Likelihood.Outer.CentreAverage
public import RepulsiveChaos.Likelihood.Outer.GradBounds

/-! GG2: the shell primitive is centred in its second mark under the reference law.
Each lag term is centred by transport of the reference law, and the lag integral
is handled by Fubini on bounded, jointly continuous integrands. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- A bounded jointly measurable kernel is centred in its second variable under a probability law. -/
theorem gg2_centreKernel_mean_zero (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : Phase → Phase → ℝ) (hU : Measurable (Function.uncurry U)) {M : ℝ}
    (hM : ∀ a b, ‖U a b‖ ≤ M) (a : Phase) :
    ∫ b, centreKernel μ U a b ∂μ = 0 := by
  have hUint : Integrable (Function.uncurry U) (μ.prod μ) :=
    Integrable.of_bound hU.aestronglyMeasurable M (ae_of_all _ fun p => hM _ _)
  have hUa : Integrable (fun b => U a b) μ :=
    Integrable.of_bound (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (ae_of_all _ fun b => hM a b)
  have hgm : Measurable (fun b => ∫ x, U x b ∂μ) :=
    ((hU.comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hg : Integrable (fun b => ∫ x, U x b ∂μ) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable M (ae_of_all _ fun b => by
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun x => hM x b))
  have hswap : ∫ x, ∫ y, U x y ∂μ ∂μ = ∫ b, ∫ x, U x b ∂μ ∂μ :=
    integral_integral_swap hUint
  have hI1 : Integrable (fun b => U a b - ∫ x, U a x ∂μ) μ := hUa.sub (integrable_const _)
  have hI2 : Integrable (fun b => U a b - ∫ x, U a x ∂μ - ∫ x, U x b ∂μ) μ := hI1.sub hg
  unfold centreKernel
  rw [integral_add hI2 (integrable_const _), integral_sub hI1 hg,
    integral_sub hUa (integrable_const _), hswap]
  simp

/-- Pointwise bound on the double-centred kernel. -/
theorem gg2_centreKernel_bound (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : Phase → Phase → ℝ) {M : ℝ} (hM : ∀ a b, ‖U a b‖ ≤ M) (a b : Phase) :
    ‖centreKernel μ U a b‖ ≤ 4 * M := by
  have hin : ∀ x, ‖∫ y, U x y ∂μ‖ ≤ M := fun x => by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun y => hM x y)
  have h2 : ‖∫ x, U x b ∂μ‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun x => hM x b)
  have h3 : ‖∫ x, ∫ y, U x y ∂μ ∂μ‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hin)
  have e1 := norm_add_le (U a b - (∫ x, U a x ∂μ) - ∫ x, U x b ∂μ) (∫ x, ∫ y, U x y ∂μ ∂μ)
  have e2 := norm_sub_le (U a b - ∫ x, U a x ∂μ) (∫ x, U x b ∂μ)
  have e3 := norm_sub_le (U a b) (∫ x, U a x ∂μ)
  have e4 := hin a
  have e5 := hM a b
  unfold centreKernel
  linarith

/-- Pair term bound: the pair score is bounded by the score bound times the kernel bound. -/
theorem gg2_pair_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} {Mk : ℝ} (hKb : ∀ x, ‖K x‖ ≤ Mk) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (x y : Phase) : ‖pairScore f K s x y‖ ≤ 2 * C * Mk := by
  unfold pairScore
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 := shell_score_norm_le hf hs x
  have h2 := shell_score_norm_le hf hs y
  have h3 := hKb (x.1 - y.1)
  have h4 : ‖score f s x - score f s y‖ ≤ 2 * C := by
    linarith [norm_sub_le (score f s x) (score f s y)]
  exact mul_le_mul h4 h3 (norm_nonneg _) (by linarith [hf.C_pos])

/-- The clamped, weighted centred integrand, as a function of the two marks and the lag. -/
noncomputable def gg2Integrand (f : ℝ → Phase → ℝ) (K : Pos → Pos) (φ : ℝ → ℝ → Phase → Phase)
    (t τ b : ℝ) (p1 p2 : Phase) (u : ℝ) : ℝ :=
  (1 - tpClamp b u / τ) * centredScore f K (t + tpClamp b u)
    (φ (t + tpClamp b u) t p1) (φ (t + tpClamp b u) t p2)

/-- Joint continuity of the clamped integrand in the two marks and the lag. -/
theorem gg2_clamp_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ) {t τ b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b) :
    Continuous (fun q : (Phase × Phase) × ℝ => gg2Integrand f K φ t τ b q.1.1 q.1.2 q.2) := by
  have hC := tpClamp_continuous b
  have hcl : ∀ u, t + tpClamp b u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hb u).1], by linarith [(tpClamp_mem hb u).2]⟩
  have hphi1 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp b q.2) t q.1.1) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp b q.2, t, q.1.1))
      hflow.joint_continuous
      (((continuous_const.add (hC.comp continuous_snd))).prodMk
        (continuous_const.prodMk (continuous_fst.comp continuous_fst))).continuousOn
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hphi2 : ContinuousOn (fun q : (Phase × Phase) × ℝ => φ (t + tpClamp b q.2) t q.1.2) univ :=
    ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ => (t + tpClamp b q.2, t, q.1.2))
      hflow.joint_continuous
      (((continuous_const.add (hC.comp continuous_snd))).prodMk
        (continuous_const.prodMk (continuous_snd.comp continuous_fst))).continuousOn
      (fun q _ => ⟨hcl q.2, ht, Set.mem_univ _⟩)
  have hJ : ContinuousOn (fun q : (Phase × Phase) × ℝ =>
      centredScore f K (t + tpClamp b q.2) (φ (t + tpClamp b q.2) t q.1.1)
        (φ (t + tpClamp b q.2) t q.1.2)) univ :=
    ContinuousOn.comp (g := fun r : ℝ × Phase × Phase => centredScore f K r.1 r.2.1 r.2.2)
      (f := fun q : (Phase × Phase) × ℝ =>
        (t + tpClamp b q.2, φ (t + tpClamp b q.2) t q.1.1, φ (t + tpClamp b q.2) t q.1.2))
      (tp_centredScore_jointCont hf hKc hKodd hKb hM0)
      (ContinuousOn.prodMk
        ((continuous_const.add (hC.comp continuous_snd))).continuousOn
        (ContinuousOn.prodMk hphi1 hphi2))
      (fun q _ => ⟨hcl q.2, Set.mem_univ _, Set.mem_univ _⟩)
  have hW : Continuous (fun q : (Phase × Phase) × ℝ => 1 - tpClamp b q.2 / τ) :=
    continuous_const.sub ((hC.comp continuous_snd).div_const τ)
  unfold gg2Integrand
  exact continuousOn_univ.mp (hW.continuousOn.mul hJ)

/-- Uniform bound on the clamped integrand, given the weight is in `[0,1]`. -/
theorem gg2_integrand_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} {Mk : ℝ} (hKb : ∀ x, ‖K x‖ ≤ Mk)
    {φ : ℝ → ℝ → Phase → Phase} {t τ b : ℝ}
    (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b) (hbτ : b ≤ τ) (hτ : 0 < τ)
    (p1 p2 : Phase) (u : ℝ) :
    ‖gg2Integrand f K φ t τ b p1 p2 u‖ ≤ 8 * C * Mk := by
  have hv := tpClamp_mem hb u
  have hs : t + tpClamp b u ∈ paddedWindow T pad :=
    hcov ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hw : ‖1 - tpClamp b u / τ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    have h1 : tpClamp b u / τ ≤ 1 := (div_le_one hτ).2 (hv.2.trans hbτ)
    have h2 : 0 ≤ tpClamp b u / τ := div_nonneg hv.1 hτ.le
    constructor <;> linarith
  have hcs : ‖centredScore f K (t + tpClamp b u)
      (φ (t + tpClamp b u) t p1) (φ (t + tpClamp b u) t p2)‖ ≤ 8 * C * Mk := by
    unfold centredScore
    have : IsProbabilityMeasure (markLaw f (t + tpClamp b u)) :=
      (markLaw_facts hf _ hs).1
    have h := gg2_centreKernel_bound (markLaw f (t + tpClamp b u))
      (pairScore f K (t + tpClamp b u)) (M := 2 * C * Mk)
      (fun x y => gg2_pair_bound hf hKb hs x y)
      (φ (t + tpClamp b u) t p1) (φ (t + tpClamp b u) t p2)
    exact h.trans (le_of_eq (by ring))
  unfold gg2Integrand
  rw [norm_mul]
  exact (mul_le_mul hw hcs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Time-slice centring: transport of the reference law makes the centred score mean zero. -/
theorem gg2_time_mean_zero {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad) (z : Phase) :
    ∫ z', centredScore f K s (φ s t z) (φ s t z') ∂(markLaw f t) = 0 := by
  obtain ⟨hflow, htr⟩ := hφ
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have : IsProbabilityMeasure (markLaw f s) := (markLaw_facts hf s hs).1
  have hFc : Continuous (φ s t) := by
    have hG : ContinuousOn (fun w : Phase => ((s, t, w) : ℝ × ℝ × Phase)) univ :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
    have h := ContinuousOn.comp (g := fun r : ℝ × ℝ × Phase => φ r.1 r.2.1 r.2.2)
      (f := fun w : Phase => ((s, t, w) : ℝ × ℝ × Phase)) hflow.joint_continuous hG
      (fun w _ => ⟨hs, ht, Set.mem_univ _⟩)
    exact continuousOn_univ.mp h
  have hPc : Continuous (fun p : Phase × Phase => pairScore f K s p.1 p.2) :=
    tp_pairScore_continuous_phase hKc hf hs
  have hm : Continuous (fun p : Phase × Phase => (φ s t p.1, φ s t p.2)) :=
    (hFc.comp continuous_fst).prodMk (hFc.comp continuous_snd)
  have hQc := hPc.comp hm
  have hkey : (fun z' => centredScore f K s (φ s t z) (φ s t z')) =
      fun z' => centreKernel (markLaw f t) (fun x y => pairScore f K s (φ s t x) (φ s t y)) z z' := by
    funext z'
    have hmap : (markLaw f t).map (φ s t) = markLaw f s := htr t ht s hs
    have h := outer_centerKernel_map (markLaw f t) (markLaw f s) (φ s t) hFc.measurable
      hmap (pairScore f K s) hPc.measurable z z'
    unfold centredScore
    exact h.symm
  rw [hkey]
  refine gg2_centreKernel_mean_zero (markLaw f t)
    (fun x y => pairScore f K s (φ s t x) (φ s t y)) hQc.measurable (M := 2 * C * M) ?_ z
  intro x y
  exact gg2_pair_bound hf hKb hs _ _

/-- Core: integrability and centring of the weighted, time-integrated centred score over `[a,b]`. -/
theorem gg2_core {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hKc : Continuous K)
    (hKodd : ∀ x, K (-x) = -K x) {Mk : ℝ} (hKb : ∀ x, ‖K x‖ ≤ Mk)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ) {t τ a b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 ≤ b) (hbτ : b ≤ τ) (hτ : 0 < τ) (z : Phase) :
    Integrable (fun z' => ∫ u in Icc a b, (1 - u / τ) * centredScore f K (t + u)
      (φ (t + u) t z) (φ (t + u) t z')) (markLaw f t) ∧
    ∫ z', (∫ u in Icc a b, (1 - u / τ) * centredScore f K (t + u)
      (φ (t + u) t z) (φ (t + u) t z')) ∂(markLaw f t) = 0 := by
  have hMk : 0 ≤ Mk := (norm_nonneg _).trans (hKb 0)
  have : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  have hcl : ∀ u, t + tpClamp b u ∈ paddedWindow T pad := fun u =>
    hcov ⟨by linarith [(tpClamp_mem hb u).1], by linarith [(tpClamp_mem hb u).2]⟩
  have hΦc : Continuous (fun q : (Phase × Phase) × ℝ => gg2Integrand f K φ t τ b q.1.1 q.1.2 q.2) :=
    gg2_clamp_cont hf hKc hKodd hKb hMk hφ.1 ht hcov hb
  have hΦb : ∀ p1 p2 u, ‖gg2Integrand f K φ t τ b p1 p2 u‖ ≤ 8 * C * Mk :=
    fun p1 p2 u => gg2_integrand_bound hf hKb hcov hb hbτ hτ p1 p2 u
  have hzc : ∀ z0 : Phase, Continuous (fun q : Phase × ℝ => gg2Integrand f K φ t τ b z0 q.1 q.2) :=
    fun z0 => hΦc.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hmeas : Measurable (fun p : Phase × Phase =>
      ∫ u in Icc a b, gg2Integrand f K φ t τ b p.1 p.2 u) :=
    (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Icc a b))
      (f := fun (p : Phase × Phase) (u : ℝ) => gg2Integrand f K φ t τ b p.1 p.2 u)
      hΦc.stronglyMeasurable).measurable
  have hGeq : ∀ z' : Phase, (∫ u in Icc a b, (1 - u / τ) * centredScore f K (t + u)
      (φ (t + u) t z) (φ (t + u) t z')) = ∫ u in Icc a b, gg2Integrand f K φ t τ b z z' u := by
    intro z'
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    unfold gg2Integrand
    rw [tpClamp_of_mem (⟨ha.trans hu.1, hu.2⟩ : u ∈ Icc 0 b)]
  have hfun : (fun z' => ∫ u in Icc a b, (1 - u / τ) * centredScore f K (t + u)
      (φ (t + u) t z) (φ (t + u) t z')) = fun z' => ∫ u in Icc a b, gg2Integrand f K φ t τ b z z' u :=
    funext hGeq
  rw [hfun]
  have hbd : ∀ z' : Phase, ‖∫ u in Icc a b, gg2Integrand f K φ t τ b z z' u‖ ≤
      8 * C * Mk * (volume.restrict (Icc a b)).real univ := fun z' =>
    norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hΦb z z' u)
  have hI1 : Integrable (fun z' => ∫ u in Icc a b, gg2Integrand f K φ t τ b z z' u)
      (markLaw f t) :=
    Integrable.of_bound (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      _ (ae_of_all _ hbd)
  have hprod : Integrable (Function.uncurry fun (x : Phase) (y : ℝ) =>
      gg2Integrand f K φ t τ b z x y) ((markLaw f t).prod (volume.restrict (Icc a b))) :=
    Integrable.of_bound (hzc z).aestronglyMeasurable (8 * C * Mk)
      (ae_of_all _ fun p => hΦb z p.1 p.2)
  have hswap : ∫ x, (∫ u, gg2Integrand f K φ t τ b z x u ∂(volume.restrict (Icc a b)))
      ∂(markLaw f t) =
      ∫ u, (∫ x, gg2Integrand f K φ t τ b z x u ∂(markLaw f t)) ∂(volume.restrict (Icc a b)) :=
    integral_integral_swap hprod
  have hinner : ∀ y : ℝ, ∫ x, gg2Integrand f K φ t τ b z x y ∂(markLaw f t) = 0 := by
    intro y
    unfold gg2Integrand
    rw [integral_const_mul, gg2_time_mean_zero hf hKc hKb hφ ht
      (hcl y) z, mul_zero]
  refine ⟨hI1, ?_⟩
  rw [hswap]
  simp [hinner]

/-- (GG2) `P(z, ·)` is integrable and centred for every `z`: Fubini in `(u, z')`, `markLaw f t` is carried to `markLaw f (t+u)` by `φ (t+u) t`
and `centred_zero_mean` (the centring is against the time-`(t+u)` law); bounded by ST2. -/
theorem shellPrimitive_centred (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, Integrable (shellPrimitive δ N late sh f φ t z) (markLaw f t) ∧
        (∫ z', shellPrimitive δ N late sh f φ t z z' ∂markLaw f t) = 0 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Na, hNa⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  refine ⟨Na, fun N f φ t late sh hN hS z => ?_⟩
  obtain ⟨hr0, -, -, hKc, hKodd, -, hKb, -⟩ := hS.valid
  have hf := hS.data
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hNav : avgTau δ N ≤ pad / 2 := hNa N hN
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos (by linarith) _
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hradpos : 0 < radiusR δ N := by
    unfold radiusR; exact Real.rpow_pos_of_pos (by linarith) _
  have hlag : 0 ≤ lagStart δ N late ∧ lagStart δ N late ≤ lagEnd δ N late ∧
      0 ≤ lagEnd δ N late ∧ lagEnd δ N late ≤ avgTau δ N ∧ lagEnd δ N late ≤ pad / 2 := by
    unfold lagStart lagEnd
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨ha, hab, hb, hbτ, hbp⟩ := hlag
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hbp]⟩
  have hcore := gg2_core hf hKc hKodd hKb hS.flow ht hcov ha hab hb hbτ hτ z
  unfold shellPrimitive
  exact ⟨hcore.1.const_mul (charge N), by rw [integral_const_mul, hcore.2, mul_zero]⟩

end RepulsiveChaos
