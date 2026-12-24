module

public import RepulsiveChaos.Restart.Shell.Taylor.ShellLip
public import RepulsiveChaos.Restart.Infra.FlowC11
public import RepulsiveChaos.Likelihood.ShellProof

/-! ST10: almost-every slice differentiability of the shell primitive. For fixed `z` and
`μ`-a.e. `z'`, the map `e ↦ P(z + U e, z')` is differentiable at `0`. The proof uses a Fubini
argument over the lag window (the kernel sphere is null), the chain rule through the reference
flow (`reference_flow_C11`), and the pointwise lag bound `pt_diff` as domination. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- A cylinder over a sphere in the first factor of `Phase` is Lebesgue-null. -/
lemma volume_sphere_cyl (a : Pos) (c : ℝ) : volume {w : Phase | ‖a - w.1‖ = c} = 0 := by
  have hset : {w : Phase | ‖a - w.1‖ = c} = (Metric.sphere a c) ×ˢ (univ : Set Pos) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_prod, Metric.mem_sphere, Set.mem_univ, and_true,
      dist_eq_norm, norm_sub_rev]
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_sphere, zero_mul]

/-- The cylinder `{w | ‖φ z .1 - φ w .1‖ = c}` is `markLaw`-null, since `φ s t` transports
`markLaw f t` to `markLaw f s`, which is absolutely continuous with respect to volume. -/
lemma markLaw_cyl_null (f : ℝ → Phase → ℝ) {φ : ℝ → ℝ → Phase → Phase} {t s : ℝ}
    (hcont : Continuous (φ s t)) (htr : (markLaw f t).map (φ s t) = markLaw f s)
    (z : Phase) (c : ℝ) :
    markLaw f t {w | ‖(φ s t z).1 - (φ s t w).1‖ = c} = 0 := by
  have hS : MeasurableSet {w : Phase | ‖(φ s t z).1 - w.1‖ = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hpre : {w : Phase | ‖(φ s t z).1 - (φ s t w).1‖ = c} =
      (φ s t) ⁻¹' {w : Phase | ‖(φ s t z).1 - w.1‖ = c} := rfl
  rw [hpre, ← Measure.map_apply hcont.measurable hS, htr]
  unfold markLaw CoulombCutoff.initialMeasure
  exact withDensity_absolutelyContinuous _ _ (volume_sphere_cyl _ c)

/-- Fubini for a jointly continuous family: if each lag slice `{z' | G u z' = c}` is `μ`-null for
`u ∈ I`, then for `μ`-a.e. `z'` the lag set `{u ∈ I | G u z' = c}` is Lebesgue-null. -/
lemma ae_slice_null (μ : Measure Phase) [SFinite μ] {G : ℝ → Phase → ℝ} {c : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hG : Continuous (fun p : ℝ × Phase => G p.1 p.2))
    (h : ∀ u ∈ I, μ {z' | G u z' = c} = 0) :
    ∀ᵐ z' ∂μ, ∀ᵐ u ∂(volume.restrict I), G u z' ≠ c := by
  let p : ℝ → Phase → Prop := fun u z' => G u z' ≠ c ∨ u ∉ I
  have hSc : MeasurableSet {x : ℝ × Phase | G x.1 x.2 = c} :=
    measurableSet_eq_fun hG.measurable measurable_const
  have hPm : MeasurableSet {x : ℝ × Phase | p x.1 x.2} :=
    hSc.compl.union ((measurable_fst hI).compl)
  have hA : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ z' ∂μ, p u z' := by
    refine ae_of_all _ (fun u => ?_)
    by_cases hu : u ∈ I
    · refine ae_iff.2 ?_
      simpa [p, hu] using h u hu
    · exact ae_of_all _ (fun z' => Or.inr hu)
  have hB := (Measure.ae_ae_comm hPm).1 hA
  filter_upwards [hB] with z' hz'
  rw [ae_restrict_iff' hI]
  filter_upwards [hz'] with u hu hmem
  exact hu.resolve_right (fun h' => h' hmem)

/-- Real algebra closing the pointwise lag Lipschitz bound. -/
lemma lag_alg (d c0 K1 M r L m : ℝ) (hd : 0 ≤ d) (hK1 : 0 ≤ K1) (hM : 0 < M) (hr : 0 < r)
    (hL : 0 < L) (hm : m ≤ 1) :
    c0 * d + K1 * d / M ^ 2 * (1 + m / (r / L)) ≤ (c0 + K1 / M ^ 2 * (1 + L / r)) * d := by
  have h1 : m / (r / L) ≤ L / r := by
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hr.le
    exact mul_le_of_le_one_left hL.le hm
  have hk : 0 ≤ K1 / M ^ 2 := div_nonneg hK1 (sq_nonneg M)
  have h2 : K1 * d / M ^ 2 * (1 + m / (r / L)) ≤ K1 / M ^ 2 * (1 + L / r) * d := by
    have e1 : K1 * d / M ^ 2 * (1 + m / (r / L)) = K1 / M ^ 2 * (1 + m / (r / L)) * d := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk) hd
  have e2 : (c0 + K1 / M ^ 2 * (1 + L / r)) * d = c0 * d + K1 / M ^ 2 * (1 + L / r) * d := by ring
  rw [e2]
  linarith

/-- The shell centred score, as a function of its first argument, is differentiable at a point
where the kernel is differentiable at the relative position (the row term is `C²` by ST7). -/
lemma centredScore_diffAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {K : Pos → Pos} {s : ℝ} (hs : s ∈ paddedWindow T pad) {cr : ℝ}
    (hK : ∀ x : Pos, ‖x‖ ≠ cr → DifferentiableAt ℝ K x)
    (hrow : ∀ a : Phase, DifferentiableAt ℝ (fun z => ∫ w, pairScore f K s z w ∂markLaw f s) a)
    (a b : Phase) (hab : ‖a.1 - b.1‖ ≠ cr) :
    DifferentiableAt ℝ (fun x => centredScore f K s x b) a := by
  have hsc : Differentiable ℝ (score f s) := shell_score_differentiable hf hs
  have hKa : DifferentiableAt ℝ (fun x : Phase => K (x.1 - b.1)) a :=
    (hK _ hab).comp a (by fun_prop)
  have hp : DifferentiableAt ℝ (fun x => pairScore f K s x b) a := by
    unfold pairScore
    exact DifferentiableAt.inner ℝ ((hsc a).sub (differentiableAt_const _)) hKa
  have heq : (fun x => centredScore f K s x b) =
      fun x => ((pairScore f K s x b - ∫ w, pairScore f K s x w ∂markLaw f s) -
        ∫ w, pairScore f K s w b ∂markLaw f s) +
        ∫ x', ∫ y, pairScore f K s x' y ∂markLaw f s ∂markLaw f s := rfl
  rw [heq]
  exact ((hp.sub (hrow a)).sub (differentiableAt_const _)).add (differentiableAt_const _)

/-- Dominated differentiation of a lag integral at `0`, with a Lipschitz bound on a ball and an
integrable Lipschitz constant. The derivative is measurable because the integrand is jointly
continuous. -/
lemma dominated_diffAt_zero (Ψ : Phase → ℝ → ℝ) (a b ρ : ℝ) (hρ : 0 < ρ) (A : ℝ → ℝ)
    (hcont : Continuous (fun p : Phase × ℝ => Ψ p.1 p.2))
    (hA : IntegrableOn A (Icc a b)) (hA0 : ∀ u, 0 ≤ A u)
    (hlip : ∀ᵐ u ∂(volume.restrict (Icc a b)), ∀ e ∈ Metric.ball (0 : Phase) ρ,
      ∀ e' ∈ Metric.ball (0 : Phase) ρ, ‖Ψ e u - Ψ e' u‖ ≤ A u * ‖e - e'‖)
    (hdiff : ∀ᵐ u ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ (fun e => Ψ e u) 0) :
    DifferentiableAt ℝ (fun e => ∫ u in Icc a b, Ψ e u) 0 := by
  have hcont' : Continuous (fun p : ℝ × Phase => Ψ p.2 p.1) := hcont.comp continuous_swap
  have hmeas : Measurable (fun p : ℝ × Phase => fderiv ℝ (fun e => Ψ e p.1) p.2) :=
    measurable_fderiv_with_param ℝ (f := fun (u : ℝ) (e : Phase) => Ψ e u) hcont'
  have hF' : AEStronglyMeasurable (fun u => fderiv ℝ (fun e => Ψ e u) 0)
      (volume.restrict (Icc a b)) :=
    (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hF_meas : ∀ᶠ x in 𝓝 (0 : Phase), AEStronglyMeasurable (fun u => Ψ x u)
      (volume.restrict (Icc a b)) :=
    Eventually.of_forall fun x =>
      (hcont.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun u => Ψ 0 u) (volume.restrict (Icc a b)) :=
    (hcont.comp ((continuous_const (y := (0 : Phase))).prodMk continuous_id)).continuousOn.integrableOn_Icc
  have hlip' : ∀ᵐ u ∂(volume.restrict (Icc a b)), LipschitzOnWith (Real.nnabs (A u))
      (fun e => Ψ e u) (Metric.ball (0 : Phase) ρ) := by
    filter_upwards [hlip] with u hu
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [Real.coe_nnabs, abs_of_nonneg (hA0 u), Real.dist_eq, dist_eq_norm]
    exact hu x hx y hy
  have hderiv : ∀ᵐ u ∂(volume.restrict (Icc a b)),
      HasFDerivAt (fun e => Ψ e u) (fderiv ℝ (fun e => Ψ e u) 0) 0 := by
    filter_upwards [hdiff] with u hu
    exact hu.hasFDerivAt
  have hh := hasFDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict (Icc a b))
    (x₀ := (0 : Phase)) (s := Metric.ball (0 : Phase) ρ)
    (F := fun e u => Ψ e u) (F' := fun u => fderiv ℝ (fun e => Ψ e u) 0) (bound := A)
    (Metric.ball_mem_nhds 0 hρ) hF_meas hF_int hF' hlip' hA hderiv
  exact hh.2.differentiableAt

/-- The lag integrand of the shell primitive, with the lag clamped to `[0, L]`. It agrees with the
primitive's integrand on `[0, L]` and is jointly continuous. -/
noncomputable def slicePsi (f : ℝ → Phase → ℝ) (K : Pos → Pos) (N : ℕ)
    (φ : ℝ → ℝ → Phase → Phase) (t L τ : ℝ) (z z' e : Phase) (u : ℝ) : ℝ :=
  (1 - tpClamp L u / τ) *
    centredScore f K (t + tpClamp L u) (φ (t + tpClamp L u) t (z + stepUnscale N e))
      (φ (t + tpClamp L u) t z')

lemma flowClamp_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hflow : ReferenceFlow T pad f φ) {t L : ℝ} (ht : t ∈ paddedWindow T pad)
    (hW : ∀ v ∈ Icc 0 L, t + v ∈ paddedWindow T pad) (hL : 0 ≤ L)
    {X : Type*} [TopologicalSpace X] {uu : X → ℝ} {gg : X → Phase}
    (hu : Continuous uu) (hg : Continuous gg) :
    Continuous (fun x => φ (t + tpClamp L (uu x)) t (gg x)) := by
  have hmap : ∀ x, (t + tpClamp L (uu x), t, gg x) ∈
      paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun x => ⟨hW _ (tpClamp_mem hL _), ht, mem_univ _⟩
  have hc : Continuous (fun x => (t + tpClamp L (uu x), t, gg x)) :=
    (continuous_const.add ((tpClamp_continuous L).comp hu)).prodMk (continuous_const.prodMk hg)
  exact hflow.joint_continuous.comp_continuous hc hmap

lemma clampCentred_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {t L : ℝ} (ht : t ∈ paddedWindow T pad)
    (hW : ∀ v ∈ Icc 0 L, t + v ∈ paddedWindow T pad) (hL : 0 ≤ L)
    {X : Type*} [TopologicalSpace X] {uu : X → ℝ} {g1 g2 : X → Phase}
    (hu : Continuous uu) (h1 : Continuous g1) (h2 : Continuous g2) :
    Continuous (fun x => centredScore f K (t + tpClamp L (uu x))
      (φ (t + tpClamp L (uu x)) t (g1 x)) (φ (t + tpClamp L (uu x)) t (g2 x))) := by
  have hmap : ∀ x, (t + tpClamp L (uu x), φ (t + tpClamp L (uu x)) t (g1 x),
      φ (t + tpClamp L (uu x)) t (g2 x)) ∈
      paddedWindow T pad ×ˢ (univ ×ˢ (univ : Set Phase)) :=
    fun x => mk_mem_prod (hW _ (tpClamp_mem hL _)) (mk_mem_prod (mem_univ _) (mem_univ _))
  have hc : Continuous (fun x => (t + tpClamp L (uu x), φ (t + tpClamp L (uu x)) t (g1 x),
      φ (t + tpClamp L (uu x)) t (g2 x))) :=
    (continuous_const.add ((tpClamp_continuous L).comp hu)).prodMk
      ((flowClamp_cont hflow ht hW hL hu h1).prodMk (flowClamp_cont hflow ht hW hL hu h2))
  have hcc := (tp_centredScore_jointCont hf hKc hKodd hKb hM0).comp_continuous hc hmap
  exact hcc

lemma slicePsi_cont {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hflow : ReferenceFlow T pad f φ)
    {K : Pos → Pos} (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x) {M : ℝ}
    (hKb : ∀ x, ‖K x‖ ≤ M) (hM0 : 0 ≤ M) {N : ℕ} {t L τ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hW : ∀ v ∈ Icc 0 L, t + v ∈ paddedWindow T pad) (hL : 0 ≤ L)
    (z z' : Phase) :
    Continuous (fun p : Phase × ℝ => slicePsi f K N φ t L τ z z' p.1 p.2) := by
  have hS : Continuous (fun e : Phase => stepUnscale N e) := by
    unfold stepUnscale; fun_prop
  have hg1 : Continuous (fun p : Phase × ℝ => z + stepUnscale N p.1) :=
    continuous_const.add (hS.comp continuous_fst)
  unfold slicePsi
  exact (continuous_const.sub (((tpClamp_continuous L).comp continuous_snd).div_const τ)).mul
    (clampCentred_cont hf hflow hKc hKodd hKb hM0 ht hW hL continuous_snd hg1 continuous_const)

/-- (ST10) For fixed `z`, the shell primitive is differentiable at `e = 0` for `μ`-a.e. `z'`:
Fubini over the lag window gives a.e. `z'` for which the kernel sphere is avoided for a.e. lag,
the chain rule through `reference_flow_C11` gives the pointwise derivative in `e`, and `pt_diff`
(with visit ball `8`) dominates the lag integrand; `dominated_diffAt_zero` concludes. -/
theorem shell_gradient_ae_slice (δ σ T pad Cdata cdata Csh : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCsh : 0 < Csh) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
      (late : Bool) (sh : RestartShell), N₀ ≤ N →
      ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh →
      ∀ z : Phase, ∀ᵐ z' ∂markLaw f t,
        HasFDerivAt (fun e : Phase => shellPrimitive δ N late sh f φ t (z+stepUnscale N e) z')
          (shellGradient δ N late sh f φ t z z') 0 := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨0, fun N f φ t late sh _ hS => absurd hS.data.pad_pos (not_lt.2 hp)⟩
  obtain ⟨N₁, hN₁⟩ := outer_avgTau_eventually δ hδ' (pad / 2) (by linarith)
  obtain ⟨B7, hB7, N₂, hN₂⟩ := shell_row_terms_C2 δ σ T pad Cdata cdata Csh hδ hδ' hσ hσ' hCsh
  obtain ⟨Λ, -, hC11⟩ := reference_flow_C11 T pad Cdata cdata
  refine ⟨max N₁ N₂, fun N f φ t late sh hN hS z => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hf := hS.data
  obtain ⟨hflow, htr⟩ := hS.flow
  obtain ⟨hr0, hrR, -, hKc, hKodd, hKs, hKb, -, -, hKcd, -, -, hKL⟩ := hS.valid
  have hC0 : 0 < Cdata := hf.C_pos
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast (le_trans (by norm_num) hS.two_le)
  have hNpos : (0:ℝ) < N := by linarith
  have hτ : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hNpos _
  have hτ1 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hNav : avgTau δ N ≤ pad / 2 := hN₁ N hN1
  have hrad : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
  have hsp1 := spacingD_le_radiusR δ hδ hδ' N hN1r
  have hsp2 := spacingD_le_avgTau δ hδ hδ' N hN1r
  have hlag0 : 0 ≤ lagStart δ N late := by unfold lagStart; split_ifs <;> linarith
  have hlagab : lagStart δ N late ≤ lagEnd δ N late := by
    unfold lagStart lagEnd; split_ifs <;> linarith
  have hLpos : 0 < lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hLav : lagEnd δ N late ≤ avgTau δ N := by unfold lagEnd; split_ifs <;> linarith
  have hLhalf : lagEnd δ N late ≤ pad / 2 := le_trans hLav hNav
  have hL1 : lagEnd δ N late ≤ 1 := le_trans hLav hτ1
  have hrL : sh.r ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have hDL : spacingD N ≤ lagEnd δ N late := by unfold lagEnd; split_ifs <;> linarith
  have ht : t ∈ paddedWindow T pad := ⟨by linarith [hS.time.1], by linarith [hS.time.2]⟩
  have hcov : Icc t (t + lagEnd δ N late) ⊆ paddedWindow T pad := by
    intro x hx
    exact ⟨by linarith [hS.time.1, hx.1], by linarith [hS.time.2, hx.2, hLhalf]⟩
  have hτwin : ∀ u ∈ Icc 0 (lagEnd δ N late), t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hM : 0 < max sh.r (coreRadius δ N) := lt_of_lt_of_le hr0 (le_max_left _ _)
  have hr1 : sh.r ≤ 1 := le_trans hrL hL1
  have hrow : ∀ s ∈ paddedWindow T pad,
      ContDiff ℝ 1 (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) ∧
      ∀ z : Phase, ‖fderiv ℝ (fun z : Phase => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) z‖ ≤
        B7 * sh.r ^ 3 / (max sh.r (coreRadius δ N)) ^ 2 := by
    intro s hs
    obtain ⟨hc, hb⟩ := hN₂ N f φ t sh hN2 hS s hs
    refine ⟨hc.of_le (by norm_num), fun z => ?_⟩
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by norm_num) z
  have hrowD : ∀ s ∈ paddedWindow T pad, ∀ a : Phase,
      DifferentiableAt ℝ (fun z => ∫ w, pairScore f sh.kernel s z w ∂markLaw f s) a :=
    fun s hs a => ((hN₂ N f φ t sh hN2 hS s hs).1.differentiable (by norm_num)) a
  have hKdiff : ∀ x : Pos, ‖x‖ ≠ coreRadius δ N → DifferentiableAt ℝ sh.kernel x := fun x hx =>
    (hKcd.contDiffAt ((isOpen_ne_fun continuous_norm
      (continuous_const (y := coreRadius δ N))).mem_nhds hx)).differentiableAt (by norm_num)
  have hdiffφ : ∀ u ∈ Icc 0 (lagEnd δ N late), ∀ w : Phase,
      DifferentiableAt ℝ (φ (t + u) t) w := by
    intro u hu w
    have hu1 : |t + u - t| ≤ 1 := by
      rw [show t + u - t = u by ring, abs_of_nonneg hu.1]; linarith [hu.2]
    exact (hC11 f hf φ hS.flow t ht (t + u) (hτwin u hu) hu1).1 w
  have hcontφ : ∀ u ∈ Icc 0 (lagEnd δ N late), Continuous (φ (t + u) t) := fun u hu =>
    continuous_iff_continuousAt.2 fun w => (hdiffφ u hu w).continuousAt
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  -- constants (ball = 8)
  have hE : 0 < Real.exp (1 + Cdata) := Real.exp_pos _
  have hρ0 : 0 < 1 / (1 + Real.exp (1 + Cdata)) := div_pos one_pos (by linarith)
  have hρE : (1 + Real.exp (1 + Cdata)) * (1 / (1 + Real.exp (1 + Cdata))) ≤ 4 := by
    have h1 : (1 + Real.exp (1 + Cdata)) * (1 / (1 + Real.exp (1 + Cdata))) = 1 := by
      field_simp
    rw [h1]; norm_num
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = B7 * Real.exp (1 + Cdata) * sh.r ^ 3 /
      (max sh.r (coreRadius δ N)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = Cdata * Csh * (Real.exp (1 + Cdata) +
      2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) * (1 / (1 + Real.exp (1 + Cdata))) +
      2 * (1 + Real.exp (1 + Cdata)) * 8) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = K1 / (max sh.r (coreRadius δ N)) ^ 2 *
      (1 + lagEnd δ N late / sh.r) := ⟨_, rfl⟩
  have hK1nn : 0 ≤ K1 := by
    rw [hK1]
    have hin : 0 ≤ Real.exp (1 + Cdata) + 2 * (1 + Real.exp (1 + Cdata)) * Real.exp (1 + Cdata) *
        (1 / (1 + Real.exp (1 + Cdata))) + 2 * (1 + Real.exp (1 + Cdata)) * 8 := by positivity
    exact mul_nonneg (mul_nonneg hC0.le hCsh.le) hin
  have hc0nn : 0 ≤ c0 := by
    rw [hc0]
    exact div_nonneg (mul_nonneg (mul_nonneg hB7.le hE.le) (pow_nonneg hr0.le 3)) (sq_nonneg _)
  have hc1nn : 0 ≤ c1 := by
    rw [hc1]
    exact mul_nonneg (div_nonneg hK1nn (sq_nonneg _))
      (add_nonneg zero_le_one (div_nonneg hLpos.le hr0.le))
  -- the null set of lags on the kernel sphere, for a.e. z'
  have hG1 : Continuous (fun p : ℝ × Phase => φ (t + tpClamp (lagEnd δ N late) p.1) t z) :=
    flowClamp_cont hflow ht hτwin hLpos.le continuous_fst (gg := fun _ => z) continuous_const
  have hG2 : Continuous (fun p : ℝ × Phase => φ (t + tpClamp (lagEnd δ N late) p.1) t p.2) :=
    flowClamp_cont hflow ht hτwin hLpos.le continuous_fst continuous_snd
  have hGc : Continuous (fun p : ℝ × Phase => ‖(φ (t + tpClamp (lagEnd δ N late) p.1) t z).1 -
      (φ (t + tpClamp (lagEnd δ N late) p.1) t p.2).1‖) :=
    continuous_norm.comp ((continuous_fst.comp hG1).sub (continuous_fst.comp hG2))
  have hnull : ∀ᵐ z' ∂markLaw f t,
      ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
        ‖(φ (t + tpClamp (lagEnd δ N late) u) t z).1 -
          (φ (t + tpClamp (lagEnd δ N late) u) t z').1‖ ≠ coreRadius δ N :=
    ae_slice_null (markLaw f t)
      (G := fun u z' => ‖(φ (t + tpClamp (lagEnd δ N late) u) t z).1 -
        (φ (t + tpClamp (lagEnd δ N late) u) t z').1‖)
      (c := coreRadius δ N) measurableSet_Icc hGc (fun u hu => by
        have hu' : u ∈ Icc 0 (lagEnd δ N late) := ⟨le_trans hlag0 hu.1, hu.2⟩
        have hcu : tpClamp (lagEnd δ N late) u = u := tpClamp_of_mem hu'
        have h0 := markLaw_cyl_null f (hcontφ u hu') (htr t ht (t + u) (hτwin u hu')) z
          (coreRadius δ N)
        simpa only [hcu] using h0)
  filter_upwards [hnull] with z' hz'
  have hz2 := (ae_restrict_iff' measurableSet_Icc).1 hz'
  -- the lag window data
  have hXc : ContinuousOn (fun u => (φ (t + u) t z).1 - (φ (t + u) t z').1)
      (Icc 0 (lagEnd δ N late)) :=
    (continuous_fst.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z)).sub
      (continuous_fst.comp_continuousOn (flow_lag_continuousOn hflow ht hτwin z'))
  have hone := shell_visit_integrable (ρ := 8 * sh.r) (V := fun _ : ℝ => (0 : Pos)) hr0.le hXc
    continuousOn_const
  have hsub : Icc (lagStart δ N late) (lagEnd δ N late) ⊆ Icc 0 (lagEnd δ N late) :=
    Icc_subset_Icc hlag0 le_rfl
  have hind : IntegrableOn (fun u => if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * sh.r
      then (1:ℝ) else 0) (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    have h1 := (hone.mono_set hsub).const_mul (1 / sh.r)
    refine IntegrableOn.congr_fun h1 ?_ measurableSet_Icc
    intro u _
    by_cases hc : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * sh.r
    · simp only [hc, if_true, norm_zero, add_zero, min_eq_right hr1]
      field_simp
    · simp [hc]
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ → ℝ, ∀ u, A u = c0 + c1 *
      (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * sh.r then 1 else 0) :=
    ⟨fun u => c0 + c1 * (if ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * sh.r then 1 else 0),
      fun u => rfl⟩
  have hA : IntegrableOn A (Icc (lagStart δ N late) (lagEnd δ N late)) := by
    have hc0int : IntegrableOn (fun _ : ℝ => c0) (Icc (lagStart δ N late) (lagEnd δ N late)) :=
      integrableOn_const
    refine IntegrableOn.congr_fun (hc0int.add (hind.const_mul c1)) ?_ measurableSet_Icc
    intro u _
    simp only [Pi.add_apply, hA_eq u]
  have hA0 : ∀ u, 0 ≤ A u := by
    intro u
    rw [hA_eq u]
    exact add_nonneg hc0nn (mul_nonneg hc1nn (by split_ifs <;> norm_num))
  obtain ⟨ρb, hρb⟩ : ∃ ρb : ℝ, ρb = (1 / (1 + Real.exp (1 + Cdata))) *
      (sh.r / lagEnd δ N late) / 2 := ⟨_, rfl⟩
  have hρbpos : 0 < ρb := by
    rw [hρb]
    exact div_pos (mul_pos hρ0 (div_pos hr0 hLpos)) two_pos
  -- Lipschitz bound on the ball, lag by lag
  have hlip : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      ∀ e ∈ Metric.ball (0 : Phase) ρb, ∀ e' ∈ Metric.ball (0 : Phase) ρb,
        ‖slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N) z z' e u -
          slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N) z z' e' u‖ ≤
            A u * ‖e - e'‖ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ (fun u hu e he e' he' => ?_)
    have hu' : u ∈ Icc 0 (lagEnd δ N late) := ⟨le_trans hlag0 hu.1, hu.2⟩
    have he1 : ‖e‖ < ρb := mem_ball_zero_iff.1 he
    have he2 : ‖e'‖ < ρb := mem_ball_zero_iff.1 he'
    have hn : ‖e‖ + ‖e'‖ ≤ (1 / (1 + Real.exp (1 + Cdata))) * (sh.r / lagEnd δ N late) := by
      linarith [hρb]
    have hw0 : 0 ≤ 1 - u / avgTau δ N := sub_nonneg.2 ((div_le_one hτ).2 (le_trans hu'.2 hLav))
    have hw1 : 1 - u / avgTau δ N ≤ 1 := by
      have : 0 ≤ u / avgTau δ N := div_nonneg hu'.1 hτ.le
      linarith
    simp only [slicePsi, tpClamp_of_mem hu']
    rw [hA_eq u, ← mul_sub, norm_mul, Real.norm_of_nonneg hw0]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
    refine (pt_diff hf hflow ht hcov hLpos hL1 hN1r hDL hKb hKL hKs hrow hB7.le hCsh.le hr0 hM hrL
      (le_refl (8:ℝ)) hρ0.le hρE hu' z z' e e' hn).trans ?_
    by_cases hc : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≤ 8 * sh.r
    · simp only [hc, if_true, mul_one, hc0, hc1, hK1]
      exact lag_alg ‖e - e'‖ _ _ _ _ _ _ (norm_nonneg _) (by rw [← hK1]; exact hK1nn) hM hr0
        hLpos (min_le_left _ _)
    · simp only [hc, if_false, mul_zero, add_zero, hc0]
      simp
  -- differentiability at 0 of each lag integrand, off the kernel sphere
  have hdiff : ∀ᵐ u ∂(volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))),
      DifferentiableAt ℝ (fun e => slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N)
        z z' e u) 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hz2] with u hu hmem
    have hu' : u ∈ Icc 0 (lagEnd δ N late) := ⟨le_trans hlag0 hmem.1, hmem.2⟩
    have hG := hu hmem
    have hX : ‖(φ (t + u) t z).1 - (φ (t + u) t z').1‖ ≠ coreRadius δ N := by
      simpa only [tpClamp_of_mem hu'] using hG
    have hs : t + u ∈ paddedWindow T pad := hτwin u hu'
    have hcen := centredScore_diffAt hf hs hKdiff (hrowD (t + u) hs) (φ (t + u) t z)
      (φ (t + u) t z') hX
    have h0 : z + stepUnscale N (0 : Phase) = z := by simp [stepUnscale]
    have hSd : DifferentiableAt ℝ (fun e : Phase => z + stepUnscale N e) 0 := by
      unfold stepUnscale; fun_prop
    have hinner : DifferentiableAt ℝ (fun e : Phase => φ (t + u) t (z + stepUnscale N e)) 0 := by
      have hφ0 : DifferentiableAt ℝ (φ (t + u) t) (z + stepUnscale N (0 : Phase)) := by
        rw [h0]; exact hdiffφ u hu' z
      exact hφ0.comp (0 : Phase) hSd
    have hcen0 : DifferentiableAt ℝ
        (fun x : Phase => centredScore f sh.kernel (t + u) x (φ (t + u) t z'))
        (φ (t + u) t (z + stepUnscale N (0 : Phase))) := by
      rw [h0]; exact hcen
    have hmain := hcen0.comp (0 : Phase) hinner
    simp only [slicePsi, tpClamp_of_mem hu']
    exact (differentiableAt_const _).mul hmain
  have hD2 : DifferentiableAt ℝ (fun e : Phase => ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N) z z' e u) 0 :=
    dominated_diffAt_zero (fun e u => slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N)
      z z' e u) (lagStart δ N late) (lagEnd δ N late) ρb hρbpos A
      (slicePsi_cont hf hflow hKc hKodd hKb (div_nonneg hCsh.le (sq_nonneg _)) ht hτwin hLpos.le
        z z')
      hA hA0 hlip hdiff
  have hfun : (fun e : Phase => shellPrimitive δ N late sh f φ t (z + stepUnscale N e) z') =
      fun e => charge N * ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
        slicePsi f sh.kernel N φ t (lagEnd δ N late) (avgTau δ N) z z' e u := by
    funext e
    unfold shellPrimitive
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc (fun u hu => ?_)
    have hu' : u ∈ Icc 0 (lagEnd δ N late) := ⟨le_trans hlag0 hu.1, hu.2⟩
    simp only [slicePsi, tpClamp_of_mem hu']
  have hD : DifferentiableAt ℝ (fun e : Phase => shellPrimitive δ N late sh f φ t
      (z + stepUnscale N e) z') 0 := by
    rw [hfun]
    exact hD2.const_mul _
  exact hD.hasFDerivAt

end RepulsiveChaos
