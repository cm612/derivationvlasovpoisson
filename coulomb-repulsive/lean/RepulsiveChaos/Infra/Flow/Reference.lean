module

public import RepulsiveChaos.Infra.Flow.Density
public import CoulombCutoff.Infra.VP.LocalClass
public import CoulombCutoff.Infra.VP.LocalFlow

/-! S2/F3: reference characteristics on the padded time window. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- Restrict the jointly smooth data to one padded time. -/
theorem reference_slice_smooth (hf : RepulsiveData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 4 (f t) := by
  apply contDiffOn_univ.mp
  exact hf.smooth.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun z _ => ⟨ht,mem_univ _⟩)

/-- Both the density and its first derivative have a velocity-integrable envelope. -/
theorem reference_slice_envelope (hf : RepulsiveData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 ≤ f t z ∧ f t z ≤ C * Real.exp (-(c * ‖z.2‖)) ∧
      ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-(c * ‖z.2‖)) := by
  have h0 := hf.density_derivatives t ht z 0 (by norm_num)
  have h1 := hf.density_derivatives t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hf.positive t ht z).le] at h0
  rw [norm_iteratedFDeriv_one] at h1
  have htail : C * Real.exp (-c*(‖z.1‖+‖z.2‖)) ≤ C * Real.exp (-(c*‖z.2‖)) := by
    apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
    rw [Real.exp_le_exp]; nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1)]
  exact ⟨(hf.positive t ht z).le,h0.trans htail,h1.trans htail⟩

/-- Uniform boundedness, positivity, mass and spatial Lipschitz control of the marginal. -/
theorem reference_spatial_bounds (hf : RepulsiveData T pad C c f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ paddedWindow T pad,
      (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ M) ∧
      Integrable (spatialDensity f t) ∧ (∫ x, spatialDensity f t x) = 1 ∧
      (∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ M * ‖x-y‖) := by
  let w : Pos → ℝ := fun v => C * Real.exp (-(c*‖v‖))
  have hw : Integrable w := (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C
  have hw0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg hf.C_pos.le (Real.exp_pos _).le
  let M := ∫ v, w v
  refine ⟨M,integral_nonneg hw0,fun t ht => ?_⟩
  have hsm := reference_slice_smooth hf ht
  have hslice : ∀ x : Pos, Integrable (fun v : Pos => f t (x,v)) := fun x =>
    hw.mono' (hsm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (reference_slice_envelope hf ht (x,v)).1]; exact (reference_slice_envelope hf ht (x,v)).2.1)
  have hmass := (hf.probability t ht).1
  have hρint : Integrable (spatialDensity f t) := by
    unfold spatialDensity
    exact hmass.integral_prod_left
  have hρmass : (∫ x, spatialDensity f t x) = 1 := by
    unfold spatialDensity
    rw [← integral_prod _ hmass]
    exact (hf.probability t ht).2
  refine ⟨fun x => ⟨integral_nonneg fun v => (hf.positive t ht _).le,integral_mono (hslice x) hw fun v =>
      (reference_slice_envelope hf ht (x,v)).2.1⟩,hρint,hρmass,?_⟩
  intro x y
  have hpt (v : Pos) : |f t (x,v)-f t (y,v)| ≤ w v * ‖x-y‖ := by
    have hs : Convex ℝ ((univ : Set Pos) ×ˢ ({v} : Set Pos)) := convex_univ.prod (convex_singleton v)
    have hh := hs.norm_image_sub_le_of_norm_fderiv_le
      (f := f t) (C := w v)
      (fun z _ => (hsm.differentiable (by norm_num)).differentiableAt)
      (fun z hz => by
        have hv : z.2 = v := (mem_singleton_iff.mp hz.2)
        simpa [w,hv] using (reference_slice_envelope hf ht z).2.2)
      (show (y,v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
      (show (x,v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
    simpa [Real.norm_eq_abs,Prod.norm_def] using hh
  unfold spatialDensity
  rw [← integral_sub (hslice x) (hslice y)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  exact integral_mono ((hslice x).sub (hslice y)).abs (hw.mul_const _) hpt


/-- The spatial Coulomb field is genuinely differentiable; its assumed derivative
bound is thus a Lipschitz bound, not merely a bound on a default fderiv. -/
theorem reference_field_lip (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, LipschitzWith (⟨C,hf.C_pos.le⟩ : NNReal) (E f t) := by
  obtain ⟨M,hM,hB⟩ := reference_spatial_bounds hf
  obtain ⟨K,hK,hconv⟩ := kernelConv_C1_holder (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  intro t ht
  have h := hB t ht
  have habs : ∀ x, |spatialDensity f t x| ≤ M := fun x => by
    rw [abs_of_nonneg (h.1 x).1]; exact (h.1 x).2
  have hH : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤ M * ‖x-y‖ ^ (1/2:ℝ) := by
    intro x y
    by_cases hr : ‖x-y‖ ≤ 1
    · exact (h.2.2.2 x y).trans (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (norm_nonneg _) hr (by norm_num)) hM)
    · have hab : |spatialDensity f t x-spatialDensity f t y| ≤ M := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [(h.1 x).1,(h.1 x).2,(h.1 y).1,(h.1 y).2]
      exact hab.trans (le_mul_of_one_le_right hM
        (Real.one_le_rpow (le_of_lt (lt_of_not_ge hr)) (by norm_num)))
  have hdiff : ContDiff ℝ 1 (E f t) := by
    unfold E
    rw [selfField_eq_kernelConv]
    exact (hconv 1 _ M M h.2.1 habs hH).1
  apply lipschitzWith_of_nnNorm_fderiv_le (hdiff.differentiable one_ne_zero)
  intro x
  change ‖fderiv ℝ (E f t) x‖ ≤ C
  have hb := hf.field_score_derivatives t ht (x,0) 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hb
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) hb

/-- Extending a padded reference density by any continuous time clamp gives
a globally jointly continuous and uniformly spatially Lipschitz field. -/
theorem reference_clamped_field (hf : RepulsiveData T pad C c f)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : ∀ t, k t ∈ paddedWindow T pad) :
    Continuous (fun p : ℝ × Pos => E f (k p.1) p.2) := by
  obtain ⟨M,hM,hB⟩ := reference_spatial_bounds hf
  let ρ : ℝ → Pos → ℝ := fun t => spatialDensity f (k t)
  let hD := fun t => hB (k t) (hki t)
  have hρabs : ∀ t x, |ρ t x| ≤ M := fun t x => by
    rw [abs_of_nonneg ((hD t).1 x).1]; exact ((hD t).1 x).2
  have hρint : ∀ t, Integrable (ρ t) := fun t => (hD t).2.1
  have hc : Continuous (fun p : ℝ × Phase => f (k p.1) p.2) := by
    exact hf.smooth.continuousOn.comp_continuous
      ((hk.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hki _,mem_univ _⟩)
  have hptw : ∀ t₀ x, Tendsto (fun t => ρ t x) (𝓝 t₀) (𝓝 (ρ t₀ x)) := by
    intro t₀ x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => C * Real.exp (-(c * ‖v‖))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => (hc.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (hf.positive _ (hki t) _).le]
        exact (reference_slice_envelope hf (hki t) (x,v)).2.1
    · exact (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul _
    · exact ae_of_all _ fun v => (hc.tendsto (t₀,(x,v))).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hL1 : ∀ t₀, Tendsto (fun t => ∫ x, |ρ t x - ρ t₀ x|) (𝓝 t₀) (𝓝 0) := fun t₀ =>
    tendsto_integral_abs_sub_of_tendsto hρint (hρint t₀) (fun t x => ((hD t).1 x).1)
      (fun t => by rw [(hD t).2.2.1, (hD t₀).2.2.1]) (hptw t₀)
  have hdiff : ∀ t s x, E f (k t) x - E f (k s) x =
      kernelConv 1 (fun y => ρ t y - ρ s y) x := by
    intro t s x
    unfold E
    rw [selfField_eq_kernelConv, selfField_eq_kernelConv]
    unfold kernelConv
    rw [← integral_sub (integrable_kernelConv_integrand 1 (hρint t) (hρabs t) x)
      (integrable_kernelConv_integrand 1 (hρint s) (hρabs s) x)]
    congr 1; funext y; rw [sub_smul]
  have hsub : ∀ t s x, |ρ t x - ρ s x| ≤ M := fun t s x => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [((hD t).1 x).1, ((hD t).1 x).2, ((hD s).1 x).1, ((hD s).1 x).2]
  have hunif : ∀ t₀, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x,
      ‖E f (k t) x - E f (k t₀) x‖ < ε := by
    intro t₀ ε hε
    set K := 4 * Real.pi * M with hK
    have hK0 : 0 ≤ K := by positivity
    set r := ε / (4 * (K + 1)) with hr_def
    have hr : 0 < r := by positivity
    set η := ε * r ^ 2 / 4 with hη_def
    have hη : 0 < η := by positivity
    filter_upwards [(hL1 t₀).eventually (gt_mem_nhds hη)] with t ht x
    rw [hdiff]
    have hb := norm_kernelConv_le 1 (ρ := fun y => ρ t y - ρ t₀ y)
      ((hρint t).sub (hρint t₀)) (hsub t t₀) hr x
    set I := ∫ y, |ρ t y - ρ t₀ y| with hI
    have h1 : K * r ≤ ε / 4 := by
      rw [hr_def, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (r ^ 2)⁻¹ * I ≤ ε / 4 := by
      calc _ ≤ (r ^ 2)⁻¹ * η := mul_le_mul_of_nonneg_left ht.le (by positivity)
           _ = ε / 4 := by rw [hη_def]; field_simp
    calc _ ≤ |(1:ℝ)| * (4 * Real.pi * r * M + (r ^ 2)⁻¹ * I) := hb
      _ = K * r + (r ^ 2)⁻¹ * I := by rw [hK]; simp; ring
      _ < ε := by linarith
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hU : TendstoUniformly (fun p : ℝ × Pos => E f (k p.1)) (E f (k t₀))
      (𝓝 (t₀, x₀)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(continuous_fst.tendsto (t₀, x₀)).eventually (hunif t₀ ε hε)] with p hp x
    rw [dist_eq_norm, norm_sub_rev]; exact hp x
  exact hU.tendsto_comp ((reference_field_lip hf (k t₀) (hki t₀)).continuous.continuousAt)
    (continuous_snd.tendsto _)

/-- A single closed subinterval of the padded window admits a frozen
globally defined flow, which is the true reference flow on its interior. -/
theorem reference_local_flow (hf : RepulsiveData T pad C c f) {a b : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a < b) :
    ∃ ψ : ℝ → ℝ → Phase → Phase,
      (∀ t z, ψ t t z = z) ∧
      (∀ t z s, s ∈ Ioo a b →
        HasDerivAt (fun u => ψ u t z) ((ψ s t z).2,E f s (ψ s t z).1) s) ∧
      (∀ r s t z, ψ r s (ψ s t z) = ψ r t z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2) ∧
      (∀ s t, MeasurePreserving (ψ s t) volume volume) := by
  let k : ℝ → ℝ := fun t => max a (min b t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hki : ∀ t, k t ∈ paddedWindow T pad := fun t =>
    ⟨ha.1.trans_le (le_max_left _ _), (max_le hab.le (min_le_left _ _)).trans_lt hb.2⟩
  have hke : ∀ t ∈ Ioo a b, k t = t := fun t ht => by
    dsimp [k]; rw [min_eq_right ht.2.le,max_eq_right ht.1.le]
  let G : ℝ → Pos → Pos := fun t => E f (k t)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) := reference_clamped_field hf k hk hki
  have hGL : ∀ t, LipschitzWith (⟨C,hf.C_pos.le⟩ : NNReal) (G t) :=
    fun t => reference_field_lip hf (k t) (hki t)
  have hFc : Continuous (Function.uncurry (vlasovField G)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hGc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFL := lipschitzWith_vlasovField hGL
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  refine ⟨ψ,hψ.self,?_,fun r s t z => (timedepFlow_comp hFc hFL hψ r s t z).symm,
    hψ.continuous_joint hFL,fun s t => vlasovFlow_measurePreserving hGc hGL hψ s t⟩
  intro t z s hs
  simpa [vlasovField,G,hke s hs] using hψ.deriv t z s

/-- The local global extensions agree when the two endpoints lie in their shared
open interval, by time-dependent ODE uniqueness. -/
theorem reference_local_unique (hf : RepulsiveData T pad C c f)
    {a b a' b' : ℝ} {ψ ψ' : ℝ → ℝ → Phase → Phase}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad)
    (hself : ∀ t z, ψ t t z = z) (hself' : ∀ t z, ψ' t t z = z)
    (hd : ∀ t z s, s ∈ Ioo a b →
        HasDerivAt (fun u => ψ u t z) ((ψ s t z).2,E f s (ψ s t z).1) s)
    (hd' : ∀ t z s, s ∈ Ioo a' b' →
        HasDerivAt (fun u => ψ' u t z) ((ψ' s t z).2,E f s (ψ' s t z).1) s)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hs' : s ∈ Ioo a' b') (ht' : t ∈ Ioo a' b') (z : Phase) :
    ψ s t z = ψ' s t z := by
  let K : NNReal := max 1 ⟨C,hf.C_pos.le⟩
  have hL (u : ℝ) (hu : u ∈ Ioo (max a a') (min b b')) :
      LipschitzWith K (vlasovField (E f) u) := by
    have hpad : u ∈ paddedWindow T pad :=
      ⟨ha.1.trans_le ((le_max_left a a').trans hu.1.le),
        ((hu.2.le.trans (min_le_left b b'))).trans_lt hb.2⟩
    -- The product drift bound is pointwise in time.
    have h := lipschitzWith_vlasovField (G := fun _ => E f u)
      (fun _ => reference_field_lip hf u hpad) u
    exact h
  have htI : t ∈ Ioo (max a a') (min b b') := ⟨max_lt ht.1 ht'.1,lt_min ht.2 ht'.2⟩
  have hsI : s ∈ Ioo (max a a') (min b b') := ⟨max_lt hs.1 hs'.1,lt_min hs.2 hs'.2⟩
  exact ODE_solution_unique_of_mem_Ioo (K := K) (v := vlasovField (E f)) (s := fun _ => univ)
    (fun u hu => (hL u hu).lipschitzOnWith) htI
    (fun u hu => ⟨hd t z u ⟨(le_max_left _ _).trans_lt hu.1,hu.2.trans_le (min_le_left _ _)⟩,mem_univ _⟩)
    (fun u hu => ⟨hd' t z u ⟨(le_max_right _ _).trans_lt hu.1,hu.2.trans_le (min_le_right _ _)⟩,mem_univ _⟩)
    (by rw [hself,hself']) hsI

/-- Any two times in the open padded interval share a closed subinterval
in whose interior they both lie. -/
theorem reference_window_pair (_hf : RepulsiveData T pad C c f) {s t : ℝ}
    (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
    ∃ a b : ℝ, a ∈ paddedWindow T pad ∧ b ∈ paddedWindow T pad ∧ a < b ∧
      s ∈ Ioo a b ∧ t ∈ Ioo a b := by
  let a := (-pad + min s t)/2
  let b := (T+pad + max s t)/2
  have hmin : -pad < min s t := lt_min hs.1 ht.1
  have hmax : max s t < T+pad := max_lt hs.2 ht.2
  have hal : -pad < a := by dsimp [a]; linarith
  have har : a < min s t := by dsimp [a]; linarith
  have hbl : max s t < b := by dsimp [b]; linarith
  have hbr : b < T+pad := by dsimp [b]; linarith
  have hs' : s ∈ Ioo a b := ⟨har.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hbl⟩
  have ht' : t ∈ Ioo a b := ⟨har.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hbl⟩
  exact ⟨a,b,⟨hal,hs'.1.trans hs.2⟩,⟨hs.1.trans hs'.2,hbr⟩,hs'.1.trans hs'.2,hs',ht'⟩


/-- Glue frozen flows on overlapping subintervals and transport the reference
density by the chain rule on the padded interval. -/
theorem referenceFlow_exists_proof (hf : RepulsiveData T pad C c f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ ∧
      ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s) := by
  classical
  let W := {p : ℝ × ℝ // p.1 ∈ paddedWindow T pad ∧ p.2 ∈ paddedWindow T pad ∧ p.1 < p.2}
  let I (w : W) := Ioo w.val.1 w.val.2
  have hI (w : W) : I w ⊆ paddedWindow T pad := fun _ h =>
    ⟨w.property.1.1.trans h.1,h.2.trans w.property.2.1.2⟩
  have hw (w : W) := reference_local_flow hf w.property.1 w.property.2.1 w.property.2.2
  choose ψ hψ using hw
  have hpair {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
      ∃ w : W, s ∈ I w ∧ t ∈ I w := by
    obtain ⟨a,b,ha,hb,hab,hs',ht'⟩ := reference_window_pair hf hs ht
    exact ⟨⟨(a,b),ha,hb,hab⟩,hs',ht'⟩
  let φ : ℝ → ℝ → Phase → Phase := fun s t z =>
    if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z
  have hglue (w : W) {s t : ℝ} (hs : s ∈ I w) (ht : t ∈ I w) (z : Phase) :
      φ s t z = ψ w s t z := by
    have hex : ∃ w : W, s ∈ I w ∧ t ∈ I w := ⟨w,hs,ht⟩
    change (if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z) = _
    rw [dite_eq_left hex]
    exact reference_local_unique hf hex.choose.property.1 hex.choose.property.2.1
      (hψ hex.choose).1 (hψ w).1 (hψ hex.choose).2.1 (hψ w).2.1
      hex.choose_spec.1 hex.choose_spec.2 hs ht z
  have hself : ∀ t ∈ paddedWindow T pad, ∀ z, φ t t z = z := by
    intro t ht z
    obtain ⟨w,hw,_⟩ := hpair ht ht
    rw [hglue w hw hw,(hψ w).1]
  have hd : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad, ∀ z,
      HasDerivAt (fun u => φ u t z) ((φ s t z).2,E f s (φ s t z).1) s := by
    intro t ht s hs z
    obtain ⟨w,hs',ht'⟩ := hpair hs ht
    have he : (fun u => ψ w u t z) =ᶠ[𝓝 s] (fun u => φ u t z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
      exact (hglue w hu ht' z).symm
    rw [hglue w hs' ht']
    exact ((hψ w).2.1 t z s hs').congr_of_eventuallyEq he.symm
  have hcomp : ∀ r ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      ∀ t ∈ paddedWindow T pad, ∀ z, φ r s (φ s t z) = φ r t z := by
    intro r hr s hs t ht z
    have hmin : min r (min s t) ∈ paddedWindow T pad := by
      exact ⟨lt_min hr.1 (lt_min hs.1 ht.1),(min_le_left _ _).trans_lt hr.2⟩
    have hmax : max r (max s t) ∈ paddedWindow T pad := by
      exact ⟨hr.1.trans_le (le_max_left _ _),max_lt hr.2 (max_lt hs.2 ht.2)⟩
    obtain ⟨w,hwmin,hwmax⟩ := hpair hmin hmax
    have hr' : r ∈ I w := ⟨hwmin.1.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hwmax.2⟩
    have hs' : s ∈ I w := ⟨hwmin.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hwmax.2⟩
    have ht' : t ∈ I w := ⟨hwmin.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hwmax.2⟩
    rw [hglue w hr' hs',hglue w hs' ht',hglue w hr' ht',(hψ w).2.2.1]
  have hjoint : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
      (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase))) := by
    intro p hp
    obtain ⟨w,hs,ht⟩ := hpair hp.1 hp.2.1
    have he : (fun q : ℝ × ℝ × Phase => ψ w q.1 q.2.1 q.2.2) =ᶠ[𝓝 p]
        (fun q => φ q.1 q.2.1 q.2.2) := by
      have hs' : ∀ᶠ q : ℝ × ℝ × Phase in 𝓝 p, q.1 ∈ I w :=
        continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)
      have ht' : ∀ᶠ q : ℝ × ℝ × Phase in 𝓝 p, q.2.1 ∈ I w :=
        continuous_snd.fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
      filter_upwards [hs',ht'] with q hq hq'
      exact (hglue w hq hq' q.2.2).symm
    exact ((hψ w).2.2.2.1.continuousAt.congr he).continuousWithinAt
  refine ⟨φ,⟨hself,hd,hcomp,hjoint⟩,?_⟩
  intro s hs t ht
  obtain ⟨w,hs',ht'⟩ := hpair hs ht
  have hmp : MeasurePreserving (φ s t) volume volume := by
    rw [show φ s t = ψ w s t from funext (hglue w hs' ht')]
    exact (hψ w).2.2.2.2 s t
  refine ⟨hmp,?_⟩
  have hconst (a b : ℝ) (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (z : Phase) :
      f a (φ a b z) = f b z := by
    have hD : ∀ r ∈ paddedWindow T pad, HasDerivAt (fun r => f r (φ r b z)) 0 r := by
      intro r hr
      have hcurve := (hasDerivAt_id r).prodMk (hd b hb r hr z)
      have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
      have hF : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
          (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (r,φ r b z)) (r,φ r b z) :=
        (((hf.smooth.contDiffAt (hopen.mem_nhds ⟨hr,mem_univ _⟩)).differentiableAt (by norm_num))).hasFDerivAt
      exact (hF.comp_hasDerivAt r hcurve).congr_deriv (hf.equation r hr _)
    have h := (show IsOpen (paddedWindow T pad) from isOpen_Ioo).is_const_of_deriv_eq_zero
      (convex_Ioo _ _).isPreconnected
      (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hD r hr).deriv) ha hb
    rwa [hself b hb] at h
  have hcont : ∀ a b, a ∈ I w → b ∈ I w → Continuous (φ a b) := by
    intro a b ha hb
    rw [show φ a b = ψ w a b from funext (hglue w ha hb)]
    exact (hψ w).2.2.2.1.comp (by fun_prop : Continuous (fun z : Phase => (a,b,z)))
  have hinv (a b : ℝ) (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (z : Phase) :
      φ b a (φ a b z) = z := by rw [hcomp b hb a ha b hb,hself b hb]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t hs ht, right_inv := hinv t s ht hs,
      continuous_toFun := hcont s t hs' ht', continuous_invFun := hcont t s ht' hs' }
  unfold CoulombCutoff.initialMeasure
  rw [map_withDensity_of_measurePreserving hmp e.measurableEmbedding (hinv s t hs ht)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [hconst t s ht hs]

end RepulsiveChaos
