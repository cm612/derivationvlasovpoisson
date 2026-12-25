module

public import ChaosF.Gen.Defs

/-! # Density copies of Part D lemmas (`dns_`): `DensData` (or `BaseData` where the equation or the field clause is used) in place of `RepulsiveData`.

Bodies as in RepulsiveChaos; only the hypothesis type changes. -/

@[expose] public section

namespace ChaosF

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal
open scoped ENNReal NNReal


lemma dns_dens_contDiffAt {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ContDiffAt ℝ 4 (f t) z := by
  have hop : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hmem : (paddedWindow T pad ×ˢ (univ : Set Phase)) ∈ nhds (t, z) :=
    (hop.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
  have h1 : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (t, z) := hf.smooth4.contDiffAt hmem
  have h2 : ContDiffAt ℝ 4 (fun w : Phase => (t, w)) z := contDiffAt_const.prodMk contDiffAt_id
  exact h1.comp z h2

lemma dns_dens_contDiff {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) :=
  contDiff_iff_contDiffAt.2 fun z => dns_dens_contDiffAt hf ht z

end

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal NNReal


lemma dns_density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 < f t z ∧ f t z ≤ Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) := by
  refine ⟨hf.positive t ht z, ?_⟩
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h

lemma dns_density_continuous {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h1 : ContinuousOn (fun z : Phase => f t z) univ := by
    have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ univ) :=
      hf.smooth4.continuousOn
    have hmap : ContinuousOn (fun z : Phase => (t, z)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hc.comp hmap (fun z _ => ⟨ht, mem_univ z⟩))
  exact continuousOn_univ.mp h1

end

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal
open scoped ENNReal NNReal


theorem dns_markLaw_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, IsProbabilityMeasure (markLaw f t) ∧
      (∀ N : ℕ, productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t)) := by
  intro t ht
  refine ⟨⟨?_⟩, fun N => rfl⟩
  obtain ⟨hint, hone⟩ := hf.probability t ht
  rw [markLaw, CoulombCutoff.initialMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (hf.positive t ht z).le), hone, ENNReal.ofReal_one]

end

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal
open scoped ENNReal NNReal


lemma dns_oneLaw_finite {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : IsFiniteMeasure (oneLaw f t) :=
  isFiniteMeasure_withDensity_ofReal (hf.probability t ht).1.2

end

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal
open scoped ENNReal NNReal


lemma dns_phase_probability_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1

end

section

open RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open scoped ENNReal NNReal

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

theorem dns_reference_slice_envelope (hf : DensData T pad C c f) {t : ℝ}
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

theorem dns_reference_slice_smooth (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 4 (f t) := by
  apply contDiffOn_univ.mp
  exact hf.smooth4.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun z _ => ⟨ht,mem_univ _⟩)

theorem dns_reference_spatial_bounds (hf : DensData T pad C c f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ paddedWindow T pad,
      (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ M) ∧
      Integrable (spatialDensity f t) ∧ (∫ x, spatialDensity f t x) = 1 ∧
      (∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ M * ‖x-y‖) := by
  let w : Pos → ℝ := fun v => C * Real.exp (-(c*‖v‖))
  have hw : Integrable w := (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C
  have hw0 : ∀ v, 0 ≤ w v := fun v => mul_nonneg hf.C_pos.le (Real.exp_pos _).le
  let M := ∫ v, w v
  refine ⟨M,integral_nonneg hw0,fun t ht => ?_⟩
  have hsm := dns_reference_slice_smooth hf ht
  have hslice : ∀ x : Pos, Integrable (fun v : Pos => f t (x,v)) := fun x =>
    hw.mono' (hsm.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (dns_reference_slice_envelope hf ht (x,v)).1]; exact (dns_reference_slice_envelope hf ht (x,v)).2.1)
  have hmass := (hf.probability t ht).1
  have hρint : Integrable (spatialDensity f t) := by
    unfold spatialDensity
    exact hmass.integral_prod_left
  have hρmass : (∫ x, spatialDensity f t x) = 1 := by
    unfold spatialDensity
    rw [← integral_prod _ hmass]
    exact (hf.probability t ht).2
  refine ⟨fun x => ⟨integral_nonneg fun v => (hf.positive t ht _).le,integral_mono (hslice x) hw fun v =>
      (dns_reference_slice_envelope hf ht (x,v)).2.1⟩,hρint,hρmass,?_⟩
  intro x y
  have hpt (v : Pos) : |f t (x,v)-f t (y,v)| ≤ w v * ‖x-y‖ := by
    have hs : Convex ℝ ((univ : Set Pos) ×ˢ ({v} : Set Pos)) := convex_univ.prod (convex_singleton v)
    have hh := hs.norm_image_sub_le_of_norm_fderiv_le
      (f := f t) (C := w v)
      (fun z _ => (hsm.differentiable (by norm_num)).differentiableAt)
      (fun z hz => by
        have hv : z.2 = v := (mem_singleton_iff.mp hz.2)
        simpa [w,hv] using (dns_reference_slice_envelope hf ht z).2.2)
      (show (y,v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
      (show (x,v) ∈ (univ : Set Pos) ×ˢ ({v} : Set Pos) by simp)
    simpa [Real.norm_eq_abs,Prod.norm_def] using hh
  unfold spatialDensity
  rw [← integral_sub (hslice x) (hslice y)]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_mul_const]
  exact integral_mono ((hslice x).sub (hslice y)).abs (hw.mul_const _) hpt

theorem dns_reference_field_lip (hf : BaseData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, LipschitzWith (⟨C,hf.C_pos.le⟩ : NNReal) (E f t) := by
  obtain ⟨M,hM,hB⟩ := dns_reference_spatial_bounds hf.toDensData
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
  have hb := hf.field_derivatives t ht (x,0) 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at hb
  exact hb

theorem dns_reference_clamped_field (hf : BaseData T pad C c f)
    (k : ℝ → ℝ) (hk : Continuous k) (hki : ∀ t, k t ∈ paddedWindow T pad) :
    Continuous (fun p : ℝ × Pos => E f (k p.1) p.2) := by
  obtain ⟨M,hM,hB⟩ := dns_reference_spatial_bounds hf.toDensData
  let ρ : ℝ → Pos → ℝ := fun t => spatialDensity f (k t)
  let hD := fun t => hB (k t) (hki t)
  have hρabs : ∀ t x, |ρ t x| ≤ M := fun t x => by
    rw [abs_of_nonneg ((hD t).1 x).1]; exact ((hD t).1 x).2
  have hρint : ∀ t, Integrable (ρ t) := fun t => (hD t).2.1
  have hc : Continuous (fun p : ℝ × Phase => f (k p.1) p.2) := by
    exact hf.smooth4.continuousOn.comp_continuous
      ((hk.comp continuous_fst).prodMk continuous_snd) (fun p => ⟨hki _,mem_univ _⟩)
  have hptw : ∀ t₀ x, Tendsto (fun t => ρ t x) (𝓝 t₀) (𝓝 (ρ t₀ x)) := by
    intro t₀ x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => C * Real.exp (-(c * ‖v‖))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => (hc.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (hf.positive _ (hki t) _).le]
        exact (dns_reference_slice_envelope hf.toDensData (hki t) (x,v)).2.1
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
  exact hU.tendsto_comp ((dns_reference_field_lip hf (k t₀) (hki t₀)).continuous.continuousAt)
    (continuous_snd.tendsto _)

theorem dns_reference_local_flow (hf : BaseData T pad C c f) {a b : ℝ}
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
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) := dns_reference_clamped_field hf k hk hki
  have hGL : ∀ t, LipschitzWith (⟨C,hf.C_pos.le⟩ : NNReal) (G t) :=
    fun t => dns_reference_field_lip hf (k t) (hki t)
  have hFc : Continuous (Function.uncurry (vlasovField G)) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hGc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFL := lipschitzWith_vlasovField hGL
  obtain ⟨ψ,hψ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  refine ⟨ψ,hψ.self,?_,fun r s t z => (timedepFlow_comp hFc hFL hψ r s t z).symm,
    hψ.continuous_joint hFL,fun s t => vlasovFlow_measurePreserving hGc hGL hψ s t⟩
  intro t z s hs
  simpa [vlasovField,G,hke s hs] using hψ.deriv t z s

theorem dns_reference_local_unique (hf : BaseData T pad C c f)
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
      (fun _ => dns_reference_field_lip hf u hpad) u
    exact h
  have htI : t ∈ Ioo (max a a') (min b b') := ⟨max_lt ht.1 ht'.1,lt_min ht.2 ht'.2⟩
  have hsI : s ∈ Ioo (max a a') (min b b') := ⟨max_lt hs.1 hs'.1,lt_min hs.2 hs'.2⟩
  exact ODE_solution_unique_of_mem_Ioo (K := K) (v := vlasovField (E f)) (s := fun _ => univ)
    (fun u hu => (hL u hu).lipschitzOnWith) htI
    (fun u hu => ⟨hd t z u ⟨(le_max_left _ _).trans_lt hu.1,hu.2.trans_le (min_le_left _ _)⟩,mem_univ _⟩)
    (fun u hu => ⟨hd' t z u ⟨(le_max_right _ _).trans_lt hu.1,hu.2.trans_le (min_le_right _ _)⟩,mem_univ _⟩)
    (by rw [hself,hself']) hsI

theorem dns_reference_window_pair (_hf : DensData T pad C c f) {s t : ℝ}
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

end

end ChaosF
