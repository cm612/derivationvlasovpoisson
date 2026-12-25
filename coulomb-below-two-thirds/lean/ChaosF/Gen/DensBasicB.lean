module

public import ChaosF.Gen.DensBasic

/-! # Density copies of Part D lemmas (`dns_`): `DensData` (or `BaseData` where the equation or the field clause is used) in place of `RepulsiveData`.

Bodies as in RepulsiveChaos; only the hypothesis type changes. -/

@[expose] public section

namespace ChaosF

section

open RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open scoped ENNReal NNReal

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

theorem dns_referenceFlow_exists_proof (hf : BaseData T pad C c f) :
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
  have hw (w : W) := dns_reference_local_flow hf w.property.1 w.property.2.1 w.property.2.2
  choose ψ hψ using hw
  have hpair {s t : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) :
      ∃ w : W, s ∈ I w ∧ t ∈ I w := by
    obtain ⟨a,b,ha,hb,hab,hs',ht'⟩ := dns_reference_window_pair hf.toDensData hs ht
    exact ⟨⟨(a,b),ha,hb,hab⟩,hs',ht'⟩
  let φ : ℝ → ℝ → Phase → Phase := fun s t z =>
    if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z
  have hglue (w : W) {s t : ℝ} (hs : s ∈ I w) (ht : t ∈ I w) (z : Phase) :
      φ s t z = ψ w s t z := by
    have hex : ∃ w : W, s ∈ I w ∧ t ∈ I w := ⟨w,hs,ht⟩
    change (if h : ∃ w : W, s ∈ I w ∧ t ∈ I w then ψ h.choose s t z else z) = _
    rw [dite_eq_left hex]
    exact dns_reference_local_unique hf hex.choose.property.1 hex.choose.property.2.1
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
        (((hf.smooth4.contDiffAt (hopen.mem_nhds ⟨hr,mem_univ _⟩)).differentiableAt (by norm_num))).hasFDerivAt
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

end

section

open RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open scoped ENNReal NNReal


theorem dns_referenceFlow_exists {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ ∧
      ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s) := by
  exact dns_referenceFlow_exists_proof hf

end

section

open RepulsiveChaos
open MeasureTheory Set CoulombCutoff
open scoped ENNReal
open scoped ENNReal NNReal


theorem dns_repulsive_density_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) ∧
    (∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖))) ∧
    (∀ x, Integrable (fun v : Pos => f t (x,v))) ∧
    (∀ x, 0 ≤ spatialDensity f t x ∧
      spatialDensity f t x ≤ C*∫ v : Pos, Real.exp (-(c*‖v‖))) := by
  have hc : ContDiff ℝ 4 (f t) := by
    rw [← contDiffOn_univ]
    apply hf.smooth4.comp (t := paddedWindow T pad ×ˢ (univ : Set Phase))
      (contDiff_const.prodMk contDiff_id).contDiffOn
    intro z hz
    exact ⟨ht,Set.mem_univ _⟩
  have hdec : ∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖)) := by
    intro z
    have h := hf.density_derivatives t ht z 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
    refine ⟨(hf.positive t ht z).le,h.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
    have hs := mul_nonneg hf.c_pos.le (norm_nonneg z.1)
    linarith
  have hint : ∀ x, Integrable (fun v : Pos => f t (x,v)) := by
    intro x
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
      (hc.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf.positive t ht (x,v))]
    exact (hdec (x,v)).2
  refine ⟨hc,hdec,hint,?_⟩
  intro x
  refine ⟨integral_nonneg (fun v => (hdec (x,v)).1),?_⟩
  unfold spatialDensity
  rw [← integral_const_mul]
  exact integral_mono (hint x) ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
    (fun v => (hdec (x,v)).2)

theorem dns_repulsive_field_lipschitz {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∀ x y, ‖E f t x-E f t y‖ ≤ C*‖x-y‖ := by
  obtain ⟨hc,hdec,hint,hρ⟩ := dns_repulsive_density_bounds hf.toDensData ht
  let I := ∫ v : Pos, Real.exp (-(c*‖v‖))
  have hI : 0 ≤ I := integral_nonneg (fun v => (Real.exp_pos _).le)
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hnorm : ∀ v x y : Pos, |f t (x,v)-f t (y,v)| ≤
      C*Real.exp (-(c*‖v‖))*‖x-y‖ := by
    intro v x y
    let S := {z : Phase | z.2 = v}
    have hS : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      change p.2 = v at hp
      change q.2 = v at hq
      change a • p.2 + b • q.2 = v
      rw [hp,hq,← add_smul,hab,one_smul]
    have hder : ∀ z ∈ S, ‖fderiv ℝ (f t) z‖ ≤ C*Real.exp (-(c*‖v‖)) := by
      intro z hz
      have h := hf.density_derivatives t ht z 1 (by omega)
      rw [norm_iteratedFDeriv_one] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
      change z.2 = v at hz
      rw [hz]
      nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1)]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hc.differentiable (by norm_num) z) hder hS
      (show (y,v) ∈ S from rfl) (show (x,v) ∈ S from rfl)
    simpa [Real.norm_eq_abs,Prod.norm_def] using h
  have hρlip : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤ C*I*‖x-y‖ := by
    intro x y
    unfold spatialDensity
    rw [← integral_sub (hint x) (hint y),← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le
      ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul (C*‖x-y‖))
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]; linarith [hnorm v x y])
    rw [integral_const_mul] at h
    change _ ≤ C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*‖x-y‖
    linarith
  have hρi : Integrable (spatialDensity f t) := (hf.probability t ht).1.integral_prod_left
  have hρH : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤
      2*C*I*‖x-y‖^(1/2 : ℝ) := by
    intro x y
    by_cases hz : x = y
    · simp [hz]
    have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    by_cases hxy : ‖x-y‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge hpos hxy (show (1/2 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      refine (hρlip x y).trans ?_
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ C*I by positivity)
      nlinarith [mul_nonneg (show 0 ≤ C*I by positivity) (Real.rpow_nonneg (norm_nonneg (x-y)) (1/2 : ℝ))]
    · have h := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) (show 0 ≤ (1/2 : ℝ) by norm_num)
      have hxy' : |spatialDensity f t x-spatialDensity f t y| ≤ 2*C*I := by
        have h1 := hρ x; have h2 := hρ y
        have hx := h1.2; have hy := h2.2
        change _ ≤ C*I at hx hy
        exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
      exact hxy'.trans (by nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*C*I by exact mul_nonneg (by positivity) hI)])
  obtain ⟨K,_,hK⟩ := kernelConv_C1_holder (α := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hE : ContDiff ℝ 1 (E f t) := by
    change ContDiff ℝ 1 (selfField 1 f t)
    rw [selfField_eq_kernelConv]
    apply (hK 1 (spatialDensity f t) (C*I) (2*C*I) hρi (fun x => ?_) hρH).1
    rw [abs_of_nonneg (hρ x).1]
    exact (hρ x).2
  intro x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hE.differentiable (by norm_num) z)
    (fun z _ => ?_) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have h := hf.field_derivatives t ht (z,0) 1 (by omega)
  rw [norm_iteratedFDeriv_one] at h
  exact h

theorem dns_repulsive_position_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x : Pos) (r : ℝ) (hr : 0 < r) :
    initialMeasure (f t) {z | ‖x-z.1‖ ≤ r} ≤ ENNReal.ofReal
      (C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*spatialBallConstant*r^3) := by
  obtain ⟨hc,hdec,hint,hρ⟩ := dns_repulsive_density_bounds hf ht
  let S := Metric.closedBall x r
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hset : {z : Phase | ‖x-z.1‖ ≤ r} = Prod.fst ⁻¹' S := by
    ext z
    simp [S,Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
  rw [hset, initialMeasure, withDensity_apply _ (hS.preimage measurable_fst)]
  rw [← lintegral_indicator (hS.preimage measurable_fst)]
  have hm : Measurable ((Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z))) :=
    hc.continuous.measurable.ennreal_ofReal.indicator (hS.preimage measurable_fst)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
    lintegral_prod _ hm.aemeasurable]
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c*‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  let M := C*∫ v : Pos, Real.exp (-(c*‖v‖))
  have hM : 0 ≤ M := mul_nonneg hf.C_pos.le hI
  have hfibre : ∀ y : Pos, (∫⁻ v : Pos,
      (Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) ≤
        S.indicator (fun _ => ENNReal.ofReal M) y := by
    intro y
    by_cases hy : y ∈ S
    · have hh : (fun v : Pos => (Prod.fst ⁻¹' S).indicator (fun z : Phase => ENNReal.ofReal (f t z)) (y,v)) =
        (fun v : Pos => ENNReal.ofReal (f t (y,v))) := by
          funext v; exact Set.indicator_of_mem (show (y,v) ∈ Prod.fst ⁻¹' S from hy) _
      rw [hh, Set.indicator_of_mem hy]
      rw [← ofReal_integral_eq_lintegral_ofReal (hint y) (Filter.Eventually.of_forall
        (fun v => (hdec (y,v)).1))]
      exact ENNReal.ofReal_le_ofReal (hρ y).2
    · simp [Set.indicator,hy]
  refine (lintegral_mono hfibre).trans ?_
  rw [lintegral_indicator hS, lintegral_const]
  simp only [Measure.restrict_apply_univ]
  have h := mul_le_mul_right (spatial_ball_bound x r hr.le) (ENNReal.ofReal M)
  rw [← ENNReal.ofReal_mul hM] at h
  convert h using 1; simp [M,mul_assoc,mul_comm,mul_left_comm]

end

section

open RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open scoped ENNReal NNReal

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

lemma dns_spatial_le (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    CoulombCutoff.spatialDensity f t x ≤ rhoBound Cd cd := by
  unfold CoulombCutoff.spatialDensity rhoBound
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => (hf.positive t ht (x, v)).le)
    ((expNorm_integrable hf.c_pos).const_mul Cd) (Filter.Eventually.of_forall fun v => ?_)
  have h := (dns_density_bound hf ht (x, v)).2
  dsimp only at h
  have hle : Real.exp (-cd * (‖x‖ + ‖v‖)) ≤ Real.exp (-cd * ‖v‖) := by
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x, hf.c_pos]
  exact h.trans (mul_le_mul_of_nonneg_left hle hf.C_pos.le)

lemma dns_spatial_nonneg (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    0 ≤ CoulombCutoff.spatialDensity f t x :=
  integral_nonneg fun v => (hf.positive t ht (x, v)).le

end

section

open RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
open scoped ENNReal NNReal


theorem dns_stop_padded {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) : Icc 0 T ⊆ paddedWindow T pad :=
  fun _ ht => ⟨(neg_lt_zero.mpr hf.pad_pos).trans_le ht.1,
    ht.2.trans_lt (lt_add_of_pos_right T hf.pad_pos)⟩

end

section

open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal NNReal


lemma dns_weight_density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) (z : Phase) :
    Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
  obtain ⟨_, hbd⟩ := dns_density_bound hf ht z
  have hexp : Real.exp (ψ z) ≤ Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hψ z)
  have hfpos := (dns_density_bound hf ht z).1
  calc Real.exp (ψ z) * f t z
      ≤ (Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖)) * (Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖))) :=
        mul_le_mul hexp hbd hfpos.le (by positivity)
    _ = Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
        have key : Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) * Real.exp (cd / 2 * ‖z.2‖) =
            Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← key]; ring

lemma dns_weight_integrable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    Integrable (fun z => Real.exp (ψ z) * f t z) := by
  have hcd : 0 < cd := hf.c_pos
  have hbd : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  refine Integrable.mono' hbd ?_ ?_
  · have hc := dns_density_continuous hf ht
    exact ((Real.measurable_exp.comp hψm).mul hc.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 : 0 ≤ Real.exp (ψ z) * f t z := mul_nonneg (Real.exp_pos _).le (hf.positive t ht z).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact dns_weight_density_bound hf ht hψ z

lemma dns_weight_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    ∫ z, Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
        ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
  have hcd : 0 < cd := hf.c_pos
  have hint := dns_weight_integrable hf ht hψm hψ
  have hbd_int : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  calc ∫ z, Real.exp (ψ z) * f t z
      ≤ ∫ z, Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) :=
        integral_mono hint hbd_int (fun z => dns_weight_density_bound hf ht hψ z)
    _ = Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
          ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
        rw [integral_const_mul]
        congr 1
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (fun x : Pos => Real.exp (-cd * ‖x‖))
          (fun v : Pos => Real.exp (-(cd / 2) * ‖v‖))

end

end ChaosF
