module
public import RepulsiveChaos.Step.Rest.PricePairMesh
public import RepulsiveChaos.Step.Exterior.Count

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Joint spatial-velocity box under one reference mark. Uniform in the
centre including arbitrary absolute velocities. -/
theorem phase_box_mass {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) (t : ℝ) (ht : t∈Icc 0 T)
    (z : Phase) (r u : ℝ) (hr : 0<r) (hu : 0<u) :
    markLaw f t {z' | ‖z.1-z'.1‖≤2*r ∧ ‖z.2-z'.2‖≤2*u}≤
      ENNReal.ofReal (729*Cd*ballVol^2*r^3*u^3) := by
  let A := Metric.ball z.1 (3*r) ×ˢ Metric.ball z.2 (3*u)
  have hA : MeasurableSet A := measurableSet_ball.prod measurableSet_ball
  have hsub : {z' : Phase | ‖z.1-z'.1‖≤2*r ∧ ‖z.2-z'.2‖≤2*u}⊆A := by
    intro z' hz
    exact ⟨by rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev];linarith [hz.1],
      by rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev];linarith [hz.2]⟩
  have hpt (z' : Phase) : f t z'≤Cd := by
    refine (dens_val_bound hf (stop_padded hf ht) z').trans ?_
    exact mul_le_of_le_one_right hf.C_pos.le (Real.exp_le_one_iff.mpr (by nlinarith [hf.c_pos,norm_nonneg z'.1,norm_nonneg z'.2]))
  have hv (x : Pos) (R : ℝ) (hR : 0≤R) : volume (Metric.ball x R)=ENNReal.ofReal (R^3*ballVol) := by
    rw [← ball_real_volume x hR,measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  calc
    _ ≤ markLaw f t A := measure_mono hsub
    _ = ∫⁻ z' in A,ENNReal.ofReal (f t z') := by rw [markLaw,CoulombCutoff.initialMeasure,withDensity_apply _ hA]
    _ ≤ ∫⁻ _z' in A,ENNReal.ofReal Cd := lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hpt z')
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Measure.volume_eq_prod,Measure.prod_prod,
        hv z.1 (3*r) (by positivity),hv z.2 (3*u) (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) ballVol_nonneg)]
      rw [← ENNReal.ofReal_mul hf.C_pos.le]
      congr 1;ring

/-- Measurable binary majorant of the dyadic pair visit, built from a finite
mesh. The same kernel can be conditioned on either initial endpoint. -/
noncomputable def pricePairKernel (φ : ℝ → ℝ → Phase → Phase)
    (l r u : ℝ) (times : Finset ℝ) (z z' : Phase) : ℝ :=
  if ∃ t∈times, ‖(φ t l z).1-(φ t l z').1‖≤2*r ∧ ‖(φ t l z).2-(φ t l z').2‖≤2*u then 1 else 0

theorem pricePairKernel_symm (φ : ℝ → ℝ → Phase → Phase) (l r u : ℝ) (times : Finset ℝ) (z z' : Phase) :
    pricePairKernel φ l r u times z z'=pricePairKernel φ l r u times z' z := by
  unfold pricePairKernel
  simp_rw [norm_sub_rev ((φ _ l z').1) ((φ _ l z).1),norm_sub_rev ((φ _ l z').2) ((φ _ l z).2)]

theorem pricePairKernel_range (φ : ℝ → ℝ → Phase → Phase) (l r u : ℝ) (times : Finset ℝ) (z z' : Phase) :
    0≤pricePairKernel φ l r u times z z' ∧ pricePairKernel φ l r u times z z'≤1 := by
  unfold pricePairKernel;split_ifs <;> norm_num

theorem pricePairKernel_measurable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (l r u : ℝ) (times : Finset ℝ)
    (hl : l∈Icc 0 T) (htimes : ∀ t∈times,t∈Icc 0 T) :
    Measurable (Function.uncurry (pricePairKernel φ l r u times)) := by
  let A := {p : Phase × Phase | ∃ t∈times, ‖(φ t l p.1).1-(φ t l p.2).1‖≤2*r ∧ ‖(φ t l p.1).2-(φ t l p.2).2‖≤2*u}
  have he : A = ⋃ t∈times,{p : Phase × Phase | ‖(φ t l p.1).1-(φ t l p.2).1‖≤2*r ∧
        ‖(φ t l p.1).2-(φ t l p.2).2‖≤2*u} := by
    ext p
    simp only [A,mem_ofPred_eq,mem_iUnion]
    constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h⟩
  have hA : MeasurableSet A := by
    rw [he]
    apply MeasurableSet.biUnion times.countable_toSet
    intro t ht
    have hc : Continuous (φ t l) := continuousOn_univ.mp (hφ.1.joint_continuous.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _ => ⟨stop_padded hf (htimes t ht),stop_padded hf hl,mem_univ z⟩))
    exact (measurableSet_le ((continuous_fst.comp (hc.comp continuous_fst)).sub
      (continuous_fst.comp (hc.comp continuous_snd))).norm.measurable measurable_const).inter
      (measurableSet_le ((continuous_snd.comp (hc.comp continuous_fst)).sub
      (continuous_snd.comp (hc.comp continuous_snd))).norm.measurable measurable_const)
  exact Measurable.ite hA measurable_const measurable_const

theorem pricePairKernel_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (l r u : ℝ) (times : Finset ℝ)
    (hl : l∈Icc 0 T) (htimes : ∀ t∈times,t∈Icc 0 T)
    (hr : 0<r) (hu : 0<u) (z : Phase) :
    (∫ z',pricePairKernel φ l r u times z z' ∂markLaw f l)≤
      (times.card:ℝ)*(729*Cd*ballVol^2*r^3*u^3) := by
  let A := fun t : ℝ => {w : Phase | ‖(φ t l z).1-w.1‖≤2*r ∧ ‖(φ t l z).2-w.2‖≤2*u}
  let B := ⋃ t∈times,(φ t l) ⁻¹' A t
  have hAm (t : ℝ) : MeasurableSet (A t) := (measurableSet_le
    (measurable_const.sub measurable_fst).norm measurable_const).inter
    (measurableSet_le (measurable_const.sub measurable_snd).norm measurable_const)
  have hcont (t : ℝ) (ht : t∈times) : Continuous (φ t l) :=
    continuousOn_univ.mp (hφ.1.joint_continuous.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _ => ⟨stop_padded hf (htimes t ht),stop_padded hf hl,mem_univ z⟩))
  have hBm : MeasurableSet B := MeasurableSet.biUnion times.countable_toSet fun t ht => (hcont t ht).measurable (hAm t)
  have he : pricePairKernel φ l r u times z = B.indicator (fun _ => (1:ℝ)) := by
    funext z'
    have hmem : z'∈B ↔ ∃ t∈times, ‖(φ t l z).1-(φ t l z').1‖≤2*r ∧ ‖(φ t l z).2-(φ t l z').2‖≤2*u := by
      simp only [B,A,mem_iUnion,mem_preimage,mem_ofPred_eq]
      constructor <;> rintro ⟨t,ht,h⟩ <;> exact ⟨t,ht,h⟩
    simp [pricePairKernel,Set.indicator_apply,hmem]
  haveI : IsProbabilityMeasure (markLaw f l) := (markLaw_facts hf l (stop_padded hf hl)).1
  have hmass (t : ℝ) (ht : t∈times) :
      markLaw f l ((φ t l) ⁻¹' A t)≤ENNReal.ofReal (729*Cd*ballVol^2*r^3*u^3) := by
    rw [← Measure.map_apply (hcont t ht).measurable (hAm t),hφ.2 l (stop_padded hf hl) t (stop_padded hf (htimes t ht))]
    exact phase_box_mass hf t (htimes t ht) (φ t l z) r u hr hu
  have hB : markLaw f l B≤ENNReal.ofReal ((times.card:ℝ)*(729*Cd*ballVol^2*r^3*u^3)) := by
    calc
      _ ≤ ∑ t∈times,markLaw f l ((φ t l) ⁻¹' A t) := measure_biUnion_finset_le _ _
      _ ≤ ∑ t∈times,ENNReal.ofReal (729*Cd*ballVol^2*r^3*u^3) := Finset.sum_le_sum hmass
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (show 0≤(times.card:ℝ) by positivity)]
        simp only [ENNReal.ofReal_natCast]
  rw [he,integral_indicator_const _ hBm,smul_eq_mul,mul_one,measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq (ENNReal.toReal_ofReal (by have := hf.C_pos; positivity))

/-- The pair-bin conditional probability O(D r² u⁴), with a deterministic
mesh depending only on the bin and the fixed step. -/
theorem price_pair_probability {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (a b l D r u : ℝ)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hl : l∈Icc a b)
    (hD : b-a≤D) (hDp : 0<D) (hr : 0<r) (hu : 0<u) (hur : r≤2*D*u) (hsmall : 2*Cd*D≤u) :
    ∃ U : Phase → Phase → ℝ, Measurable (Function.uncurry U) ∧
      (∀ z z',U z z'=U z' z) ∧ (∀ z z',0≤U z z' ∧ U z z'≤1) ∧
      (∀ z, (∫ z',U z z' ∂markLaw f l)≤4374*Cd*ballVol^2*D*r^2*u^4) ∧
      (∀ z z', ‖z.2-z'.2‖≤u → (∃ t∈Icc a b,‖(φ t l z).1-(φ t l z').1‖≤r) → U z z'=1) := by
  obtain ⟨times,ht,hcard,hvisit⟩ := reference_pair_mesh_visit hf hφ a b l D r u ha hb hl hD hDp hr hu hur hsmall
  have htimes (t : ℝ) (ht' : t∈times) : t∈Icc 0 T := ⟨ha.1.trans (ht t ht').1,(ht t ht').2.trans hb.2⟩
  have hl' : l∈Icc 0 T := ⟨ha.1.trans hl.1,hl.2.trans hb.2⟩
  let U := pricePairKernel φ l r u times
  refine ⟨U,pricePairKernel_measurable hf hφ l r u times hl' htimes,
    pricePairKernel_symm φ l r u times,pricePairKernel_range φ l r u times,?_,?_⟩
  · intro z
    refine (pricePairKernel_mean hf hφ l r u times hl' htimes hr hu z).trans ?_
    have hh := mul_le_mul_of_nonneg_right hcard (by have := hf.C_pos;positivity : 0≤729*Cd*ballVol^2*r^3*u^3)
    exact hh.trans_eq (by field_simp;ring)
  · intro z z' hz hv
    unfold U pricePairKernel
    exact if_pos (hvisit z z' hz hv)

end RepulsiveChaos.StepRest
