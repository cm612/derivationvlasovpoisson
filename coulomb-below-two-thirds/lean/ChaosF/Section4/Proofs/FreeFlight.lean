module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FreeFlightMass
public import ChaosF.Section6.Proofs.CoarseHitOccupation

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def freeEncounter (U r lo hi : ℝ) (z z' : Phase) : Prop :=
  ‖z.2‖ ≤ U ∧ ‖z'.2‖ ≤ U ∧ ∃ u ∈ Icc lo hi,
    ‖(z.1+u•z.2)-(z'.1+u•z'.2)‖ ≤ r

theorem free_encounter_symm (U r lo hi : ℝ) (z z' : Phase) :
    freeEncounter U r lo hi z z' ↔ freeEncounter U r lo hi z' z := by
  unfold freeEncounter
  simp_rw [norm_sub_rev (z.1+_•z.2) (z'.1+_•z'.2)]
  tauto

theorem free_hit_meas (r lo hi : ℝ) :
    MeasurableSet {p : Phase × Phase | ∃ u ∈ Icc lo hi,
      ‖(p.1.1+u•p.1.2)-(p.2.1+u•p.2.2)‖ ≤ r} := by
  let I := Icc lo hi
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let C := {p : (Phase × Phase) × I |
    ‖(p.1.1.1+p.2.val•p.1.1.2)-(p.1.2.1+p.2.val•p.1.2.2)‖ ≤ r}
  have hC : IsClosed C := isClosed_le (by fun_prop) continuous_const
  have he : {p : Phase × Phase | ∃ u ∈ Icc lo hi,
      ‖(p.1.1+u•p.1.2)-(p.2.1+u•p.2.2)‖ ≤ r} = Prod.fst '' C := by
    ext p
    constructor
    · rintro ⟨u,hu,hx⟩; exact ⟨(p,⟨u,hu⟩),hx,rfl⟩
    · rintro ⟨⟨p',u⟩,hu,rfl⟩; exact ⟨u.val,u.property,hu⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hC).measurableSet

theorem free_encounter_meas (U r lo hi : ℝ) :
    MeasurableSet {p : Phase × Phase | freeEncounter U r lo hi p.1 p.2} := by
  unfold freeEncounter
  exact (measurableSet_le measurable_fst.snd.norm measurable_const).inter
    ((measurableSet_le measurable_snd.snd.norm measurable_const).inter (free_hit_meas r lo hi))

/-- Joint affine visit estimate for arbitrary centre flight, with relative
speed bounded only on the candidate fibres. -/
theorem free_visit_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x v : Pos) (lo l r W : ℝ) (hl : 0 < l) (hr : 0 < r) (hW : 0 < W) :
    (RepulsiveChaos.markLaw f t) {z | ‖v-z.2‖ ≤ W ∧
      ∃ u ∈ Icc lo (lo+l), ‖(x+(u-lo)•v)-(z.1+u•z.2)‖ ≤ r} ≤
      ENNReal.ofReal (16*coarseMassK C c*(r^3+l*r^2*W)) := by
  let μ := RepulsiveChaos.markLaw f t
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t ht).1
  let g := fun z : Phase => volume {u ∈ Icc lo (lo+l) | ‖(x+(u-lo)•v)-(z.1+u•z.2)‖ ≤ 2*r}
  let V := {q : Phase × ℝ | q.2 ∈ Icc lo (lo+l) ∧
      ‖(x+(q.2-lo)•v)-(q.1.1+q.2•q.1.2)‖ ≤ 2*r}
  have hd : Measurable (fun q : Phase × ℝ => ‖(x+(q.2-lo)•v)-(q.1.1+q.2•q.1.2)‖) := by fun_prop
  have hV : MeasurableSet V := (measurable_snd measurableSet_Icc).inter (measurableSet_le hd measurable_const)
  have hVm : Measurable (V.indicator (1 : (Phase × ℝ) → ℝ≥0∞)) := measurable_const.indicator hV
  have he (z : Phase) : g z = ∫⁻ u, V.indicator (1 : (Phase × ℝ) → ℝ≥0∞) (z,u) := by
    rw [show (fun u => V.indicator (1 : (Phase × ℝ) → ℝ≥0∞) (z,u)) = ({u | (z,u)∈V}).indicator 1 by
      funext u; by_cases h : (z,u)∈V <;> simp [h]]
    have hh : MeasurableSet {u | (z,u)∈V} := hV.preimage (measurable_const.prodMk measurable_id)
    rw [lintegral_indicator_one hh]
    rfl
  have hgm : Measurable g := by
    have hh : g = fun z => ∫⁻ u, V.indicator (1 : (Phase × ℝ) → ℝ≥0∞) (z,u) := funext he
    rw [hh]
    exact hVm.lintegral_prod_right'
  have hmass (u : ℝ) : μ {z | (z,u)∈V} ≤
      (Icc lo (lo+l)).indicator (fun _ => ENNReal.ofReal (coarseMassK C c*(2*r)^3)) u := by
    by_cases hu : u∈Icc lo (lo+l)
    · have hh := free_ball_mass hf ht (x+(u-lo)•v) u (2*r) (by positivity)
      rw [indicator_of_mem hu]
      exact (measure_mono (show {z | (z,u)∈V} ⊆ {z | ‖(x+(u-lo)•v)-(z.1+u•z.2)‖ ≤ 2*r} from fun z hz => hz.2)).trans hh
    · rw [indicator_of_notMem hu]
      have he : {z | (z,u)∈V} = ∅ := by ext z; simp only [mem_setOf_eq,mem_empty_iff_false]; exact ⟨fun hz => hu hz.1,False.elim⟩
      rw [he,measure_empty]
  have hmean : ∫⁻ z,g z ∂μ ≤ ENNReal.ofReal (coarseMassK C c*l*(2*r)^3) := by
    simp_rw [he]
    rw [←lintegral_prod _ hVm.aemeasurable,lintegral_prod_symm _ hVm.aemeasurable]
    have hI (u : ℝ) : ∫⁻ z, V.indicator (1 : (Phase × ℝ) → ℝ≥0∞) (z,u) ∂μ = μ {z | (z,u)∈V} := by
      rw [show (fun z => V.indicator (1 : (Phase × ℝ) → ℝ≥0∞) (z,u)) = ({z | (z,u)∈V}).indicator 1 by
        funext z; by_cases h : (z,u)∈V <;> simp [h]]
      have hh : MeasurableSet {z | (z,u)∈V} := hV.preimage (measurable_id.prodMk measurable_const)
      exact lintegral_indicator_one hh
    simp_rw [hI]
    refine (lintegral_mono hmass).trans_eq ?_
    rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
    rw [show lo+l-lo=l by ring,←ENNReal.ofReal_mul (mul_nonneg (coarseMassK_nonneg C c hf.C_pos.le) (by positivity))]
    congr 1; ring
  let δ := min (l/2) (r/W)
  have hδ : 0 < δ := lt_min (half_pos hl) (div_pos hr hW)
  have hsub : {z | ‖v-z.2‖ ≤ W ∧ ∃ u∈Icc lo (lo+l), ‖(x+(u-lo)•v)-(z.1+u•z.2)‖ ≤ r} ⊆
      {z | ENNReal.ofReal δ ≤ g z} := by
    rintro z ⟨hz,u,hu,hhit⟩
    have hd (u : ℝ) : HasDerivAt (fun u => (x+(u-lo)•v)-(z.1+u•z.2)) (v-z.2) u := by
      have h1 : HasDerivAt (fun u : ℝ => x+(u-lo)•v) v u := by
        simpa using ((((hasDerivAt_id u).sub_const lo).smul_const v).const_add x)
      have h2 : HasDerivAt (fun u : ℝ => z.1+u•z.2) z.2 u := by
        simpa using (((hasDerivAt_id u).smul_const z.2).const_add z.1)
      exact h1.sub h2
    exact coarse_hit_occupation lo l r W hl hr hW _ _ (fun u _ => hd u) (fun _ _ => hz) u hu hhit
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hgm.aemeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr hδ)) ENNReal.ofReal_ne_top).trans ?_)
  refine (by gcongr : (∫⁻ z,g z ∂μ)/ENNReal.ofReal δ ≤ ENNReal.ofReal (coarseMassK C c*l*(2*r)^3)/ENNReal.ofReal δ).trans ?_
  rw [←ENNReal.ofReal_div_of_pos hδ]
  apply ENNReal.ofReal_le_ofReal
  have hM : 0 ≤ coarseMassK C c := coarseMassK_nonneg C c hf.C_pos.le
  unfold δ
  by_cases hle : l/2 ≤ r/W
  · rw [min_eq_left hle]
    have he : coarseMassK C c*l*(2*r)^3/(l/2) = 16*coarseMassK C c*r^3 := by field_simp; ring
    rw [he]
    nlinarith [mul_nonneg hM (show 0 ≤ l*r^2*W by positivity)]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hle))]
    have he : coarseMassK C c*l*(2*r)^3/(r/W) = 8*coarseMassK C c*l*r^2*W := by field_simp; ring
    rw [he]
    nlinarith [mul_nonneg hM (pow_nonneg hr.le 3),mul_nonneg hM (show 0 ≤ l*r^2*W by positivity)]
end ChaosF.Proofs
