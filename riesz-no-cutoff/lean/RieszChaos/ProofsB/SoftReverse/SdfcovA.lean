module

public import RieszChaos.ProofsB.SoftReverse.SdtCross
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # Helpers for the two-time kernel integrals (prefix `sdfcov_`)

Symmetry of `X`, joint continuity of the clamped envelopes, measurability of parametric time integrals,
and integrability of bounded measurable functions on time intervals. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdfcov_sdyX_swap (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    sdyX Φ s z' z = -(sdyX Φ s z z') := by
  unfold sdyX
  exact (neg_sub _ _).symm

lemma sdfcov_sdyE_swap (a d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    sdyE a d (sdyX Φ s z' z) = sdyE a d (sdyX Φ s z z') := by
  rw [sdfcov_sdyX_swap]
  unfold sdyE
  rw [norm_neg]

set_option maxHeartbeats 400000 in
/-- Joint continuity of `(r,p) ↦ E_a(X_{clamp r}(p))`, the clamp to `[0,t] ⊆ [0,T]`. -/
lemma sdfcov_clamp_cont {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (a : ℝ) {d : ℝ}
    (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      sdyE a d (sdyX Φ (max 0 (min t q.1)) q.2.1 q.2.2)) := by
  have hj := sdt_sdyE_joint_continuousOn hfr a hd
  have hc1 : Continuous (fun q : ℝ × (Phase × Phase) => max 0 (min t q.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hmap : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((max 0 (min t q.1), q.2.1, q.2.2) : ℝ × Phase × Phase)) :=
    hc1.prodMk ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd))
  have hmem : ∀ q : ℝ × (Phase × Phase),
      ((max 0 (min t q.1), q.2.1, q.2.2) : ℝ × Phase × Phase) ∈
        softTimeInterval T ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)) := by
    intro q
    exact ⟨⟨le_max_left _ _, max_le (ht.trans htT) ((min_le_left _ _).trans htT)⟩,
      Set.mem_univ _, Set.mem_univ _⟩
  have key : Continuous ((fun p : ℝ × Phase × Phase => sdyE a d (sdyX Φ p.1 p.2.1 p.2.2)) ∘
      (fun q : ℝ × (Phase × Phase) => ((max 0 (min t q.1), q.2.1, q.2.2) : ℝ × Phase × Phase))) :=
    hj.comp_continuous hmap hmem
  exact key

/-- For fixed `p` and `t ∈ [0,T]`, `r ↦ E_a(X_r(p))` is interval integrable on `[0,t]`. -/
lemma sdfcov_E_ii {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (a : ℝ) {d : ℝ}
    (hd : 0 < d) (p : Phase × Phase) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun r => sdyE a d (sdyX Φ r p.1 p.2)) volume 0 t := by
  have hj := sdt_sdyE_joint_continuousOn hfr a hd
  have hc : ContinuousOn (fun r : ℝ => sdyE a d (sdyX Φ r p.1 p.2)) (Icc 0 t) := by
    have hcomp := hj.comp (f := fun r : ℝ => ((r, p.1, p.2) : ℝ × Phase × Phase))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn
      (fun r (hr : r ∈ Icc 0 t) => ⟨⟨hr.1, hr.2.trans htT⟩, Set.mem_univ _, Set.mem_univ _⟩)
    exact hcomp
  exact hc.intervalIntegrable_of_Icc ht

/-- Measurability in `x` of a parametric time integral `x ↦ ∫_0^t H(r,x) dr`. -/
lemma sdfcov_meas_int {X : Type*} [MeasurableSpace X] (H : ℝ → X → ℝ)
    (hH : Measurable (fun q : ℝ × X => H q.1 q.2)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (fun x => ∫ r in (0:ℝ)..t, H r x) := by
  have e : (fun x => ∫ r in (0:ℝ)..t, H r x) = fun x => ∫ r, H r x ∂(volume.restrict (Ioc 0 t)) := by
    funext x
    rw [intervalIntegral.integral_of_le ht]
  rw [e]
  exact ((hH.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) t))).measurable

/-- A measurable function bounded on `[a,b]` is interval integrable there. -/
lemma sdfcov_ii_bdd {f : ℝ → ℝ} (hf : Measurable f) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ r ∈ Icc a b, |f r| ≤ B) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  refine Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun r (hr : r ∈ Ioc a b) => ?_))
  rw [Real.norm_eq_abs]
  exact hB r ⟨hr.1.le, hr.2⟩

/-- A bounded measurable function on a probability space is integrable. -/
lemma sdfcov_integrable_of_bdd {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f ν :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hB x))

end RieszChaos.ProofsB
