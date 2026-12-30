module

public import ChaosF.Gen.DensBasicE
public import RepulsiveChaos.Infra.Product.P3
public import RepulsiveChaos.Likelihood.Identity
public import ChaosF.Section7.Proofs.TwoVisitPersistence
public import ChaosF.Section7.Proofs.TwoVisitTime

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set RepulsiveChaos
open scoped ENNReal

variable {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}

/-- A comparison mark for two possibly different reference centres. The
comparing characteristic can be chosen from the nonempty joint event. -/
theorem visit_joint_positions (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ)
    (hm : ∀ t ∈ paddedWindow T pad, ∀ u ∈ paddedWindow T pad,
      (markLaw f t).map (φ u t) = markLaw f u)
    {s t u : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (htu : t < u) (hsmall : Cf*(u-t)^2 ≤ 1/4)
    (x y : Pos) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    markLaw f s {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ u s z).1-y‖ ≤ R} ≤
      ENNReal.ofReal (4096*Cf*spatialBallConstant^2 * ((r*R)^3/(u-t)^3)) := by
  let A : Set Phase := {z | ‖z.1-x‖ ≤ r ∧ ‖(φ u t z).1-y‖ ≤ R}
  have hAm : MeasurableSet A := (measurableSet_le (measurable_fst.sub measurable_const).norm
    measurable_const).inter (measurableSet_le
      ((measurable_fst.comp (reference_continuous hφ ht hu).measurable).sub measurable_const).norm
      measurable_const)
  have hpre : {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ u s z).1-y‖ ≤ R} = φ t s ⁻¹' A := by
    ext z
    simp [A, hφ.comp u hu t ht s hs z]
  rw [hpre, ← Measure.map_apply (reference_continuous hφ hs ht).measurable hAm, hm s hs t ht]
  by_cases hA : A.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hA
    have hsA : A ⊆ {z' | ‖z₀.1-z'.1‖ ≤ 2*r ∧ ‖(φ u t z₀).1-(φ u t z').1‖ ≤ 2*R} := by
      intro z hz
      change ‖z₀.1-x‖ ≤ r ∧ ‖(φ u t z₀).1-y‖ ≤ R at hz₀
      change ‖z.1-x‖ ≤ r ∧ ‖(φ u t z).1-y‖ ≤ R at hz
      refine ⟨?_, ?_⟩
      · have h := norm_sub_le (z₀.1-x) (z.1-x)
        rw [sub_sub_sub_cancel_right] at h
        linarith [hz₀.1, hz.1]
      · have h := norm_sub_le ((φ u t z₀).1-y) ((φ u t z).1-y)
        rw [sub_sub_sub_cancel_right] at h
        linarith [hz₀.2, hz.2]
    refine (measure_mono hsA).trans ?_
    change CoulombCutoff.initialMeasure (f t) _ ≤ _
    refine (dns_reference_joint_mass hf hφ ht hu htu hsmall z₀ (2*r) (2*R)
      (by positivity) (by positivity)).trans_eq ?_
    congr 1
    ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, measure_empty]
    exact zero_le

/-- The transported mark law assigns an arbitrary phase box at most the
product of its spatial and velocity volumes times the density bound. -/
theorem visit_phase_box (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ) {s t : ℝ} (hs : s ∈ paddedWindow T pad)
    (ht : t ∈ paddedWindow T pad) (hm : (markLaw f s).map (φ t s) = markLaw f t)
    (x v : Pos) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    markLaw f s {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ t s z).2-v‖ ≤ b} ≤
      ENNReal.ofReal (Cf*spatialBallConstant^2*r^3*b^3) := by
  let Q : Set Phase := Metric.closedBall x r ×ˢ Metric.closedBall v b
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet.prod
    Metric.isClosed_closedBall.measurableSet
  have hpre : {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ t s z).2-v‖ ≤ b} = φ t s ⁻¹' Q := by
    ext z
    simp [Q, Metric.mem_closedBall, dist_eq_norm]
  rw [hpre, ← Measure.map_apply (reference_continuous hφ hs ht).measurable hQ, hm]
  have hden (z : Phase) : f t z ≤ Cf := by
    obtain ⟨_, hh, _, _⟩ := dns_repulsive_density_bounds hf.toDensData ht
    exact (hh z).2.trans (by
      have he : Real.exp (-(cf*‖z.2‖)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf.c_pos.le (norm_nonneg _)))
      simpa using mul_le_mul_of_nonneg_left he hf.C_pos.le)
  have hvol : volume Q ≤ ENNReal.ofReal (spatialBallConstant*r^3) *
      ENNReal.ofReal (spatialBallConstant*b^3) := by
    change ((volume : Measure Pos).prod volume) Q ≤ _
    rw [Measure.prod_prod]
    exact mul_le_mul' (spatial_ball_bound _ _ hr) (spatial_ball_bound _ _ hb)
  change CoulombCutoff.initialMeasure (f t) Q ≤ _
  rw [CoulombCutoff.initialMeasure, withDensity_apply _ hQ]
  calc
    _ ≤ ∫⁻ _z in Q, ENNReal.ofReal Cf := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hden z)
    _ = ENNReal.ofReal Cf * volume Q := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal Cf * (ENNReal.ofReal (spatialBallConstant*r^3) *
        ENNReal.ofReal (spatialBallConstant*b^3)) := mul_le_mul_right hvol _
    _ = _ := by
      have hk := spatialBallConstant_pos
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ spatialBallConstant*r^3),
        ← ENNReal.ofReal_mul hf.C_pos.le]
      congr 1
      ring

/-- Propagate the relative velocity of a pair on a fixed short window,
then use its time-integrated cap to propagate the spatial visit. -/
theorem visit_flow_relative (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ) {s a b t₀ L r w : ℝ}
    (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad)
    (ht₀ : t₀ ∈ Icc a b) (hL : b-a ≤ L) (hL0 : 0 ≤ L) (hw : 0 < w)
    (hr : r ≤ L*w) (hsmall : Cf*L^2 ≤ 1/4)
    (z z' : Phase) (hx₀ : ‖(φ t₀ s z).1-(φ t₀ s z').1‖ ≤ r)
    (hv₀ : ‖(φ t₀ s z).2-(φ t₀ s z').2‖ ≤ w) :
    ∀ t ∈ Icc a b, ‖(φ t s z).2-(φ t s z').2‖ ≤ 2*w ∧
      ‖((φ t s z).1-(φ t s z').1)-((φ t₀ s z).1-(φ t₀ s z').1)‖ ≤ (2*w)*|t-t₀| := by
  let X (t : ℝ) := (φ t s z).1-(φ t s z').1
  let V (t : ℝ) := (φ t s z).2-(φ t s z').2
  let A (t : ℝ) := RepulsiveChaos.E f t (φ t s z).1 - RepulsiveChaos.E f t (φ t s z').1
  have hX : ∀ t ∈ Icc a b, HasDerivAt X (V t) t := by
    intro t ht
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv s hs t (hab ht) z)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (hφ.deriv s hs t (hab ht) z'))
  have hV : ∀ t ∈ Icc a b, HasDerivAt V (A t) t := by
    intro t ht
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hφ.deriv s hs t (hab ht) z)).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
        (hφ.deriv s hs t (hab ht) z'))
  exact visit_relative_cap X V A a b t₀ L r w ht₀ hL hL0 hw hr Cf hf.C_pos.le hsmall hX hV
    (fun t ht => dns_repulsive_field_lipschitz hf (hab ht) _ _) hx₀ hv₀

/-- A two-time event with a velocity cap at either observation time. Use
the phase box at the smaller spatial scale and the secant bound at large
time separations. The centres at the two times need not form a trajectory. -/
theorem visit_capped_kernel (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ)
    (hm : ∀ t ∈ paddedWindow T pad, ∀ u ∈ paddedWindow T pad,
      (markLaw f t).map (φ u t) = markLaw f u)
    {s t u : ℝ} (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (hsmall : Cf*|u-t|^2 ≤ 1/4)
    (x y p q : Pos) {r R W : ℝ} (hr : 0 < r) (hR : 0 < R) (hW : 0 < W) :
    markLaw f s {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ u s z).1-y‖ ≤ R ∧
        ‖(φ t s z).2-p‖ ≤ W ∧ ‖(φ u s z).2-q‖ ≤ W} ≤
      ENNReal.ofReal (32768*Cf*spatialBallConstant^2 * (min r R)^3 *
        (max r R)^3 * (max r R/W+|u-t|)^(-3:ℝ)) := by
  let A : Set Phase := {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ u s z).1-y‖ ≤ R ∧
        ‖(φ t s z).2-p‖ ≤ W ∧ ‖(φ u s z).2-q‖ ≤ W}
  change markLaw f s A ≤ _
  have hc : 0 < Cf := hf.C_pos
  have hb : 0 < spatialBallConstant := spatialBallConstant_pos
  have hR0 : 0 < max r R := hr.trans_le (le_max_left _ _)
  have hr0 : 0 < min r R := lt_min hr hR
  have hmid (K : ℝ) (hK : 0 ≤ K) :
      ENNReal.ofReal (Cf*spatialBallConstant^2*K) ≤
        ENNReal.ofReal (4096*Cf*spatialBallConstant^2*K) := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [show 0 ≤ Cf*spatialBallConstant^2*K by positivity]
  have hphase : markLaw f s A ≤
      ENNReal.ofReal (4096*Cf*spatialBallConstant^2*(min r R)^3*W^3) := by
    rcases le_total r R with h | h
    · rw [min_eq_left h]
      refine (measure_mono (show A ⊆ {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ t s z).2-p‖ ≤ W} from
        fun z hz => ⟨hz.1,hz.2.2.1⟩)).trans ?_
      refine (visit_phase_box hf hφ hs ht (hm s hs t ht) x p r W hr.le hW.le).trans ?_
      rw [mul_assoc (Cf*spatialBallConstant^2), mul_assoc (4096*Cf*spatialBallConstant^2)]
      exact hmid _ (by positivity)
    · rw [min_eq_right h]
      refine (measure_mono (show A ⊆ {z | ‖(φ u s z).1-y‖ ≤ R ∧ ‖(φ u s z).2-q‖ ≤ W} from
        fun z hz => ⟨hz.2.1,hz.2.2.2⟩)).trans ?_
      refine (visit_phase_box hf hφ hs hu (hm s hs u hu) y q R W hR.le hW.le).trans ?_
      rw [mul_assoc (Cf*spatialBallConstant^2), mul_assoc (4096*Cf*spatialBallConstant^2)]
      exact hmid _ (by positivity)
  by_cases he : t = u
  · subst u
    simp only [sub_self, abs_zero, add_zero]
    have hpos : 0 < max r R/W := by positivity
    apply hphase.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hpos.le (3:ℝ)]
    norm_num
    rw [div_pow]
    have hk : 0 < max r R ^ 3 := by positivity
    have hw3 : 0 < W^3 := by positivity
    field_simp
    nlinarith [show 0 ≤ Cf*spatialBallConstant^2*(min r R)^3 * W^3 * (max r R)^3 by positivity]
  have hp : 0 < |u-t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he))
  have hsec : markLaw f s A ≤
      ENNReal.ofReal (4096*Cf*spatialBallConstant^2*((r*R)^3/|u-t|^3)) := by
    rcases lt_or_gt_of_ne he with h | h
    · rw [abs_of_pos (sub_pos.mpr h)]
      have hsm : Cf*(u-t)^2 ≤ 1/4 := by simpa [abs_of_pos (sub_pos.mpr h)] using hsmall
      exact (measure_mono (show A ⊆ {z | ‖(φ t s z).1-x‖ ≤ r ∧ ‖(φ u s z).1-y‖ ≤ R}
        from fun z hz => ⟨hz.1,hz.2.1⟩)).trans (visit_joint_positions hf hφ hm hs ht hu h hsm x y hr hR)
    · have habs : |u-t| = t-u := by rw [abs_of_neg (sub_neg.mpr h)]; ring
      rw [habs, mul_comm r R]
      have hsm : Cf*(t-u)^2 ≤ 1/4 := by simpa [habs] using hsmall
      exact (measure_mono (show A ⊆ {z | ‖(φ u s z).1-y‖ ≤ R ∧ ‖(φ t s z).1-x‖ ≤ r}
        from fun z hz => ⟨hz.2.1,hz.1⟩)).trans (visit_joint_positions hf hφ hm hs hu ht h hsm y x hR hr)
  have hid : min r R * max r R = r*R := by
    rcases le_total r R with h | h <;> simp [min_eq_left h, min_eq_right h, max_eq_right h,
      max_eq_left h, mul_comm]
  have hsec' : markLaw f s A ≤ ENNReal.ofReal (4096*Cf*spatialBallConstant^2 *
      (min r R)^3 * ((max r R/|u-t|)^3)) := by
    convert hsec using 2
    rw [← hid, div_pow, mul_pow]
    ring
  have hmin : markLaw f s A ≤ ENNReal.ofReal (4096*Cf*spatialBallConstant^2 *
      (min r R)^3 * min (W^3) ((max r R/|u-t|)^3)) := by
    rcases le_total (W^3) ((max r R/|u-t|)^3) with h | h
    · simpa [min_eq_left h] using hphase
    · simpa [min_eq_right h] using hsec'
  refine hmin.trans (ENNReal.ofReal_le_ofReal ?_)
  have hg := visit_clipped_kernel (max r R) W |u-t| 0 hR0 hW (abs_nonneg _) le_rfl
    (by simpa using hp)
  simp only [add_zero] at hg
  calc
    _ ≤ (4096*Cf*spatialBallConstant^2*(min r R)^3) *
          (8*(max r R)^3*(max r R/W+|u-t|)^(-3:ℝ)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

end ChaosF.S7
