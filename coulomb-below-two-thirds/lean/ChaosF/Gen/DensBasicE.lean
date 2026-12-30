module

public import ChaosF.Gen.DensBasicD
public import RepulsiveChaos.Infra.Product.P3
public import RepulsiveChaos.Infra.Product

/-! # Density copies of Part D lemmas (`dns_`, part 2): the two-time and reference-flow lemmas.

They need the field Lipschitz bound `‖E f t x - E f t y‖ ≤ C‖x - y‖`, a clause of `BaseData`, so the
hypothesis is `BaseData` (`DensBasicB.dns_repulsive_field_lipschitz`); the density bounds use `hf.toDensData`.
Bodies as in RepulsiveChaos `Infra/Product/P3.lean` and `Infra/Product.lean`. -/

@[expose] public section

namespace ChaosF

section
open RepulsiveChaos
open MeasureTheory Set CoulombCutoff
open scoped ENNReal

theorem dns_reference_position_secant {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : BaseData T pad C c f)
    (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hts : t < s) (hsmall : C*(s-t)^2 ≤ 1/4) (x v v' : Pos) :
    (s-t)/2*‖v-v'‖ ≤ ‖(φ s t (x,v)).1-(φ s t (x,v')).1‖ := by
  let X := fun a => (φ a t (x,v)).1-(φ a t (x,v')).1
  let V := fun a => (φ a t (x,v)).2-(φ a t (x,v')).2
  let Acc := fun a => E f a (φ a t (x,v)).1-E f a (φ a t (x,v')).1
  have hI : ∀ a ∈ Icc t s, a ∈ paddedWindow T pad := by
    intro a ha
    exact ⟨ht.1.trans_le ha.1,ha.2.trans_lt hs.2⟩
  have hX0 : X t = 0 := by simp [X,hφ.self t ht]
  have hV0 : V t = v-v' := by simp [V,hφ.self t ht]
  have hx : ∀ a ∈ Icc t s, HasDerivAt X (V a) a := by
    intro a ha
    have h1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v))
    have h2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v'))
    exact h1.sub h2
  have hv : ∀ a ∈ Icc t s, HasDerivAt V (Acc a) a := by
    intro a ha
    have h1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v))
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt a
      (hφ.deriv t ht a (hI a ha) (x,v'))
    exact h1.sub h2
  have ha : ∀ a ∈ Icc t s, ‖Acc a‖ ≤ C*‖X a‖ := fun a ha =>
    dns_repulsive_field_lipschitz hf (hI a ha) _ _
  have h := local_position_secant t s C hts hf.C_pos.le hsmall X V Acc hX0 hx hv ha
  rwa [hV0] at h

theorem dns_reference_joint_mass {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hf : BaseData T pad C c f)
    (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad)
    (hts : t < s) (hsmall : C*(s-t)^2 ≤ 1/4) (z : Phase) (y r : ℝ)
    (hy : 0 < y) (hr : 0 < r) :
    initialMeasure (f t)
      {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
      ENNReal.ofReal (64*C*spatialBallConstant^2*(y^3*r^3/(s-t)^3)) := by
  obtain ⟨hc,hdec,_,_⟩ := dns_repulsive_density_bounds hf.toDensData ht
  let S := {z' : Phase | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r}
  have hcont := reference_continuous hφ ht hs
  have hS : MeasurableSet S := (measurableSet_le
      (measurable_const.sub measurable_fst).norm measurable_const).inter
      (measurableSet_le (measurable_const.sub (measurable_fst.comp hcont.measurable)).norm measurable_const)
  let Q := Metric.closedBall z.1 y
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  let B := fun x : Pos => {v : Pos | (x,v) ∈ S}
  have hfibre : ∀ x, volume (B x) ≤ Q.indicator
      (fun _ => ENNReal.ofReal (spatialBallConstant*(4*r/(s-t))^3)) x := by
    intro x
    by_cases hx : x ∈ Q
    · rw [Set.indicator_of_mem hx]
      by_cases he : (B x).Nonempty
      · obtain ⟨v0,hv0⟩ := he
        have hsub : B x ⊆ Metric.closedBall v0 (4*r/(s-t)) := by
          intro v hv
          have h1 := dns_reference_position_secant hf hφ ht hs hts hsmall x v v0
          have h2 : ‖(φ s t (x,v)).1-(φ s t (x,v0)).1‖ ≤ 2*r := by
            have hs0 : ‖(φ s t z).1-(φ s t (x,v0)).1‖ ≤ r := hv0.2
            have hs1 : ‖(φ s t z).1-(φ s t (x,v)).1‖ ≤ r := hv.2
            have htri := norm_sub_le ((φ s t (x,v)).1-(φ s t z).1)
              (-((φ s t z).1-(φ s t (x,v0)).1))
            rw [norm_neg,show ((φ s t (x,v)).1-(φ s t z).1)-
                (-((φ s t z).1-(φ s t (x,v0)).1)) =
                  (φ s t (x,v)).1-(φ s t (x,v0)).1 by abel,
              norm_sub_rev (φ s t (x,v)).1 (φ s t z).1] at htri
            linarith
          rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ (sub_pos.mpr hts)]
          linarith
        exact (measure_mono hsub).trans (spatial_ball_bound _ _ (by positivity))
      · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty]; exact bot_le
    · rw [Set.indicator_of_notMem hx]
      have heq : B x = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hh : x ∈ Q := by
          rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]
          exact hv.1
        exact hx hh
      simp [heq]
  have hvol : (volume : Measure Phase) S ≤
      ENNReal.ofReal (spatialBallConstant^2*y^3*(4*r/(s-t))^3) := by
    rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
      Measure.prod_apply hS]
    refine (lintegral_mono hfibre).trans ?_
    rw [lintegral_indicator hQ,lintegral_const,Measure.restrict_apply_univ]
    have h := mul_le_mul_right (spatial_ball_bound z.1 y hy.le)
      (ENNReal.ofReal (spatialBallConstant*(4*r/(s-t))^3))
    have hnonneg : 0 ≤ spatialBallConstant*(4*r/(s-t))^3 := by
      have := spatialBallConstant_pos
      positivity
    rw [← ENNReal.ofReal_mul hnonneg] at h
    simpa [Q,pow_two,mul_assoc,mul_comm,mul_left_comm] using h
  have hC0 := hf.C_pos.le
  have hfc : ∀ z', f t z' ≤ C := by
    intro z'
    refine (hdec z').2.trans ?_
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hf.c_pos.le (norm_nonneg z'.2)))
    simpa using mul_le_mul_of_nonneg_left h hC0
  change initialMeasure (f t) S ≤ _
  rw [initialMeasure,withDensity_apply _ hS]
  calc ∫⁻ z in S, ENNReal.ofReal (f t z) ∂volume ≤
      ∫⁻ _z in S, ENNReal.ofReal C ∂volume :=
      lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hfc z)
    _ = ENNReal.ofReal C*volume S := by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal
        (spatialBallConstant^2*y^3*(4*r/(s-t))^3) := mul_le_mul_right hvol _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC0]; congr 1; field_simp; ring

theorem dns_two_time_mass_proof (T pad C c : ℝ) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧
      ∀ (f : ℝ → Phase → ℝ), BaseData T pad C c f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
        (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
          CoulombCutoff.initialMeasure (f s)) →
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)) := by
  let I := ∫ v : Pos, Real.exp (-(c*‖v‖))
  let B := 1 + |C| *(|I| *spatialBallConstant+64*spatialBallConstant^2)
  let u0 := (4*(|C| +1))⁻¹
  have hK := spatialBallConstant_pos
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hu0 : 0 < u0 := by dsimp [u0]; positivity
  refine ⟨B,u0,hB0,hu0,?_⟩
  intro f hf φ hφ hpush t ht s hs hts hlag z y r hy hr
  have htlt : t < s := by linarith
  have hC0 := hf.C_pos.le
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hB1 : C*I*spatialBallConstant ≤ B := by
    dsimp [B]
    rw [abs_of_nonneg hC0,abs_of_nonneg hI0]
    have h := mul_nonneg hC0 (show 0 ≤ 64*spatialBallConstant^2 by positivity)
    nlinarith
  have hB2 : 64*C*spatialBallConstant^2 ≤ B := by
    dsimp [B]
    rw [abs_of_nonneg hC0,abs_of_nonneg hI0]
    have h := mul_nonneg hC0 (show 0 ≤ I*spatialBallConstant by positivity)
    nlinarith
  have hsmall : C*(s-t)^2 ≤ 1/4 := by
    have h0 : 0 < s-t := hts
    have h : s-t ≤ (4*(C+1))⁻¹ := by simpa [u0,abs_of_nonneg hC0] using hlag
    rw [← one_div, le_div_iff₀ (by positivity)] at h
    have h1 : s-t ≤ 1 := by
      have h2 := mul_nonneg hC0 hts.le
      nlinarith
    have h2 : C*(s-t) ≤ 1/4 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C*(s-t) by positivity)
    nlinarith
  let S := {z' : Phase | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r}
  let P := initialMeasure (f t)
  have h1 : P S ≤ ENNReal.ofReal (B*y^3) := by
    refine (measure_mono (show S ⊆ {z' : Phase | ‖z.1-z'.1‖ ≤ y} from fun _ h => h.1)).trans ?_
    refine (dns_repulsive_position_mass hf.toDensData ht z.1 y hy).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right hB1 (show 0 ≤ y^3 by positivity)
    exact hh
  have h2 : P S ≤ ENNReal.ofReal (B*r^3) := by
    let A := {w : Phase | ‖(φ s t z).1-w.1‖ ≤ r}
    have hA : MeasurableSet A := measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const
    have hm := (reference_continuous hφ ht hs).measurable
    have hsub : S ⊆ φ s t ⁻¹' A := fun z' hz' => hz'.2
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hm hA, show P.map (φ s t) = initialMeasure (f s) from hpush t ht s hs]
    refine (dns_repulsive_position_mass hf.toDensData hs (φ s t z).1 r hr).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB1 (by positivity))
  have h3 : P S ≤ ENNReal.ofReal (B*(y^3*r^3/(s-t)^3)) :=
    (dns_reference_joint_mass hf hφ ht hs htlt hsmall z y r hy hr).trans <|
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB2 (by positivity))
  change P S ≤ _
  rw [mul_min_of_nonneg _ _ hB0.le, mul_min_of_nonneg _ _ hB0.le,
    ENNReal.ofReal_min, ENNReal.ofReal_min]
  exact le_min (le_min h1 h2) h3

end

section
open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal
theorem dns_two_time_mass (T pad C c : ℝ) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧
      ∀ (f : ℝ → Phase → ℝ), BaseData T pad C c f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
        (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
          CoulombCutoff.initialMeasure (f s)) →
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)) := by
  exact dns_two_time_mass_proof T pad C c

/-- The reference field is `C`-Lipschitz at every time of the window. -/
theorem dns_E_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (a b : Pos) :
    ‖RepulsiveChaos.E f r a - RepulsiveChaos.E f r b‖ ≤ C * ‖a - b‖ := by
  have h := (dns_reference_field_lip hf r hr).dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

end

end ChaosF
