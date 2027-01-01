module

public import VPFPChaos.Tracking.Interface.S2
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Local Carathéodory flow on a short interval (S2)

This file develops the basic local existence and Lipschitz-dependence theory for the integral
equation
`γ u = z + ∫ r in a..u, F r (γ r)` on an interval `[a,b]`.
The field `F` is only assumed measurable in time and continuous in the phase variable, with a
uniform bound `L` and Lipschitz constant `L`; on an interval with `L * (b-a) ≤ 1/2` the Picard
operator is a contraction.  This is the first component of block S2.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Clamp of a real number into `[a,b]`. -/
noncomputable def trkS2_clamp (a b : ℝ) (u : ℝ) : ℝ := max a (min u b)

lemma trkS2_clamp_mem {a b : ℝ} (hab : a ≤ b) (u : ℝ) : trkS2_clamp a b u ∈ Icc a b := by
  constructor
  · exact le_max_left _ _
  · exact max_le hab (min_le_right _ _)

lemma trkS2_clamp_eq {a b : ℝ} (hab : a ≤ b) {u : ℝ} (hu : u ∈ Icc a b) :
    trkS2_clamp a b u = u := by
  unfold trkS2_clamp
  rw [min_eq_left hu.2, max_eq_right hu.1]

lemma trkS2_clamp_continuous (a b : ℝ) : Continuous (trkS2_clamp a b) := by
  unfold trkS2_clamp
  exact continuous_const.max (continuous_id.min continuous_const)

/-- Extension of a continuous path on `[a,b]` to all of `ℝ` by clamping. -/
noncomputable def trkS2_ext {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, Phase)) (r : ℝ) : Phase :=
  γ ⟨trkS2_clamp a b r, trkS2_clamp_mem hab r⟩

lemma trkS2_ext_continuous {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, Phase)) :
    Continuous (trkS2_ext hab γ) := by
  unfold trkS2_ext
  have hsub : Continuous (fun r : ℝ =>
      (⟨trkS2_clamp a b r, trkS2_clamp_mem hab r⟩ : Icc a b)) :=
    (trkS2_clamp_continuous a b).subtype_mk (fun r => trkS2_clamp_mem hab r)
  exact γ.continuous.comp hsub

lemma trkS2_ext_eq {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, Phase)) {r : ℝ}
    (hr : r ∈ Icc a b) : trkS2_ext hab γ r = γ ⟨r, hr⟩ := by
  unfold trkS2_ext
  have hpt : (⟨trkS2_clamp a b r, trkS2_clamp_mem hab r⟩ : Icc a b) = ⟨r, hr⟩ := by
    ext
    exact trkS2_clamp_eq hab hr
  rw [hpt]

/-- Carathéodory regularity of a time-dependent field: measurable in time for each phase point,
continuous in the phase variable for each time. -/
def trkS2_Carath (F : ℝ → Phase → Phase) : Prop :=
  (∀ z : Phase, Measurable (fun t : ℝ => F t z)) ∧ (∀ t : ℝ, Continuous (fun z : Phase => F t z))

lemma trkS2_Carath_uncurry_measurable {F : ℝ → Phase → Phase} (hF : trkS2_Carath F) :
    Measurable (fun p : ℝ × Phase => F p.1 p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (ι := Phase) (α := ℝ) (β := Phase) (u := fun z t => F t z)
    (fun t => hF.2 t) (fun z => hF.1 z)
  exact h.comp measurable_swap

lemma trkS2_Carath_comp_measurable {F : ℝ → Phase → Phase} (hF : trkS2_Carath F)
    {γ : ℝ → Phase} (hγ : Continuous γ) :
    Measurable (fun r : ℝ => F r (γ r)) :=
  (trkS2_Carath_uncurry_measurable hF).comp (measurable_id.prodMk hγ.measurable)

lemma trkS2_intervalIntegrable_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hmeas : Measurable f)
    (hbd : ∀ r ∈ Icc a b, ‖f r‖ ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hbd r ⟨hr.1.le, hr.2⟩

/-- The Picard operator on the space of continuous paths on `[a,b]`. -/
noncomputable def trkS2_T (F : ℝ → Phase → Phase) (a b : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (z : Phase) (γ : C(Icc a b, Phase)) : C(Icc a b, Phase) :=
  ContinuousMap.mk
    (fun u : Icc a b => z + ∫ r in a..(u : ℝ), F r (trkS2_ext hab γ r))
    (by
      have hcont : ContinuousOn (fun u : ℝ => z + ∫ r in a..u, F r (trkS2_ext hab γ r))
          (Icc a b) := by
        have hbase : ContinuousOn (fun u : ℝ => ∫ r in a..u, F r (trkS2_ext hab γ r))
            (uIcc a b) :=
          intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := a)
            (hint γ) left_mem_uIcc
        rw [uIcc_of_le hab] at hbase
        exact continuousOn_const.add hbase
      exact hcont.domRestrict)

lemma trkS2_T_apply (F : ℝ → Phase → Phase) (a b : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (z : Phase) (γ : C(Icc a b, Phase)) (u : Icc a b) :
    trkS2_T F a b hab hint z γ u = z + ∫ r in a..(u : ℝ), F r (trkS2_ext hab γ r) := rfl

/-- Integrated Lipschitz estimate for the Picard operator. -/
lemma trkS2_T_lipschitz (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) :
    LipschitzWith (1 / 2 : ℝ≥0) (trkS2_T F a b hab hint z) := by
  haveI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine LipschitzWith.of_dist_le_mul fun γ γ' => ?_
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro u
  rw [dist_eq_norm]
  have hu : (u : ℝ) ∈ Icc a b := u.property
  have hsub : uIcc a (u : ℝ) ⊆ uIcc a b := by
    rw [uIcc_of_le hu.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hu.2
  have h1u : IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a (u : ℝ) :=
    (hint γ).mono_set hsub
  have h2u : IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ' r)) volume a (u : ℝ) :=
    (hint γ').mono_set hsub
  have hdiff : trkS2_T F a b hab hint z γ u - trkS2_T F a b hab hint z γ' u =
      ∫ r in a..(u : ℝ), (F r (trkS2_ext hab γ r) - F r (trkS2_ext hab γ' r)) := by
    rw [trkS2_T_apply, trkS2_T_apply, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub h1u h2u]
  have hnorm : ‖trkS2_T F a b hab hint z γ u - trkS2_T F a b hab hint z γ' u‖
      ≤ L * dist γ γ' * |(u : ℝ) - a| := by
    rw [hdiff]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro r hr
    have hrI : r ∈ Ioc a (u : ℝ) := by
      simpa [Set.uIoc_of_le hu.1] using hr
    have hrIcc : r ∈ Icc a b := ⟨hrI.1.le, hrI.2.trans hu.2⟩
    have hlip_r := hlip r hrIcc (trkS2_ext hab γ r) (trkS2_ext hab γ' r)
    have hdist : ‖trkS2_ext hab γ r - trkS2_ext hab γ' r‖ ≤ dist γ γ' := by
      have h0 := ContinuousMap.dist_apply_le_dist (f := γ) (g := γ')
        ⟨trkS2_clamp a b r, trkS2_clamp_mem hab r⟩
      simpa [trkS2_ext, dist_eq_norm] using h0
    calc ‖F r (trkS2_ext hab γ r) - F r (trkS2_ext hab γ' r)‖
        ≤ L * ‖trkS2_ext hab γ r - trkS2_ext hab γ' r‖ := hlip_r
      _ ≤ L * dist γ γ' := mul_le_mul_of_nonneg_left hdist hLnn
  have hua : (u : ℝ) - a ≤ b - a := by linarith [hu.2]
  have hstep : L * dist γ γ' * ((u : ℝ) - a) ≤ (1 / 2) * dist γ γ' := by
    have hLdist : 0 ≤ L * dist γ γ' := mul_nonneg hLnn (dist_nonneg)
    have hmono : L * dist γ γ' * ((u : ℝ) - a) ≤ L * dist γ γ' * (b - a) :=
      mul_le_mul_of_nonneg_left hua hLdist
    calc L * dist γ γ' * ((u : ℝ) - a)
        ≤ L * dist γ γ' * (b - a) := hmono
      _ = (L * (b - a)) * dist γ γ' := by ring
      _ ≤ (1 / 2) * dist γ γ' := mul_le_mul_of_nonneg_right hsmall (dist_nonneg)
  calc dist (trkS2_T F a b hab hint z γ u) (trkS2_T F a b hab hint z γ' u)
      = ‖trkS2_T F a b hab hint z γ u - trkS2_T F a b hab hint z γ' u‖ := dist_eq_norm _ _
    _ ≤ L * dist γ γ' * |(u : ℝ) - a| := hnorm
    _ = L * dist γ γ' * ((u : ℝ) - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    _ ≤ (1 / 2) * dist γ γ' := hstep

lemma trkS2_T_contract (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) :
    ContractingWith (1 / 2 : ℝ≥0) (trkS2_T F a b hab hint z) :=
  ⟨by norm_num, trkS2_T_lipschitz F a b L hab hint hlip hLnn hsmall z⟩

/-- The local solution of the integral equation on `[a,b]`, as a fixed point of the Picard
operator. -/
noncomputable def trkS2_solMap (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) : C(Icc a b, Phase) :=
  letI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  letI : Nonempty (C(Icc a b, Phase)) := ⟨fun _ => z, continuous_const⟩
  ContractingWith.fixedPoint (trkS2_T F a b hab hint z)
    (trkS2_T_contract F a b L hab hint hlip hLnn hsmall z)

lemma trkS2_solMap_isFixed (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) :
    trkS2_T F a b hab hint z (trkS2_solMap F a b L hab hint hlip hLnn hsmall z) =
      trkS2_solMap F a b L hab hint hlip hLnn hsmall z := by
  exact (trkS2_T_contract F a b L hab hint hlip hLnn hsmall z).fixedPoint_isFixedPt

lemma trkS2_solMap_eq (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) (u : Icc a b) :
    trkS2_solMap F a b L hab hint hlip hLnn hsmall z u =
      z + ∫ r in a..(u : ℝ), F r (trkS2_ext hab
        (trkS2_solMap F a b L hab hint hlip hLnn hsmall z) r) := by
  have hfix := trkS2_solMap_isFixed F a b L hab hint hlip hLnn hsmall z
  conv_lhs => rw [← hfix]
  rw [trkS2_T_apply]

lemma trkS2_solMap_at_left (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z : Phase) :
    trkS2_solMap F a b L hab hint hlip hLnn hsmall z ⟨a, le_rfl, hab⟩ = z := by
  rw [trkS2_solMap_eq F a b L hab hint hlip hLnn hsmall z]
  simp

/-- Two Picard operators with different initial points differ only by the initial translation. -/
lemma trkS2_T_diff_init (F : ℝ → Phase → Phase) (a b : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (z z' : Phase) (γ : C(Icc a b, Phase)) :
    dist (trkS2_T F a b hab hint z γ) (trkS2_T F a b hab hint z' γ) ≤ dist z z' := by
  haveI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro u
  rw [trkS2_T_apply, trkS2_T_apply]
  have hz : (z + ∫ r in a..(u : ℝ), F r (trkS2_ext hab γ r)) -
      (z' + ∫ r in a..(u : ℝ), F r (trkS2_ext hab γ r)) = z - z' := by abel
  rw [dist_eq_norm, hz, ← dist_eq_norm]

lemma trkS2_solMap_lip (F : ℝ → Phase → Phase) (a b L : ℝ) (hab : a ≤ b)
    (hint : ∀ γ : C(Icc a b, Phase),
      IntervalIntegrable (fun r : ℝ => F r (trkS2_ext hab γ r)) volume a b)
    (hlip : ∀ r ∈ Icc a b, ∀ z z' : Phase, ‖F r z - F r z'‖ ≤ L * ‖z - z'‖)
    (hLnn : 0 ≤ L) (hsmall : L * (b - a) ≤ 1 / 2) (z z' : Phase) :
    dist (trkS2_solMap F a b L hab hint hlip hLnn hsmall z)
      (trkS2_solMap F a b L hab hint hlip hLnn hsmall z') ≤ 2 * dist z z' := by
  have hf := trkS2_T_contract F a b L hab hint hlip hLnn hsmall z
  have hg := trkS2_T_contract F a b L hab hint hlip hLnn hsmall z'
  have hfg : ∀ γ : C(Icc a b, Phase),
      dist (trkS2_T F a b hab hint z γ) (trkS2_T F a b hab hint z' γ) ≤ dist z z' :=
    fun γ => trkS2_T_diff_init F a b hab hint z z' γ
  have h := hf.fixedPoint_lipschitz_in_map hg hfg
  have hval : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have h2 : dist z z' / (1 - ((1 / 2 : ℝ≥0) : ℝ)) = 2 * dist z z' := by
    rw [hval]
    field_simp
    ring
  calc dist (trkS2_solMap F a b L hab hint hlip hLnn hsmall z)
        (trkS2_solMap F a b L hab hint hlip hLnn hsmall z')
      = dist (ContractingWith.fixedPoint (trkS2_T F a b hab hint z) hf)
          (ContractingWith.fixedPoint (trkS2_T F a b hab hint z') hg) := rfl
    _ ≤ dist z z' / (1 - ((1 / 2 : ℝ≥0) : ℝ)) := h
    _ = 2 * dist z z' := h2

end VPFPChaos.Tracking.S2
