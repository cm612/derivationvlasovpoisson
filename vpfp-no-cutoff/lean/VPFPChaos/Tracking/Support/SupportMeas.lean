module

public import VPFPChaos.Tracking.Support.SupportBasic
public import VPFPChaos.Tracking.H3ProjectionCore
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Support library for H2--H4: measurability of the energy and stopped density

Measurability of the Newton defect `g`, the energy `𝔥_k`, and the stopped marginal
density `trkH3_hdens`/`trkH4_hdens` as functions of the phase configuration.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The H3 Newton defect is measurable in its spatial argument. -/
lemma trkSupport_trkH3_g_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Measurable (Interface.trkH3_g φ a) := by
  have hA1 := trkSupport_trkA1_Mollifier_of_trkH3 hφ
  have hHcont : ContinuousOn (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_H φ a r)
      (Ioi 0) := by
    intro r hr
    exact (VPFPChaos.Tracking.A1.trkA1_H_hasDerivAt hA1 ha hr).continuousAt.continuousWithinAt
  have hcont_nz : ContinuousOn (Interface.trkA1_g φ a) {x : Pos | x ≠ 0} := by
    have hcomp : ContinuousOn (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} :=
      continuous_norm.continuousOn
    have hmaps : MapsTo (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} (Ioi 0) := by
      intro x hx
      exact norm_pos_iff.mpr hx
    have h1 := hHcont.comp hcomp hmaps
    refine h1.congr fun x hx => ?_
    exact VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx
  have hmeasA1 : Measurable (Interface.trkA1_g φ a) := by
    refine hcont_nz.measurable_of_countable_compl ?_
    have hcompl : ({x : Pos | x ≠ 0}ᶜ) = {0} := by
      ext x
      simp
    rw [hcompl]
    exact Set.countable_singleton 0
  have hEq : Interface.trkH3_g φ a = Interface.trkA1_g φ a := by
    funext x
    exact trkSupport_trkH3_g_eq_trkA1 φ a x
  rw [hEq]
  exact hmeasA1

/-- The H4 Newton defect is measurable in its spatial argument. -/
lemma trkSupport_trkH4_g_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Measurable (Interface.trkH4_g φ a) := by
  have hA1 := trkSupport_trkA1_Mollifier_of_trkH4 hφ
  have hHcont : ContinuousOn (fun r : ℝ => VPFPChaos.Tracking.A1.trkA1_H φ a r)
      (Ioi 0) := by
    intro r hr
    exact (VPFPChaos.Tracking.A1.trkA1_H_hasDerivAt hA1 ha hr).continuousAt.continuousWithinAt
  have hcont_nz : ContinuousOn (Interface.trkA1_g φ a) {x : Pos | x ≠ 0} := by
    have hcomp : ContinuousOn (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} :=
      continuous_norm.continuousOn
    have hmaps : MapsTo (fun x : Pos => ‖x‖) {x : Pos | x ≠ 0} (Ioi 0) := by
      intro x hx
      exact norm_pos_iff.mpr hx
    have h1 := hHcont.comp hcomp hmaps
    refine h1.congr fun x hx => ?_
    exact VPFPChaos.Tracking.A1.trkA1_g_eq_H hA1 ha hx
  have hmeasA1 : Measurable (Interface.trkA1_g φ a) := by
    refine hcont_nz.measurable_of_countable_compl ?_
    have hcompl : ({x : Pos | x ≠ 0}ᶜ) = {0} := by
      ext x
      simp
    rw [hcompl]
    exact Set.countable_singleton 0
  have hEq : Interface.trkH4_g φ a = Interface.trkA1_g φ a := by
    funext x
    exact trkSupport_trkH4_g_eq_trkA1 φ a x
  rw [hEq]
  exact hmeasA1

/-- The H3 energy `𝔥_k` is measurable in the phase configuration. -/
lemma trkSupport_trkH3_Hk_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Measurable (Interface.trkH3_Hk φ N k) := by
  have ha : 0 < Interface.trkH3_a N := trkSupport_trkH3_a_pos hN
  have hg : Measurable (Interface.trkH3_g φ (Interface.trkH3_a N)) :=
    trkSupport_trkH3_g_measurable hφ ha
  unfold Interface.trkH3_Hk
  refine Measurable.add ?_ (Measurable.mul measurable_const ?_)
  · refine Finset.measurable_sum _ fun i _ => ?_
    have hcoord : Measurable (fun z : Fin k → Phase => (z i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    exact (continuous_norm.measurable.comp hcoord).pow_const 2
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have harg : Measurable (fun z : Fin k → Phase => (z i).1 - (z j).1) :=
        (measurable_fst.comp (measurable_pi_apply i)).sub
          (measurable_fst.comp (measurable_pi_apply j))
      exact hg.comp harg
    · simp only [hij, ↓reduceIte]
      exact measurable_const

/-- The H4 mollifier predicate implies the H3 mollifier predicate. -/
lemma trkSupport_trkH3_Mollifier_of_trkH4 {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) : Interface.trkH3_Mollifier φ :=
  ⟨hφ.nonneg, hφ.radial, hφ.contDiff, hφ.support, hφ.integral⟩

/-- The H4 energy `𝔥_k` is measurable in the phase configuration. -/
lemma trkSupport_trkH4_Hk_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    Measurable (Interface.trkH4_Hk φ N k) := by
  have hEq : Interface.trkH4_Hk φ N k = Interface.trkH3_Hk φ N k := by
    funext z
    exact trkSupport_trkH4_Hk_eq_trkH3 φ N k z
  rw [hEq]
  exact trkSupport_trkH3_Hk_measurable (trkSupport_trkH3_Mollifier_of_trkH4 hφ) hN k

/-- The H3 stopped marginal density `h_k(s)` is measurable in the phase variable. -/
lemma trkSupport_trkH3_hdens_measurable (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    Measurable (Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
  unfold Interface.trkH3_hdens
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- The H4 stopped marginal density `h_k(s)` is measurable in the phase variable. -/
lemma trkSupport_trkH4_hdens_measurable (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    Measurable (Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) := by
  unfold Interface.trkH4_hdens
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- The H3 stopped marginal density is nonnegative. -/
lemma trkSupport_trkH3_hdens_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (z : Fin k → Phase) :
    0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z :=
  ENNReal.toReal_nonneg

/-- The H4 stopped marginal density is nonnegative. -/
lemma trkSupport_trkH4_hdens_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) (z : Fin k → Phase) :
    0 ≤ Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z :=
  ENNReal.toReal_nonneg

/-- The H3 `Y_k` integrand is measurable as a function of the phase configuration. -/
lemma trkSupport_trkH3_Y_integrand_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (m : ℝ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (q : ℕ) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH3_Hk φ N k w) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q k w := by
  have hHk := trkSupport_trkH3_Hk_measurable hφ hN k
  have hhd := trkSupport_trkH3_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun
    fIn W Z t s
  have hexp : Measurable fun w : Fin k → Phase =>
      Real.exp (lam s * Interface.trkH3_Hk φ N k w) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk)
  have hW : Measurable fun w : Fin k → Phase => Interface.trkH3_Wcal m q k w :=
    (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q k).measurable
  exact ((hexp.mul hhd).pow_const q).mul hW

/-- The H4 `Y_k` integrand is measurable as a function of the phase configuration. -/
lemma trkSupport_trkH4_Y_integrand_measurable {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) {N : ℕ} (hN : 1 ≤ N)
    (m : ℝ) (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (q : ℕ) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (lam : ℝ → ℝ) (t s : ℝ) :
    Measurable fun w : Fin k → Phase =>
      (Real.exp (lam s * Interface.trkH4_Hk φ N k w) *
        Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q k w := by
  have hHk := trkSupport_trkH4_Hk_measurable hφ hN k
  have hhd := trkSupport_trkH4_hdens_measurable φ m N b M0 T E k hk α u Gfun mfun
    fIn W Z t s
  have hexp : Measurable fun w : Fin k → Phase =>
      Real.exp (lam s * Interface.trkH4_Hk φ N k w) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hHk)
  have hW : Measurable fun w : Fin k → Phase => Interface.trkH4_Wcal m q k w := by
    have hEq : Interface.trkH4_Wcal m q k = Interface.trkH3_Wcal m q k := by
      funext z
      exact trkSupport_trkH4_Wcal_eq_trkH3 m q k z
    rw [hEq]
    exact (VPFPChaos.Tracking.H3.trkH3_Wcal_continuous m q k).measurable
  exact ((hexp.mul hhd).pow_const q).mul hW

/-- The lower Lebesgue integral of `ENNReal.ofReal (trkH3_hdens ...)` is bounded by
the total mass of the stopped marginal `trkH3_hk`. -/
lemma trkSupport_trkH3_hdens_lintegral_le (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun
          mfun fIn W Z t s z) ∂(volume : Measure (Fin k → Phase)))
      ≤ (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) Set.univ := by
  have hmono : (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun
          mfun fIn W Z t s z) ∂(volume : Measure (Fin k → Phase)))
      ≤ ∫⁻ z : Fin k → Phase,
          (Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s).rnDeriv
            (volume : Measure (Fin k → Phase)) z
          ∂(volume : Measure (Fin k → Phase)) := by
    refine lintegral_mono fun z => ?_
    unfold Interface.trkH3_hdens
    exact ENNReal.ofReal_toReal_le
  refine hmono.trans ?_
  exact MeasureTheory.Measure.lintegral_rnDeriv_le

/-- The lower Lebesgue integral of `ENNReal.ofReal (trkH4_hdens ...)` is bounded by
the total mass of the stopped marginal `trkH4_hk`. -/
lemma trkSupport_trkH4_hdens_lintegral_le (φ : Pos → ℝ) (m : ℝ) (N : ℕ)
    (b M0 T : ℝ) (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun
          mfun fIn W Z t s z) ∂(volume : Measure (Fin k → Phase)))
      ≤ (Interface.trkH4_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s) Set.univ := by
  have hmono : (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal (Interface.trkH4_hdens φ m N b M0 T E k hk α u Gfun
          mfun fIn W Z t s z) ∂(volume : Measure (Fin k → Phase)))
      ≤ ∫⁻ z : Fin k → Phase,
          (Interface.trkH4_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s).rnDeriv
            (volume : Measure (Fin k → Phase)) z
          ∂(volume : Measure (Fin k → Phase)) := by
    refine lintegral_mono fun z => ?_
    unfold Interface.trkH4_hdens
    exact ENNReal.ofReal_toReal_le
  refine hmono.trans ?_
  exact MeasureTheory.Measure.lintegral_rnDeriv_le

end VPFPChaos.Tracking.Support
