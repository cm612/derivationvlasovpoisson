module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtDefs
public import ChaosF.Section7.Proofs.TwoVisitSide

/-! # Joint measurability of the exterior impulse in the sources and receiver -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S7
open scoped NNReal

private lemma arr_ext_time_sup {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ p, ContinuousOn (A p) (Icc a b))
    (hm : ∀ t ∈ Icc a b, Measurable (fun p => A p t)) :
    Measurable (fun p => sSup (A p '' Icc a b)) := by
  classical
  have hB (p : Ω) : BddAbove (A p '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hc p)).bddAbove
  obtain ⟨D, hDc, hD, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (Icc a b)
  refine measurable_of_Ioi fun r => ?_
  have he : (fun p => sSup (A p '' Icc a b)) ⁻¹' Ioi r = ⋃ t ∈ D, {p | r < A p t} := by
    ext p
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hp
      by_contra! hn
      have hclosed : IsClosed (Icc a b ∩ A p ⁻¹' Iic r) :=
        (hc p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hsub : D ⊆ Icc a b ∩ A p ⁻¹' Iic r := fun t ht => ⟨hD ht, hn t ht⟩
      have hsup : sSup (A p '' Icc a b) ≤ r := by
        refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact (closure_minimal hsub hclosed (hcl ht)).2
      exact (not_lt_of_ge hsup) hp
    · rintro ⟨t, ht, htr⟩
      exact htr.trans_le (le_csSup (hB p) (mem_image_of_mem _ (hD ht)))
  rw [he]
  exact MeasurableSet.biUnion hDc fun t ht => measurableSet_lt measurable_const (hm t (hD ht))

private lemma arr_ext_fixed_time {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (J : Finset (Fin N)) (g : ℝ → (Phase × Phase) → Pos) (hg : Measurable (Function.uncurry g))
    {a t M : ℝ} (hat : a ≤ t) (hcap : ∀ u p, ‖g u p‖ ≤ M)
    (hgm : ∀ x : Phase, Measurable (Function.uncurry fun u z => g u (x,z))) :
    Measurable (fun p : Config N × Phase =>
      arr_weighted_Z μ J (fun u z => g u (p.2,z)) a t p.1) := by
  let U := arr_weighted_ui g a t
  have hU : Measurable U := arr_weighted_ui_meas g hg hat
  let m (x : Phase) := ∫ z, U (x,z) ∂μ
  have hU' : Measurable (Function.uncurry fun x z => U (x,z)) := hU
  have hmm : Measurable m := (hU'.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have hsum (p : Config N × Phase) : arr_weighted_Z μ J (fun u z => g u (p.2,z)) a t p.1 =
      ∑ i ∈ J, (U (p.2, p.1 i) - m p.2) :=
    arr_weighted_Z_as_sum μ J (fun u z => g u (p.2,z)) (hgm p.2) hat
      (fun u _ z => hcap u (p.2,z)) p.1
  simp_rw [hsum]
  exact Finset.measurable_sum _ fun i _ =>
    (hU.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).sub
      (hmm.comp measurable_snd)

private lemma arr_ext_clamped {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (J : Finset (Fin N)) (g : ℝ → (Phase × Phase) → Pos)
    (hg : Measurable (Function.uncurry g)) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hcap : ∀ u p, ‖g u p‖ ≤ M) :
    let F (p : Config N × Phase) (t : ℝ) := arr_weighted_Z μ J (fun u z => g u (p.2,z)) a t p.1
    let V (p : Config N × Phase) := sSup ((fun t => ‖F p t‖) '' Icc a b)
    Measurable V ∧ (∀ p, |V p| ≤ (2*N*M)*(b-a)) ∧ (∀ p, 0 ≤ V p) := by
  intro F V
  have hgm (x : Phase) : Measurable (Function.uncurry fun u z => g u (x,z)) :=
    hg.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hinc (p : Config N × Phase) (u : ℝ) (hu : u ∈ Icc a b)
      (v : ℝ) (hv : v ∈ Icc u b) : ‖F p v - F p u‖ ≤ (2*N*M)*(v-u) :=
    ((arr_weighted_increments μ J (fun u z => g u (p.2,z)) (hgm p.2)
      hab hM (fun u _ z => hcap u (p.2,z))).2 u hu v hv).1 p.1
  have hcont (p : Config N × Phase) : ContinuousOn (F p) (Icc a b) := by
    let K : ℝ≥0 := ⟨2*N*M, by positivity⟩
    apply (show LipschitzOnWith K (F p) (Icc a b) from ?_).continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    change dist (F p u) (F p v) ≤ (2*N*M)*dist u v
    rcases le_total u v with huv | hvu
    · rw [dist_comm (F p u) (F p v), dist_eq_norm, dist_comm u v, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hinc p u hu v ⟨huv,hv.2⟩
    · rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hinc p v hv u ⟨hvu,hu.2⟩
  have hbdd (p : Config N × Phase) : BddAbove ((fun t => ‖F p t‖) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hcont p).norm).bddAbove
  have ha := left_mem_Icc.mpr hab
  have hnonneg (p : Config N × Phase) : 0 ≤ V p :=
    (norm_nonneg _).trans (le_csSup (hbdd p) (mem_image_of_mem _ ha))
  refine ⟨arr_ext_time_sup (fun p t => ‖F p t‖) hab (fun p => (hcont p).norm)
    (fun t htu => (arr_ext_fixed_time μ J g hg htu.1 hcap hgm).norm), ?_, hnonneg⟩
  intro p
  rw [abs_of_nonneg (hnonneg p)]
  refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_
  rintro _ ⟨t, htu, rfl⟩
  have hz : F p a = 0 := by simp [F, arr_weighted_Z]
  have hbound := hinc p a ha t htu
  rw [hz, sub_zero] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right htu.2 _) (by positivity))

theorem arr_ext_meas_bound {N : ℕ} (hn : 2 ≤ N) {E : Env} {I : Step N} {pad Cf cf : ℝ}
    (h : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h)
    (b : Bool) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (J : Finset (Fin N)) :
    Measurable (fun p : Config N × Phase => arr_ext_A E I b χ J p.1 p.2) ∧
      (∀ Z x, |arr_ext_A E I b χ J Z x| ≤ (2*N*(charge N*(16/(dPlus I.h N)^2)))*(I.b-I.a)) ∧
      (∀ Z x, 0 ≤ arr_ext_A E I b χ J Z x) := by
  let s := I.from' b
  let μ := RepulsiveChaos.markLaw E.f s
  have hwin (u : ℝ) (hu : u ∈ Icc I.a I.b) : u ∈ paddedWindow E.T pad := by
    have hp := h.data.pad_pos
    exact ⟨by linarith [ht.start, hu.1], by linarith [ht.stop, hu.2]⟩
  have hs : s ∈ paddedWindow E.T pad := hwin s (by
    cases b <;> simp [s, Step.from', ht.order])
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts h.data.toDensData s hs).1
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  let d := dPlus I.h N
  have hd : 0 < d := Real.rpow_pos_of_pos (mul_pos hn₀ hh) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let M := charge N * (16 / d^2)
  have hM : 0 ≤ M := by unfold M; positivity
  let c (u : ℝ) := max I.a (min u I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b := ⟨le_max_left _ _, max_le ht.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock h.flow hs c hc (fun u => hwin (c u) (hcm u))
  let g (u : ℝ) (p : Phase × Phase) := arr_ext_g E I b χ p.1 (c u) p.2
  have hg : Measurable (Function.uncurry g) := by
    have h₁ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.1) :=
      hflow.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    have h₂ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.2) :=
      hflow.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    exact ((xt_out_meas hχ h.cut hε d).comp (h₁.fst.sub h₂.fst).measurable).const_smul (charge N)
  have hcap (u : ℝ) (p : Phase × Phase) : ‖g u p‖ ≤ M := by
    unfold g arr_ext_g
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ h.cut hε hd _).2 hq
  let F (p : Config N × Phase) (t : ℝ) := arr_weighted_Z μ J (fun u z => g u (p.2,z)) I.a t p.1
  have heq (t : ℝ) (htu : t ∈ Icc I.a I.b) (Z : Config N) (x : Phase) :
      F (Z,x) t = arr_weighted_Z μ J (arr_ext_g E I b χ x) I.a t Z := by
    unfold F arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htu.1] at hu
    simp only [g, hce u ⟨hu.1,hu.2.trans htu.2⟩]
  have hsup (Z : Config N) (x : Phase) :
      arr_ext_A E I b χ J Z x = sSup ((fun t => ‖F (Z,x) t‖) '' Icc I.a I.b) := by
    unfold arr_ext_A
    rw [Set.image_congr (fun t ht' => congrArg norm (heq t ht' Z x).symm)]
  obtain ⟨hm, hbdd, hp⟩ := arr_ext_clamped μ J g hg ht.order hM hcap
  refine ⟨?_, ?_, ?_⟩
  · have he : (fun p : Config N × Phase => arr_ext_A E I b χ J p.1 p.2) =
        (fun p => sSup ((fun t => ‖F p t‖) '' Icc I.a I.b)) := funext fun p => hsup p.1 p.2
    rw [he]
    exact hm
  · intro Z x
    rw [hsup]
    exact hbdd (Z,x)
  · intro Z x
    rw [hsup]
    exact hp (Z,x)

theorem arr_ext_meas {N : ℕ} (hn : 2 ≤ N) {E : Env} {I : Step N} {pad Cf cf : ℝ}
    (h : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h)
    (b : Bool) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (J : Finset (Fin N)) :
    Measurable (fun p : Config N × Phase => arr_ext_A E I b χ J p.1 p.2) ∧
      (∃ M : ℝ, ∀ Z x, |arr_ext_A E I b χ J Z x| ≤ M) ∧
      (∀ Z x, 0 ≤ arr_ext_A E I b χ J Z x) := by
  obtain ⟨hm,hb,hnn⟩ := arr_ext_meas_bound hn h ht hh b χ hχ J
  exact ⟨hm,⟨_,hb⟩,hnn⟩

end ChaosF.Proofs
