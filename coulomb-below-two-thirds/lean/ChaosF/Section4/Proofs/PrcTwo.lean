module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PrcMeas

/-! # Part F, Section 4: pair and tuple probabilities from the one-mark statement (P1)

`PrcPairProb` is the statement of `prc_pair_prob` (one mark of speed at most `L²`, bound uniform in
the mark).  From it we deduce the two-copy statement `prc_pair_two` and the three-copy statement
`prc_pair_tuple` by Fubini on the first mark: the first mark is integrated against the start law,
and for a fixed first mark the inner pair (resp. the two inner pairs, which are independent given
the first mark) are bounded by the one-mark bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

open ChaosF

/-- The statement of the one-mark pair probability (the statement of `prc_pair_prob`). -/
def PrcPairProb (T pad Cf cf : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ I : Step N, I.Scales → I.InTime T → ∀ (back : Bool) (z : Phase), ‖z.2‖ ≤ logScale N ^ 2 →
    ∀ r u : ℝ, E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
      RepulsiveChaos.markLaw E.f (I.from' back)
        {z' | ‖z'.2‖ ≤ logScale N ^ 2 ∧ I.pr E back z z' ≤ r ∧ I.pu E back z z' ≤ u}
        ≤ ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4))

/-- Positivity of the step lengths on the scales of the steps. -/
lemma prc_step_h_pos {N : ℕ} (hN : 1 ≤ N) {I : Step N} (hs : I.Scales) : 0 < I.h := by
  have hp : ∀ j : ℤ, 0 < powScale j N := fun j => by
    unfold powScale
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  rcases hs with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1.1]; exact hp _
  · rw [h1]; exact hp _
  · rw [h1]; exact hp _

/-- The speed condition and the two bounds form a measurable set of pairs. -/
lemma prc_pair_set_meas {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) (L r u : ℝ) :
    MeasurableSet {p : Phase × Phase | ‖p.2.2‖ ≤ L ∧ I.pr E back p.1 p.2 ≤ r ∧ I.pu E back p.1 p.2 ≤ u} := by
  have h1 : Measurable fun p : Phase × Phase => ‖p.2.2‖ :=
    (by fun_prop : Continuous fun p : Phase × Phase => ‖p.2.2‖).measurable
  exact (measurableSet_le h1 measurable_const).inter
    ((measurableSet_le (prc_pr_measurable hE I hI back) measurable_const).inter
      (measurableSet_le (prc_pu_measurable hE I hI back) measurable_const))

/-- The section of the pair set at a fixed first mark is the one-mark set. -/
lemma prc_pair_fst_meas {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) (L r u : ℝ) (x : Phase) :
    MeasurableSet {z : Phase | ‖z.2‖ ≤ L ∧ I.pr E back x z ≤ r ∧ I.pu E back x z ≤ u} := by
  have hm : Measurable fun z : Phase => (x, z) := measurable_const.prodMk measurable_id
  have hS := prc_pair_set_meas hE I hI back L r u
  have hs : {z : Phase | ‖z.2‖ ≤ L ∧ I.pr E back x z ≤ r ∧ I.pu E back x z ≤ u} =
      (fun z : Phase => (x, z)) ⁻¹' {p : Phase × Phase | ‖p.2.2‖ ≤ L ∧ I.pr E back p.1 p.2 ≤ r ∧ I.pu E back p.1 p.2 ≤ u} := rfl
  rw [hs]
  exact hm hS

/-- The sections of the pair set at a fixed first mark, `(x, ·)` in the product. -/
lemma prc_prob_one {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ}
    (I : Step N) (hI : I.InTime E.T) (back : Bool) :
    IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) := by
  have hmem : I.from' back ∈ paddedWindow E.T pad :=
    prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  exact (dns_markLaw_facts hE.data.toDensData (I.from' back) hmem).1

/-- **Pair probability for two copies** (P1, from the one-mark statement). -/
theorem prc_pair_two_of {T pad Cf cf : ℝ} (h : PrcPairProb T pad Cf cf) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∀ r u : ℝ, E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
        (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' back))
          {w : Fin 2 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧
            I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u}
          ≤ ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4)) := by
  obtain ⟨C, hC, m, N₀, hpair⟩ := h
  refine ⟨C, hC, m, N₀, fun E hE hT N hN hN2 I hsc hI back r u hr1 hr2 hru hu => ?_⟩
  subst hT
  have := prc_prob_one hE I hI back
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  -- the set of pairs, as the preimage of a measurable product set of `Phase × Phase`
  let A2 : Set (Phase × Phase) := {p | ‖p.1.2‖ ≤ logScale N ^ 2 ∧ ‖p.2.2‖ ≤ logScale N ^ 2 ∧
    I.pr E back p.1 p.2 ≤ r ∧ I.pu E back p.1 p.2 ≤ u}
  have hA2 : MeasurableSet A2 := by
    have h1 : Measurable fun p : Phase × Phase => ‖p.1.2‖ :=
      (by fun_prop : Continuous fun p : Phase × Phase => ‖p.1.2‖).measurable
    exact (measurableSet_le h1 measurable_const).inter (prc_pair_set_meas hE I hI back _ r u)
  have hset : {w : Fin 2 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧
      I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u} = MeasurableEquiv.finTwoArrow ⁻¹' A2 := rfl
  rw [hset, (measurePreserving_finTwoArrow μ).measure_preimage hA2.nullMeasurableSet,
    Measure.prod_apply hA2]
  refine le_trans (lintegral_mono (g := fun _ : Phase =>
      ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4))) fun x => ?_) ?_
  · by_cases hx : ‖x.2‖ ≤ logScale N ^ 2
    · have hsub : Prod.mk x ⁻¹' A2 ⊆ {z' : Phase | ‖z'.2‖ ≤ logScale N ^ 2 ∧ I.pr E back x z' ≤ r ∧
          I.pu E back x z' ≤ u} := fun z hz => ⟨hz.2.1, hz.2.2.1, hz.2.2.2⟩
      exact (measure_mono hsub).trans (hpair E hE rfl N hN hN2 I hsc hI back x hx r u hr1 hr2 hru hu)
    · have : Prod.mk x ⁻¹' A2 = ∅ := by
        ext z
        simp only [mem_preimage, A2, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h' => hx h'.1
      rw [this, measure_empty]
      exact zero_le
  · rw [lintegral_const, measure_univ, mul_one]

/-- **Tuple probability** (P1, from the one-mark statement): two pairs sharing the first label. -/
theorem prc_pair_tuple_of {T pad Cf cf : ℝ} (h : PrcPairProb T pad Cf cf) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∀ r u r' u' : ℝ, E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
        E.ε N ≤ r' → r' ≤ 1 → r' / I.h ≤ u' → u' ≤ 4 * logScale N ^ 2 →
        (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw E.f (I.from' back))
          {w : Fin 3 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧
            (‖(w 1).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u) ∧
            (‖(w 2).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 2) ≤ r' ∧ I.pu E back (w 0) (w 2) ≤ u')}
          ≤ ENNReal.ofReal ((C * logScale N ^ m) ^ 2 *
              ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) := by
  obtain ⟨C, hC, m, N₀, hpair⟩ := h
  refine ⟨C, hC, m, N₀, fun E hE hT N hN hN2 I hsc hI back r u r' u' hr1 hr2 hru hu hr1' hr2' hru' hu' => ?_⟩
  subst hT
  have := prc_prob_one hE I hI back
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  have hL : 0 < logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_pos (by exact_mod_cast (show 1 < 2 * N by omega))
  have hh : 0 < I.h := prc_step_h_pos (by omega) hsc
  -- the first mark, and the two sections (the second and third marks given the first)
  let A : Phase → Set Phase := fun x => {z | ‖z.2‖ ≤ logScale N ^ 2 ∧ I.pr E back x z ≤ r ∧ I.pu E back x z ≤ u}
  let B : Phase → Set Phase := fun x => {z | ‖z.2‖ ≤ logScale N ^ 2 ∧ I.pr E back x z ≤ r' ∧ I.pu E back x z ≤ u'}
  -- bound on the product of the two sections
  have hbound : ∀ x : Phase, (‖x.2‖ ≤ logScale N ^ 2) →
      μ (A x) * μ (B x) ≤ ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4)) *
        ENNReal.ofReal (C * logScale N ^ m * (I.h * r' ^ 2 * u' ^ 4)) := by
    intro x hx
    exact mul_le_mul' (hpair E hE rfl N hN hN2 I hsc hI back x hx r u hr1 hr2 hru hu)
      (hpair E hE rfl N hN hN2 I hsc hI back x hx r' u' hr1' hr2' hru' hu')
  have hK : ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4)) *
      ENNReal.ofReal (C * logScale N ^ m * (I.h * r' ^ 2 * u' ^ 4)) =
      ENNReal.ofReal ((C * logScale N ^ m) ^ 2 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- the three-fold product as `μ ⊗ (μ ⊗ μ)` (first coordinate split off)
  have hmp3 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hmp2 := measurePreserving_finTwoArrow μ
  let S1 : Set (Phase × Phase) := {q | ‖q.2.2‖ ≤ logScale N ^ 2 ∧ I.pr E back q.1 q.2 ≤ r ∧ I.pu E back q.1 q.2 ≤ u}
  let S2 : Set (Phase × Phase) := {q | ‖q.2.2‖ ≤ logScale N ^ 2 ∧ I.pr E back q.1 q.2 ≤ r' ∧ I.pu E back q.1 q.2 ≤ u'}
  have hS1 : MeasurableSet S1 := prc_pair_set_meas hE I hI back _ r u
  have hS2 : MeasurableSet S2 := prc_pair_set_meas hE I hI back _ r' u'
  have hspeed : MeasurableSet {p : Phase × (Fin 2 → Phase) | ‖p.1.2‖ ≤ logScale N ^ 2} := by
    have h1 : Measurable fun p : Phase × (Fin 2 → Phase) => ‖p.1.2‖ :=
      (by fun_prop : Continuous fun p : Phase × (Fin 2 → Phase) => ‖p.1.2‖).measurable
    exact measurableSet_le h1 measurable_const
  let B3 : Set (Phase × (Fin 2 → Phase)) := {p | ‖p.1.2‖ ≤ logScale N ^ 2} ∩
    (((fun p : Phase × (Fin 2 → Phase) => (p.1, p.2 0)) ⁻¹' S1) ∩
      ((fun p : Phase × (Fin 2 → Phase) => (p.1, p.2 1)) ⁻¹' S2))
  have hB3 : MeasurableSet B3 := by
    refine hspeed.inter ((hS1.preimage ?_).inter (hS2.preimage ?_))
    · exact measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    · exact measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)
  have hS3 : {w : Fin 3 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧
      (‖(w 1).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u) ∧
      (‖(w 2).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 2) ≤ r' ∧ I.pu E back (w 0) (w 2) ≤ u')} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Phase) 0) ⁻¹' B3 := rfl
  rw [hS3, hmp3.measure_preimage_equiv B3, Measure.prod_apply hB3]
  refine le_trans (lintegral_mono (g := fun _ : Phase => ENNReal.ofReal ((C * logScale N ^ m) ^ 2 *
      ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)))) fun x => ?_) ?_
  · by_cases hx : ‖x.2‖ ≤ logScale N ^ 2
    · have hsec : Prod.mk x ⁻¹' B3 =
          (MeasurableEquiv.finTwoArrow) ⁻¹' ((Prod.mk x ⁻¹' S1) ×ˢ (Prod.mk x ⁻¹' S2)) := by
        ext y
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx, h.1, h.2⟩⟩
      show (Measure.pi fun _ : Fin 2 => μ) (Prod.mk x ⁻¹' B3) ≤
        ENNReal.ofReal ((C * logScale N ^ m) ^ 2 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)))
      rw [hsec, hmp2.measure_preimage_equiv, Measure.prod_prod]
      exact (mul_le_mul' (hpair E hE rfl N hN hN2 I hsc hI back x hx r u hr1 hr2 hru hu)
        (hpair E hE rfl N hN hN2 I hsc hI back x hx r' u' hr1' hr2' hru' hu')).trans (le_of_eq hK)
    · have : Prod.mk x ⁻¹' B3 = ∅ := by
        ext y
        simp only [mem_preimage, B3, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun h' => hx h'.1
      rw [this, measure_empty]
      exact zero_le
  · rw [lintegral_const, measure_univ, mul_one]
