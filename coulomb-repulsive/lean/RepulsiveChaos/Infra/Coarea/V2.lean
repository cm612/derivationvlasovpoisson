module

public import RepulsiveChaos.Infra.Coarea.Defs
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Classical Function
open scoped ENNReal

theorem criticalValues_null_proof (r : ℝ → ℝ) (T : ℝ) (hr : ContDiff ℝ 1 r) :
    volume (r '' {t | t ∈ Icc 0 T ∧ deriv r t = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
  · intro t ht
    have h := ((hr.differentiable (by norm_num) t).hasDerivAt).hasFDerivAt
    rw [ht.2] at h
    simpa using h.hasFDerivWithinAt (s := {t | t ∈ Icc 0 T ∧ deriv r t = 0})
  · intro t ht
    simp

/-- Two distinct complete sublevel components have disjoint interiors. -/
theorem deep_excursion_disjoint {r : ℝ → ℝ} {T ρ : ℝ} {e e' : ℝ × ℝ}
    (he : DeepExcursion r T ρ e) (he' : DeepExcursion r T ρ e')
    (hne : e ≠ e') : Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2) := by
  rw [Set.disjoint_left]
  intro t ht ht'
  rcases he with ⟨_,hab,_,ha,hb,hi,_⟩
  rcases he' with ⟨_,hcd,_,hc,hd,hj,_⟩
  have h1 : e.1 = e'.1 := by
    rcases lt_trichotomy e.1 e'.1 with h | h | h
    · have hcontra := hi e'.1 ⟨h,ht'.1.trans ht.2⟩
      linarith
    · exact h
    · have hcontra := hj e.1 ⟨h,ht.1.trans ht'.2⟩
      linarith
  have h2 : e.2 = e'.2 := by
    rcases lt_trichotomy e.2 e'.2 with h | h | h
    · have hcontra := hj e.2 ⟨ht'.1.trans ht.2,h⟩
      linarith
    · exact h
    · have hcontra := hi e'.2 ⟨ht.1.trans ht'.2,h⟩
      linarith
  exact hne (Prod.ext h1 h2)

theorem deep_excursion_length {r : ℝ → ℝ} {T ρ M : ℝ} {e : ℝ × ℝ}
    (hρ : 0 < ρ) (_hM : 0 ≤ M) (hr : ContDiff ℝ 1 r)
    (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M)
    (he : DeepExcursion r T ρ e) : ρ ≤ M*(e.2-e.1) := by
  rcases he with ⟨ha,hab,hb,hea,heb,_,c,hc,hdeep⟩
  have hmv : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T →
      |r b-r a| ≤ M*(b-a) := by
    intro a b h0 hab hT
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r) (f' := deriv r) (s := Icc a b)
      (fun s _ => ((hr.differentiable (by norm_num) s).hasDerivAt).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hbound s ⟨h0.trans hs.1,hs.2.trans hT⟩)
      (convex_Icc a b) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have h1 := hmv ha hc.1.le (hc.2.le.trans hb)
  have h2 := hmv (ha.trans hc.1.le) hc.2.le hb
  rw [hea,abs_of_nonpos (by linarith)] at h1
  rw [heb,abs_of_nonneg (by linarith)] at h2
  linarith

theorem deep_excursion_family_card {r : ℝ → ℝ} {T ρ M : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hM : 0 ≤ M) (hr : ContDiff ℝ 1 r)
    (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M)
    (es : Finset (ℝ × ℝ)) (hes : ∀ e ∈ es, DeepExcursion r T ρ e) :
    (es.card : ℝ)*ρ ≤ M*T := by
  have hdisj : Set.PairwiseDisjoint (↑es : Set (ℝ × ℝ)) (fun e => Ioo e.1 e.2) :=
    fun e he e' he' hne => deep_excursion_disjoint (hes e he) (hes e' he') hne
  have hsubset : (⋃ e ∈ es, Ioo e.1 e.2) ⊆ Ioo 0 T := by
    intro t ht
    obtain ⟨e,ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨he,ht⟩ := Set.mem_iUnion.mp ht
    exact ⟨(hes e he).1.trans_lt ht.1, ht.2.trans_le (hes e he).2.2.1⟩
  have hm := measure_mono (μ := (volume : Measure ℝ)) hsubset
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)] at hm
  simp_rw [Real.volume_Ioo] at hm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e he => sub_nonneg.mpr (hes e he).2.1.le)] at hm
  have hlen : ∑ e ∈ es, (e.2-e.1) ≤ T := by
    apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ T)).mp
    simpa using hm
  calc (es.card : ℝ)*ρ = ∑ _e ∈ es, ρ := by simp
    _ ≤ ∑ e ∈ es, M*(e.2-e.1) := Finset.sum_le_sum
      (fun e he => deep_excursion_length hρ hM hr hbound (hes e he))
    _ = M*∑ e ∈ es, (e.2-e.1) := by rw [Finset.mul_sum]
    _ ≤ M*T := mul_le_mul_of_nonneg_left hlen hM

theorem deepExcursion_finite_proof (r : ℝ → ℝ) {T ρ M : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hr : ContDiff ℝ 1 r) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ es : Finset (ℝ × ℝ),
      (∀ e, e ∈ es ↔ DeepExcursion r T ρ e) ∧
      (∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2)) ∧
      (es.card : ℝ) * ρ ≤ M*T := by
  classical
  let E := {e : ℝ × ℝ | DeepExcursion r T ρ e}
  have hfinite : E.Finite := by
    by_contra h
    have hinf : E.Infinite := h
    obtain ⟨es,hs,hsc⟩ := hinf.exists_subset_card_eq (⌈M*T/ρ⌉₊+1)
    have hes : ∀ e ∈ es, DeepExcursion r T ρ e := by
      intro e he
      exact hs he
    have hcard := deep_excursion_family_card hT hρ hM hr hbound es hes
    rw [hsc] at hcard
    have hceil := Nat.le_ceil (M*T/ρ)
    rw [div_le_iff₀ hρ] at hceil
    push_cast at hcard
    nlinarith
  refine ⟨hfinite.toFinset,fun e => hfinite.mem_toFinset, ?_,?_⟩
  · intro e he e' he' hne
    exact deep_excursion_disjoint (hfinite.mem_toFinset.mp he) (hfinite.mem_toFinset.mp he') hne
  · exact deep_excursion_family_card hT hρ hM hr hbound _ (fun e he => hfinite.mem_toFinset.mp he)

/-- The noncritical open time set admits a countable measurable disjoint cover
on which the radial path is injective. Rational open intervals of a single
derivative sign suffice; no connected-component enumeration is needed. -/
theorem regular_crossing_partition (r : ℝ → ℝ) (T : ℝ) (hr : ContDiff ℝ 1 r) :
    ∃ U : ℕ → Set ℝ, (∀ n, MeasurableSet (U n)) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      (⋃ n, U n) = {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0} ∧
      ∀ n, Set.InjOn r (U n) := by
  classical
  have hc : Continuous (deriv r) := hr.continuous_deriv (by norm_num)
  let R := {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0}
  let Pos := Ioo (0:ℝ) T ∩ (deriv r) ⁻¹' Ioi 0
  let Neg := Ioo (0:ℝ) T ∩ (deriv r) ⁻¹' Iio 0
  have hop : IsOpen Pos := isOpen_Ioo.inter (isOpen_Ioi.preimage hc)
  have hon : IsOpen Neg := isOpen_Ioo.inter (isOpen_Iio.preimage hc)
  obtain ⟨q,hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let int := fun n => Ioo ((q n).1 : ℝ) ((q n).2 : ℝ)
  let V := fun n => if int n ⊆ Pos ∨ int n ⊆ Neg then int n else ∅
  have hVm : ∀ n, MeasurableSet (V n) := by
    intro n; dsimp [V]; split_ifs <;> simp [int]
  have hVR : ∀ n, V n ⊆ R := by
    intro n
    dsimp [V]
    split_ifs with h
    · intro t ht
      rcases h with h | h
      · exact ⟨(h ht).1,ne_of_gt (h ht).2⟩
      · exact ⟨(h ht).1,ne_of_lt (h ht).2⟩
    · exact empty_subset _
  have hcover : R ⊆ ⋃ n, V n := by
    intro t ht
    have h : t ∈ Pos ∨ t ∈ Neg := by
      rcases lt_or_gt_of_ne ht.2 with h | h
      · exact Or.inr ⟨ht.1,h⟩
      · exact Or.inl ⟨ht.1,h⟩
    have haux : ∀ S : Set ℝ, IsOpen S → t ∈ S →
      ∃ n, t ∈ int n ∧ int n ⊆ S := by
      intro S ho htS
      obtain ⟨a,b,hat,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds htS)
      obtain ⟨qa,hqa1,hqa2⟩ := exists_rat_btwn hat.1
      obtain ⟨qb,hqb1,hqb2⟩ := exists_rat_btwn hat.2
      obtain ⟨n,hn⟩ := hq (qa,qb)
      refine ⟨n,?_,?_⟩
      · simp only [int,hn]; exact ⟨hqa2,hqb1⟩
      · intro z hz; apply hab
        simp only [int,hn] at hz
        exact ⟨hqa1.trans hz.1,hz.2.trans hqb2⟩
    rcases h with h | h
    · obtain ⟨n,hn,hs⟩ := haux Pos hop h
      exact Set.mem_iUnion.mpr ⟨n, by simp [V,Or.inl hs,hn]⟩
    · obtain ⟨n,hn,hs⟩ := haux Neg hon h
      exact Set.mem_iUnion.mpr ⟨n, by simp [V,Or.inr hs,hn]⟩
  let U := disjointed V
  refine ⟨U,MeasurableSet.disjointed hVm, disjoint_disjointed V, ?_,?_⟩
  · rw [show U = disjointed V by rfl,iUnion_disjointed]
    exact Set.Subset.antisymm (Set.iUnion_subset hVR) hcover
  · intro n
    apply InjOn.mono (disjointed_subset V n)
    dsimp [V]
    split_ifs with h
    · rcases h with h | h
      · apply (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          hr.continuous.continuousOn
          (fun t ht => (h (interior_subset ht)).2)).injOn
      · apply (strictAntiOn_of_deriv_neg (convex_Ioo _ _)
          hr.continuous.continuousOn
          (fun t ht => (h (interior_subset ht)).2)).injOn
    · exact Set.injOn_empty _

theorem level_coarea_proof (r : ℝ → ℝ) {T : ℝ} (_hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (crossingWeight r T w) volume ∧
      (∫⁻ ρ, crossingWeight r T w ρ) =
        (∫⁻ t in Ioo 0 T, w t * ENNReal.ofReal |deriv r t|) := by
  classical
  obtain ⟨U,hUm,hUd,hUcover,hUinj⟩ := regular_crossing_partition r T hr
  let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
    Function.extend ((U n).domRestrict r) (fun t : U n => w t) (fun _ => 0)
  have hemb : ∀ n, MeasurableEmbedding ((U n).domRestrict r) :=
    fun n => hr.continuous.continuousOn.measurableEmbedding (hUm n) (hUinj n)
  have hg : ∀ n, Measurable (g n) := fun n =>
    (hemb n).measurable_extend (hw.comp measurable_subtypeVal) measurable_const
  have hEval : ∀ n t, t ∈ U n → g n (r t) = w t := by
    intro n t ht
    exact (hemb n).injective.extend_apply _ _ ⟨t,ht⟩
  have hzero : ∀ n ρ, ρ ∉ r '' U n → g n ρ = 0 := by
    intro n ρ hρ
    exact Function.extend_apply' _ _ _ (fun ⟨⟨t,ht⟩,he⟩ => hρ ⟨t,ht,he⟩)
  have heq : ∀ n ρ, g n ρ = ∑' t : ℝ,
      if t ∈ U n ∧ r t = ρ then w t else 0 := by
    intro n ρ
    by_cases hρ : ρ ∈ r '' U n
    · obtain ⟨t,ht,he⟩ := hρ
      rw [← he,hEval n t ht,tsum_eq_single t]
      · simp [ht]
      · intro t' hne
        by_cases h : t' ∈ U n ∧ r t' = r t
        · exact absurd (hUinj n h.1 ht h.2) hne
        · simp [h]
    · rw [hzero n ρ hρ]
      symm
      have hh : ∀ t : ℝ, (if t ∈ U n ∧ r t = ρ then w t else 0) = 0 := by
        intro t
        have h : ¬ (t ∈ U n ∧ r t = ρ) := fun h => hρ ⟨t,h.1,h.2⟩
        simp [h]
      simp [hh]
  have hsum : ∀ ρ, crossingWeight r T w ρ = ∑' n, g n ρ := by
    intro ρ
    simp_rw [heq]
    rw [tsum_comm]
    unfold crossingWeight
    apply tsum_congr
    intro t
    by_cases h : regularCrossing r T ρ t
    · have ht : t ∈ ⋃ n, U n := by
        rw [hUcover]
        exact ⟨h.1,h.2.2⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp ht
      rw [ite_eq_left h, tsum_eq_single n]
      · simp [hn,h.2.1]
      · intro n' hne
        have hh : t ∉ U n' := fun h' => Set.disjoint_left.mp (hUd hne) h' hn
        simp [hh]
    · rw [ite_eq_right h]
      symm
      have hzero : ∀ n : ℕ, (if t ∈ U n ∧ r t = ρ then w t else 0) = 0 := by
        intro n
        have hh : ¬ (t ∈ U n ∧ r t = ρ) := by
          intro ⟨ht,he⟩
          have hu : t ∈ ⋃ n, U n := Set.mem_iUnion.mpr ⟨n,ht⟩
          rw [hUcover] at hu
          exact h ⟨hu.1,he,hu.2⟩
        simp [hh]
      simp [hzero]
  have hfun : crossingWeight r T w = fun ρ => ∑' n, g n ρ := funext hsum
  rw [hfun]
  refine ⟨(Measurable.tsum hg).aemeasurable,?_⟩
  have hpart : ∀ n, ∫⁻ ρ, g n ρ = ∫⁻ t in U n, w t*ENNReal.ofReal |deriv r t| := by
    intro n
    have himg : MeasurableSet (r '' U n) :=
      (hUm n).image_of_continuousOn_injOn hr.continuous.continuousOn (hUinj n)
    have hi : (r '' U n).indicator (g n) = g n := by
      funext ρ
      by_cases h : ρ ∈ r '' U n
      · simp [h]
      · simp [h,hzero n ρ h]
    rw [← hi,lintegral_indicator himg,
      lintegral_image_eq_lintegral_abs_deriv_mul (hUm n)
        (fun t ht => ((hr.differentiable (by norm_num) t).hasDerivAt).hasDerivWithinAt)
        (hUinj n)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hUm n)] with t ht
    rw [hEval n t ht,mul_comm]
  rw [lintegral_tsum (fun n => (hg n).aemeasurable)]
  simp_rw [hpart]
  rw [← lintegral_iUnion hUm hUd, hUcover]
  have hset : {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0} =
    Ioo 0 T ∩ {t | deriv r t ≠ 0} := rfl
  have hm : MeasurableSet {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0} := by
    rw [hset]
    exact measurableSet_Ioo.inter (measurableSet_eq_fun (hr.continuous_deriv (by norm_num)).measurable measurable_const).compl
  rw [← lintegral_indicator hm,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo 0 T
  · rw [Set.indicator_of_mem ht]
    by_cases h : deriv r t = 0
    · simp [h]
    · rw [Set.indicator_of_mem (show t ∈ {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0} from ⟨ht,h⟩)]
  · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem (show t ∉ {t | t ∈ Ioo 0 T ∧ deriv r t ≠ 0} from fun h => ht h.1)]

/-- Endpoint construction from a prescribed interior witness. The default singleton
makes the infimum/supremum defined even when the witness is not below the level. -/
noncomputable def leftExcursionEnd (r : ℝ → ℝ) (q ρ : ℝ) : ℝ :=
  sInf ({q} ∪ {a | a ∈ Icc 0 q ∧ ∀ x ∈ Icc a q, r x < ρ})

noncomputable def rightExcursionEnd (r : ℝ → ℝ) (T q ρ : ℝ) : ℝ :=
  sSup ({q} ∪ {b | b ∈ Icc q T ∧ ∀ x ∈ Icc q b, r x < ρ})

theorem leftExcursionEnd_measurable (r : ℝ → ℝ) (q : ℝ) :
    Measurable (leftExcursionEnd r q) := by
  apply Antitone.measurable
  intro ρ ρ' h
  apply csInf_le_csInf
  · exact ⟨min q 0,fun a ha => by
      rcases ha with h | h
      · exact h.symm ▸ min_le_left _ _
      · exact (min_le_right _ _).trans h.1.1⟩
  · exact ⟨q,Or.inl rfl⟩
  · intro a ha
    rcases ha with h | h'
    · exact Or.inl h
    · exact Or.inr ⟨h'.1,fun x hx => (h'.2 x hx).trans_le h⟩

theorem rightExcursionEnd_measurable (r : ℝ → ℝ) (T q : ℝ) :
    Measurable (rightExcursionEnd r T q) := by
  apply Monotone.measurable
  intro ρ ρ' h
  apply csSup_le_csSup
  · exact ⟨max q T,fun a ha => by
      rcases ha with h | h
      · exact h.symm ▸ le_max_left _ _
      · exact h.1.2.trans (le_max_right _ _)⟩
  · exact ⟨q,Or.inl rfl⟩
  · intro a ha
    rcases ha with h | h'
    · exact Or.inl h
    · exact Or.inr ⟨h'.1,fun x hx => (h'.2 x hx).trans_le h⟩

theorem leftExcursionEnd_bounds (r : ℝ → ℝ) {q ρ : ℝ} (hq : 0 ≤ q) :
    0 ≤ leftExcursionEnd r q ρ ∧ leftExcursionEnd r q ρ ≤ q := by
  unfold leftExcursionEnd
  have hne : ({q} ∪ {a | a ∈ Icc 0 q ∧ ∀ x ∈ Icc a q, r x < ρ}).Nonempty :=
    ⟨q,Or.inl rfl⟩
  have hl : ∀ a ∈ ({q} ∪ {a | a ∈ Icc 0 q ∧ ∀ x ∈ Icc a q, r x < ρ}), 0 ≤ a := by
    intro a ha; rcases ha with h | h
    · exact h.symm ▸ hq
    · exact h.1.1
  exact ⟨le_csInf hne hl,csInf_le ⟨0,hl⟩ (Or.inl rfl)⟩

theorem rightExcursionEnd_bounds (r : ℝ → ℝ) {T q ρ : ℝ} (hq : q ≤ T) :
    q ≤ rightExcursionEnd r T q ρ ∧ rightExcursionEnd r T q ρ ≤ T := by
  unfold rightExcursionEnd
  have hne : ({q} ∪ {b | b ∈ Icc q T ∧ ∀ x ∈ Icc q b, r x < ρ}).Nonempty :=
    ⟨q,Or.inl rfl⟩
  have hu : ∀ b ∈ ({q} ∪ {b | b ∈ Icc q T ∧ ∀ x ∈ Icc q b, r x < ρ}), b ≤ T := by
    intro b hb; rcases hb with h | h
    · exact h.symm ▸ hq
    · exact h.1.2
  exact ⟨le_csSup ⟨T,hu⟩ (Or.inl rfl),csSup_le hne hu⟩

theorem leftExcursionEnd_below (r : ℝ → ℝ) {q ρ x : ℝ}
    (_hq : 0 ≤ q) (_h : r q < ρ) (hx : leftExcursionEnd r q ρ < x) (hxq : x ≤ q) :
    r x < ρ := by
  unfold leftExcursionEnd at hx
  obtain ⟨a,ha,hax⟩ := exists_lt_of_csInf_lt ⟨q,Or.inl rfl⟩ hx
  rcases ha with ha | ha
  · have : q < x := ha ▸ hax
    linarith
  · exact ha.2 x ⟨hax.le,hxq⟩

theorem rightExcursionEnd_below (r : ℝ → ℝ) {T q ρ x : ℝ}
    (_hq : q ≤ T) (_h : r q < ρ) (hqx : q ≤ x) (hx : x < rightExcursionEnd r T q ρ) :
    r x < ρ := by
  unfold rightExcursionEnd at hx
  obtain ⟨b,hb,hxb⟩ := exists_lt_of_lt_csSup ⟨q,Or.inl rfl⟩ hx
  rcases hb with hb | hb
  · have : x < q := hb ▸ hxb
    linarith
  · exact hb.2 x ⟨hqx,hxb.le⟩

theorem excursion_ends_recover (r : ℝ → ℝ) {T q ρ : ℝ} {e : ℝ × ℝ}
    (he : DeepExcursion r T ρ e) (hq : q ∈ Ioo e.1 e.2) :
    leftExcursionEnd r q ρ = e.1 ∧ rightExcursionEnd r T q ρ = e.2 := by
  rcases he with ⟨ha,hab,hb,haρ,hbρ,hbelow,_⟩
  constructor
  · unfold leftExcursionEnd
    have hl : ∀ a ∈ ({q} ∪ {a | a ∈ Icc 0 q ∧ ∀ x ∈ Icc a q, r x < ρ}), e.1 ≤ a := by
      intro a ha
      rcases ha with h|h
      · exact h.symm ▸ hq.1.le
      · by_contra! hlt
        have hh := h.2 e.1 ⟨hlt.le,hq.1.le⟩
        linarith
    let S := {q} ∪ {a | a ∈ Icc 0 q ∧ ∀ x ∈ Icc a q, r x < ρ}
    change sInf S = e.1
    have hqmem : q ∈ S := Or.inl rfl
    have hlow := le_csInf ⟨q,hqmem⟩ hl
    have heq : sInf S ≤ q := csInf_le ⟨e.1,hl⟩ hqmem
    refine le_antisymm ?_ hlow
    by_contra! h
    let a := (e.1+sInf S)/2
    have ha1 : e.1 < a := by change e.1 < (e.1+sInf S)/2; linarith
    have haq : a ≤ q := by change (e.1+sInf S)/2 ≤ q; linarith [hq.1]
    have haS : a ∈ S := by
      right
      exact ⟨⟨ha.trans ha1.le,haq⟩,fun x hx => hbelow x ⟨ha1.trans_le hx.1,hx.2.trans_lt hq.2⟩⟩
    have hle := csInf_le ⟨e.1,hl⟩ haS
    change sInf S ≤ (e.1+sInf S)/2 at hle
    linarith
  · unfold rightExcursionEnd
    have hu : ∀ b ∈ ({q} ∪ {b | b ∈ Icc q T ∧ ∀ x ∈ Icc q b, r x < ρ}), b ≤ e.2 := by
      intro b hb
      rcases hb with h|h
      · exact h.symm ▸ hq.2.le
      · by_contra! hlt
        have hh := h.2 e.2 ⟨hq.2.le,hlt.le⟩
        linarith
    let S := {q} ∪ {b | b ∈ Icc q T ∧ ∀ x ∈ Icc q b, r x < ρ}
    change sSup S = e.2
    have hqmem : q ∈ S := Or.inl rfl
    have hupper := csSup_le ⟨q,hqmem⟩ hu
    have heq : q ≤ sSup S := le_csSup ⟨e.2,hu⟩ hqmem
    refine le_antisymm hupper ?_
    by_contra! h
    let b := (e.2+sSup S)/2
    have hb2 : b < e.2 := by change (e.2+sSup S)/2 < e.2; linarith
    have hqb : q ≤ b := by change q ≤ (e.2+sSup S)/2; linarith [hq.2]
    have hbS : b ∈ S := by
      right
      exact ⟨⟨hqb,hb2.le.trans hb⟩,fun x hx => hbelow x ⟨hq.1.trans_le hx.1,hx.2.trans_lt hb2⟩⟩
    have hge := le_csSup ⟨e.2,hu⟩ hbS
    change (e.2+sSup S)/2 ≤ sSup S at hge
    linarith

/-- Enumerate deep complete excursions by their least rational witness below
half the level. Endpoints are monotone functions of the level, and the chosen
set of representatives is finite by the variation estimate. -/
theorem excursions_enumerable_proof (r : ℝ → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ,
      Measurable count ∧ (∀ n, Measurable (pairs n)) ∧
      ∀ ρ ∈ Icc (1/2:ℝ) 1,
      (∀ n < count ρ, DeepExcursion r T ρ (pairs n ρ)) ∧
      (∀ e, DeepExcursion r T ρ e → ∃ n < count ρ, pairs n ρ = e) ∧
      (∀ i j, i < count ρ → j < count ρ → pairs i ρ = pairs j ρ → i=j) := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  let pair := fun n ρ => (leftExcursionEnd r (q n) ρ,rightExcursionEnd r T (q n) ρ)
  have hpair : ∀ n, Measurable (pair n) := fun n =>
    (leftExcursionEnd_measurable r (q n)).prodMk (rightExcursionEnd_measurable r T (q n))
  let valid := fun n ρ => ρ ∈ Icc (1/2:ℝ) 1 ∧
    (q n : ℝ) ∈ Ioo 0 T ∧
    (pair n ρ).1 < (q n : ℝ) ∧ (q n : ℝ) < (pair n ρ).2 ∧
    r (q n) < ρ/2 ∧ r (pair n ρ).1 = ρ ∧ r (pair n ρ).2 = ρ
  have hvalidM : ∀ n, MeasurableSet {ρ | valid n ρ} := by
    intro n
    have h1 := (hpair n).fst
    have h2 := (hpair n).snd
    have h3 := hr.continuous.measurable.comp h1
    have h4 := hr.continuous.measurable.comp h2
    have hm0 : MeasurableSet {ρ : ℝ | (q n : ℝ) ∈ Ioo 0 T} := by
      by_cases h : (q n : ℝ) ∈ Ioo 0 T <;> simp [h]
    exact measurableSet_Icc.inter (hm0.inter
      ((measurableSet_lt h1 measurable_const).inter
        ((measurableSet_lt measurable_const h2).inter
          ((measurableSet_lt measurable_const (measurable_id.div_const 2)).inter
            ((measurableSet_eq_fun h3 measurable_id).inter (measurableSet_eq_fun h4 measurable_id))))))
  have hValidDeep : ∀ n ρ, valid n ρ → DeepExcursion r T ρ (pair n ρ) := by
    intro n ρ hv
    obtain ⟨hρ,hq0,ha,hb,hdeep,haρ,hbρ⟩ := hv
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    have hqbelow : r (q n) < ρ := by linarith
    have hleft := leftExcursionEnd_bounds r (ρ := ρ) hq0.1.le
    have hright := rightExcursionEnd_bounds r (ρ := ρ) hq0.2.le
    refine ⟨hleft.1,ha.trans hb,hright.2,haρ,hbρ,?_,⟨(q n : ℝ),⟨ha,hb⟩,hdeep⟩⟩
    intro s hs
    by_cases h : s ≤ (q n : ℝ)
    · exact leftExcursionEnd_below r hq0.1.le hqbelow hs.1 h
    · exact rightExcursionEnd_below r hq0.2.le hqbelow (le_of_lt (lt_of_not_ge h)) hs.2
  have hDeepValid : ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ e, DeepExcursion r T ρ e →
      ∃ n, valid n ρ ∧ pair n ρ = e := by
    intro ρ hρ e he
    obtain ⟨t,ht,hdeep⟩ := he.2.2.2.2.2.2
    have hop : IsOpen (Ioo e.1 e.2 ∩ r ⁻¹' Iio (ρ/2)) :=
      isOpen_Ioo.inter (isOpen_Iio.preimage hr.continuous)
    have htS : t ∈ Ioo e.1 e.2 ∩ r ⁻¹' Iio (ρ/2) := ⟨ht,hdeep⟩
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds htS)
    obtain ⟨q0,hq1,hq2⟩ := exists_rat_btwn (hab.1.trans hab.2)
    obtain ⟨n,hn⟩ := hq q0
    have hnS : (q n : ℝ) ∈ Ioo e.1 e.2 ∩ r ⁻¹' Iio (ρ/2) :=
      hsub (by simpa [hn] using (show (q0 : ℝ) ∈ Ioo a b from ⟨hq1,hq2⟩))
    have hends := excursion_ends_recover r he hnS.1
    have hp : pair n ρ = e := Prod.ext hends.1 hends.2
    refine ⟨n,?_ ,hp⟩
    change ρ ∈ Icc (1/2:ℝ) 1 ∧ (q n : ℝ) ∈ Ioo 0 T ∧
      (pair n ρ).1 < (q n : ℝ) ∧ (q n : ℝ) < (pair n ρ).2 ∧
      r (q n) < ρ/2 ∧ r (pair n ρ).1 = ρ ∧ r (pair n ρ).2 = ρ
    rw [hp]
    exact ⟨hρ,⟨he.1.trans_lt hnS.1.1,hnS.1.2.trans_le he.2.2.1⟩,
      hnS.1.1,hnS.1.2,hnS.2,he.2.2.2.1,he.2.2.2.2.1⟩
  let rep := fun n ρ => valid n ρ ∧ ∀ m < n, ¬(valid m ρ ∧ pair m ρ = pair n ρ)
  have hrepM : ∀ n, MeasurableSet {ρ | rep n ρ} := by
    intro n
    have heq : {ρ | rep n ρ} = {ρ | valid n ρ} ∩
        ⋂ m : ℕ, {ρ | m < n → ¬(valid m ρ ∧ pair m ρ = pair n ρ)} := by
      ext ρ; simp [rep]
    rw [heq]
    refine (hvalidM n).inter (MeasurableSet.iInter fun m => ?_)
    by_cases h : m < n
    · simp only [h,true_implies]
      exact ((hvalidM m).inter (measurableSet_eq_fun (hpair m) (hpair n))).compl
    · simp [h]
  have hrep_inj : ∀ ρ, Set.InjOn (fun n => pair n ρ) {n | rep n ρ} := by
    intro ρ m hm n hn he
    rcases lt_trichotomy m n with h|h|h
    · exact absurd ⟨hm.1,he⟩ (hn.2 m h)
    · exact h
    · exact absurd ⟨hn.1,he.symm⟩ (hm.2 n h)
  have hrep_complete : ∀ ρ ∈ Icc (1/2:ℝ) 1, ∀ e, DeepExcursion r T ρ e →
      ∃ n, rep n ρ ∧ pair n ρ = e := by
    intro ρ hρ e he
    have h := hDeepValid ρ hρ e he
    let n := Nat.find h
    have hn : valid n ρ ∧ pair n ρ = e := Nat.find_spec h
    refine ⟨n,⟨hn.1,?_⟩,hn.2⟩
    intro m hm hm'
    exact Nat.find_min h hm ⟨hm'.1,hm'.2.trans hn.2⟩
  have hfin : ∀ ρ, Set.Finite {n | rep n ρ} := by
    intro ρ
    by_cases hρ : ρ ∈ Icc (1/2:ℝ) 1
    · obtain ⟨es,hes,_,_⟩ := deepExcursion_finite_proof r hT
        (show 0 < ρ by linarith [hρ.1]) hM hr hbound
      exact Set.Finite.of_injOn
        (show Set.MapsTo (fun n => pair n ρ) {n | rep n ρ} (↑es : Set (ℝ × ℝ))
          from fun n hn => hes _ |>.mpr (hValidDeep n ρ hn.1))
        (hrep_inj ρ) es.finite_toSet
    · have heq : {n | rep n ρ} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro n hn
        exact hρ hn.1.1
      rw [heq]; exact Set.finite_empty
  let reps := fun ρ => (hfin ρ).toFinset
  have hreps : ∀ ρ n, n ∈ reps ρ ↔ rep n ρ := fun ρ n => (hfin ρ).mem_toFinset
  have hrepsM : Measurable reps := by
    rw [measurable_finset_iff]
    intro n
    apply measurableSet_setOfPred.mp
    have heq : {ρ | n ∈ reps ρ} = {ρ | rep n ρ} := by ext ρ; exact hreps ρ n
    rw [heq]
    exact hrepM n
  let count := fun ρ => (reps ρ).card
  have hcount : Measurable count := (measurable_of_countable Finset.card).comp hrepsM
  let idx := fun n (s : Finset ℕ) => if h : n < s.card then s.orderEmbOfFin rfl ⟨n,h⟩ else 0
  let pairs := fun n ρ => pair (idx n (reps ρ)) ρ
  have hidx : ∀ n, Measurable (fun ρ => idx n (reps ρ)) :=
    fun n => (measurable_of_countable (idx n)).comp hrepsM
  have hpairs : ∀ n, Measurable (pairs n) := by
    intro n S hS
    have heq : pairs n ⁻¹' S = ⋃ j : ℕ,
        {ρ | idx n (reps ρ) = j} ∩ (pair j ⁻¹' S) := by
      ext ρ
      constructor
      · intro h
        exact Set.mem_iUnion.mpr ⟨idx n (reps ρ),rfl,h⟩
      · intro h
        obtain ⟨j,hj,hmem⟩ := Set.mem_iUnion.mp h
        change idx n (reps ρ) = j at hj
        change pair (idx n (reps ρ)) ρ ∈ S
        rwa [hj]
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun (hidx n) measurable_const).inter (hpair j hS)
  refine ⟨count,pairs,hcount,hpairs,?_⟩
  intro ρ hρ
  have hmem : ∀ n < count ρ, rep (idx n (reps ρ)) ρ := by
    intro n hn
    apply (hreps ρ _).mp
    have hn' : n < (reps ρ).card := hn
    simp only [idx,dite_eq_left hn']
    exact Finset.orderEmbOfFin_mem _ _ _
  refine ⟨fun n hn => hValidDeep _ _ (hmem n hn).1,?_,?_⟩
  · intro e he
    obtain ⟨j,hj,heq⟩ := hrep_complete ρ hρ e he
    have hjm := (hreps ρ j).mpr hj
    have hrange : j ∈ Set.range ((reps ρ).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hjm
    obtain ⟨i,hi⟩ := hrange
    refine ⟨i.val,i.isLt,?_⟩
    dsimp [pairs,idx]
    rw [ite_eq_left i.isLt,hi]
    exact heq
  · intro i j hi hj he
    have he' : idx i (reps ρ) = idx j (reps ρ) :=
      hrep_inj ρ (hmem i hi) (hmem j hj) he
    have hi' : i < (reps ρ).card := hi
    have hj' : j < (reps ρ).card := hj
    simp only [idx,dite_eq_left hi',dite_eq_left hj'] at he'
    exact congrArg Fin.val (((reps ρ).orderEmbOfFin rfl).injective he')

/-- Each completed exit at a regular level is a unique crossing, outside the
single endpoint level and the null set of critical values. -/
theorem deep_exits_increment_proof (r : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ × ℝ → ℝ≥0∞)
    (_hwm : Measurable (Function.uncurry w)) (B : ℝ) (_hB : 0 ≤ B)
    (hwb : ∀ ρ e, w ρ e ≤ ENNReal.ofReal B) :
    (∫⁻ ρ in Icc (1/2:ℝ) 1,
      ∑' e : ℝ × ℝ, if DeepExcursion r t ρ e ∧ s < e.2 then w ρ e else 0) ≤
      ENNReal.ofReal B * (∫⁻ u in Ioc s t, ENNReal.ofReal |deriv r u|) := by
  classical
  let Q := fun ρ => {e : ℝ × ℝ | DeepExcursion r t ρ e ∧ s < e.2}
  let w0 : ℝ → ℝ≥0∞ := (Ioc s t).indicator (fun _ => 1)
  have hw0 : Measurable w0 := measurable_const.indicator measurableSet_Ioc
  let R := r '' {u | u ∈ Icc 0 t ∧ deriv r u = 0}
  have hnull : volume (R ∪ {r t}) = 0 := by
    apply le_antisymm _ bot_le
    have hR : volume R = 0 := criticalValues_null_proof r t hr
    calc volume (R ∪ {r t}) ≤ volume R + volume {r t} := measure_union_le _ _
      _ = 0 := by rw [hR,measure_singleton,add_zero]
  have hae : ∀ᵐ ρ ∂(volume : Measure ℝ), ρ ∉ R ∪ {r t} := by
    rw [ae_iff]
    have heq : {ρ | ¬ (ρ ∉ R ∪ {r t})} = R ∪ {r t} := by
      ext ρ; simp only [Set.mem_ofPred_eq,not_not]
    rw [heq]; exact hnull
  have hpt : ∀ ρ ∉ R ∪ {r t}, (∑' e : ℝ × ℝ, if e ∈ Q ρ then w ρ e else 0) ≤
      ENNReal.ofReal B * crossingWeight r t w0 ρ := by
    intro ρ hρ
    have hinj : Injective (fun e : Q ρ => e.val.2) := by
      intro e e' he
      change e.val.2 = e'.val.2 at he
      apply Subtype.ext
      by_contra! hne
      have hd := deep_excursion_disjoint e.property.1 e'.property.1 hne
      have hmax : max e.val.1 e'.val.1 < e.val.2 :=
        max_lt e.property.1.2.1 (by rw [he]; exact e'.property.1.2.1)
      let u := (max e.val.1 e'.val.1+e.val.2)/2
      have hu1 : e.val.1 < u := by dsimp [u]; linarith [le_max_left e.val.1 e'.val.1]
      have hu2 : e'.val.1 < u := by dsimp [u]; linarith [le_max_right e.val.1 e'.val.1]
      have hu3 : u < e.val.2 := by dsimp [u]; linarith
      exact Set.disjoint_left.mp hd ⟨hu1,hu3⟩ ⟨hu2,by rwa [← he]⟩
    let H := fun u : ℝ => if regularCrossing r t ρ u then w0 u else 0
    have hH : ∀ e : Q ρ, H e.val.2 = 1 := by
      intro e
      have he := e.property.1
      have hst' : s < e.val.2 := e.property.2
      have hlt : e.val.2 < t := by
        refine lt_of_le_of_ne he.2.2.1 ?_
        intro h; exact hρ (Or.inr (show ρ = r t from he.2.2.2.2.1.symm.trans (congrArg r h)))
      have hreg : deriv r e.val.2 ≠ 0 := by
        intro h
        exact hρ (Or.inl ⟨e.val.2,⟨⟨hs.trans hst'.le,hlt.le⟩,h⟩,he.2.2.2.2.1⟩)
      have Hc : regularCrossing r t ρ e.val.2 :=
        ⟨⟨hs.trans_lt hst',hlt⟩,he.2.2.2.2.1,hreg⟩
      simp [H,Hc,w0,Set.indicator_of_mem (show e.val.2 ∈ Ioc s t from ⟨hst',hlt.le⟩)]
    calc (∑' e : ℝ × ℝ, if e ∈ Q ρ then w ρ e else 0) =
        ∑' e : Q ρ, w ρ e.val := by
          rw [tsum_subtype]
          apply tsum_congr
          intro e
          by_cases h : e ∈ Q ρ <;> simp [Set.indicator,h]
      _ ≤ ∑' e : Q ρ, ENNReal.ofReal B * H e.val.2 :=
        tsum_le_tsum (fun e => by rw [hH,mul_one]; exact hwb ρ e)
      _ ≤ ∑' u : ℝ, ENNReal.ofReal B * H u :=
        tsum_comp_le_tsum_of_injective hinj (fun u => ENNReal.ofReal B * H u)
      _ = ENNReal.ofReal B * crossingWeight r t w0 ρ := by
        rw [ENNReal.tsum_mul_left]; rfl
  have hae' : ∀ᵐ ρ ∂(volume.restrict (Icc (1/2:ℝ) 1)), ρ ∉ R ∪ {r t} :=
    ae_mono Measure.restrict_le_self hae
  have hcore := level_coarea_proof r (hs.trans hst) hr w0 hw0
  calc (∫⁻ ρ in Icc (1/2:ℝ) 1,
      ∑' e : ℝ × ℝ, if DeepExcursion r t ρ e ∧ s < e.2 then w ρ e else 0) ≤
      ∫⁻ ρ in Icc (1/2:ℝ) 1, ENNReal.ofReal B * crossingWeight r t w0 ρ :=
      lintegral_mono_ae (hae'.mono hpt)
    _ ≤ ∫⁻ ρ, ENNReal.ofReal B * crossingWeight r t w0 ρ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal B * (∫⁻ u in Ioo 0 t, w0 u * ENNReal.ofReal |deriv r u|) := by
      rw [lintegral_const_mul'' _ hcore.1,hcore.2]
    _ ≤ _ := by
      have heq : (fun u => w0 u * ENNReal.ofReal |deriv r u|) =
            (Ioc s t).indicator (fun u => ENNReal.ofReal |deriv r u|) := by
        funext u
        by_cases h : u ∈ Ioc s t <;> simp [w0,h]
      have hle : (∫⁻ u in Ioo 0 t, w0 u * ENNReal.ofReal |deriv r u|) ≤
          ∫⁻ u, w0 u * ENNReal.ofReal |deriv r u| :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      have heq2 : (∫⁻ u, w0 u * ENNReal.ofReal |deriv r u|) =
          ∫⁻ u in Ioc s t, ENNReal.ofReal |deriv r u| := by
        rw [heq,lintegral_indicator measurableSet_Ioc]
      exact mul_le_mul_right (hle.trans_eq heq2) _

theorem regular_crossing_local (r : ℝ → ℝ) (hr : ContDiff ℝ 1 r) (x : ℝ)
    (hx : deriv r x ≠ 0) :
    ∃ a b, a < x ∧ x < b ∧
      ((0 < deriv r x ∧ StrictMonoOn r (Ioo a b)) ∨
        (deriv r x < 0 ∧ StrictAntiOn r (Ioo a b))) := by
  have hc := hr.continuous_deriv (by norm_num)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hop : IsOpen ((deriv r) ⁻¹' Iio 0) := isOpen_Iio.preimage hc
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds hneg)
    exact ⟨a,b,hab.1,hab.2,Or.inr ⟨hneg,strictAntiOn_of_deriv_neg (convex_Ioo a b)
      hr.continuous.continuousOn (fun t ht => hsub (interior_subset ht))⟩⟩
  · have hop : IsOpen ((deriv r) ⁻¹' Ioi 0) := isOpen_Ioi.preimage hc
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hop.mem_nhds hpos)
    exact ⟨a,b,hab.1,hab.2,Or.inl ⟨hpos,strictMonoOn_of_deriv_pos (convex_Ioo a b)
      hr.continuous.continuousOn (fun t ht => hsub (interior_subset ht))⟩⟩

theorem regular_crossings_finite (r : ℝ → ℝ) {T ρ : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ r '' {u | u ∈ Icc 0 T ∧ deriv r u = 0})
    (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) :
    {u | regularCrossing r T ρ u}.Finite := by
  let S := Icc (0:ℝ) T ∩ r ⁻¹' {ρ}
  have hS : {u | regularCrossing r T ρ u} = S := by
    ext u
    constructor
    · intro h
      exact ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1⟩
    · intro h
      have he : r u = ρ := h.2
      have hn : deriv r u ≠ 0 := fun hh => hreg ⟨u,⟨h.1,hh⟩,he⟩
      exact ⟨⟨lt_of_le_of_ne h.1.1 (fun h => h0 (h ▸ he)),
        lt_of_le_of_ne h.1.2 (fun h => hTρ (h ▸ he))⟩,he,hn⟩
  rw [hS]
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hr.continuous)
  apply hc.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hne : deriv r x ≠ 0 := fun h => hreg ⟨x,⟨hx.1,h⟩,hx.2⟩
  obtain ⟨a,b,ha,hb,hm⟩ := regular_crossing_local r hr x hne
  have hinj : InjOn r (Ioo a b) := hm.elim (fun h => h.2.injOn) (fun h => h.2.injOn)
  refine ⟨Ioo a b,isOpen_Ioo,?_⟩
  ext y
  constructor
  · intro hy
    exact hinj hy.1 ⟨ha,hb⟩ (hy.2.2.trans hx.2.symm)
  · intro hy
    have he : y=x := hy
    subst y
    exact ⟨⟨ha,hb⟩,hx⟩

theorem complete_excursion_endpoint_signs (r : ℝ → ℝ) {T ρ : ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ r '' {u | u ∈ Icc 0 T ∧ deriv r u = 0})
    (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) {e : ℝ × ℝ}
    (he : CompleteExcursion r T ρ e) :
    regularCrossing r T ρ e.1 ∧ regularCrossing r T ρ e.2 ∧
      deriv r e.1 < 0 ∧ 0 < deriv r e.2 := by
  rcases he with ⟨ha,hab,hb,haρ,hbρ,hbelow⟩
  have hna : deriv r e.1 ≠ 0 := fun h => hreg ⟨e.1,⟨⟨ha,hab.le.trans hb⟩,h⟩,haρ⟩
  have hnb : deriv r e.2 ≠ 0 := fun h => hreg ⟨e.2,⟨⟨ha.trans hab.le,hb⟩,h⟩,hbρ⟩
  have hapos : 0 < e.1 := lt_of_le_of_ne ha (fun h => h0 (h ▸ haρ))
  have hbpos : e.2 < T := lt_of_le_of_ne hb (fun h => hTρ (h ▸ hbρ))
  refine ⟨⟨⟨hapos,hab.trans hbpos⟩,haρ,hna⟩,
    ⟨⟨hapos.trans hab,hbpos⟩,hbρ,hnb⟩,?_,?_⟩
  · obtain ⟨a,b,hl,hu,hm⟩ := regular_crossing_local r hr e.1 hna
    rcases hm with h | h
    · obtain ⟨u,hu₁,hu₂⟩ := exists_between (lt_min hab hu)
      have hbelow' := hbelow u ⟨hu₁,hu₂.trans_le (min_le_left _ _)⟩
      have hmono := h.2 (show e.1 ∈ Ioo a b from ⟨hl,hu⟩)
        (show u ∈ Ioo a b from ⟨hl.trans hu₁,hu₂.trans_le (min_le_right _ _)⟩) hu₁
      linarith
    · exact h.1
  · obtain ⟨a,b,hl,hu,hm⟩ := regular_crossing_local r hr e.2 hnb
    rcases hm with h | h
    · exact h.1
    · obtain ⟨u,hu₁,hu₂⟩ := exists_between (max_lt hab hl)
      have hbelow' := hbelow u ⟨(le_max_left _ _).trans_lt hu₁,hu₂⟩
      have hmono := h.2 (show u ∈ Ioo a b from ⟨(le_max_right _ _).trans_lt hu₁,hu₂.trans hu⟩)
        (show e.2 ∈ Ioo a b from ⟨hl,hu⟩) hu₂
      linarith

/-- In a level-free open interval, continuity and one point below the level
force the entire interval to be below the level. -/
theorem below_of_no_level (r : ℝ → ℝ) (hc : Continuous r) {a b ρ : ℝ}
    (hno : ∀ u ∈ Ioo a b, r u ≠ ρ) (hex : ∃ u ∈ Ioo a b, r u < ρ) :
    ∀ u ∈ Ioo a b, r u < ρ := by
  obtain ⟨v,hv,hvr⟩ := hex
  intro u hu
  by_contra! h
  have hne := hno u hu
  have hgt : ρ < r u := lt_of_le_of_ne h hne.symm
  by_cases huv : u ≤ v
  · obtain ⟨z,hz,hzρ⟩ := intermediate_value_Icc' huv hc.continuousOn ⟨hvr.le,hgt.le⟩
    exact hno z ⟨hu.1.trans_le hz.1,hz.2.trans_lt hv.2⟩ hzρ
  · obtain ⟨z,hz,hzρ⟩ := intermediate_value_Icc (le_of_not_ge huv) hc.continuousOn ⟨hvr.le,hgt.le⟩
    exact hno z ⟨hv.1.trans_le hz.1,hz.2.trans_lt hu.2⟩ hzρ

theorem crossing_pairs_proof (r : ℝ → ℝ) {T ρ : ℝ} (_hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ r '' {u | u ∈ Icc 0 T ∧ deriv r u = 0})
    (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) :
    ∃ crossings : Finset ℝ, ∃ passages : Finset (ℝ × ℝ), ∃ unmatched : Finset ℝ,
      (∀ t, t ∈ crossings ↔ regularCrossing r T ρ t) ∧
      (∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e) ∧
      (∀ e ∈ passages, e.1 ∈ crossings ∧ e.2 ∈ crossings ∧
        deriv r e.1 < 0 ∧ 0 < deriv r e.2) ∧
      unmatched ⊆ crossings ∧ unmatched.card ≤ 2 ∧
      (∀ t ∈ crossings, t ∈ unmatched ↔
        ∀ e ∈ passages, t ≠ e.1 ∧ t ≠ e.2) := by
  classical
  let hf := regular_crossings_finite r hr hreg h0 hTρ
  let crossings := hf.toFinset
  have hcross : ∀ u, u ∈ crossings ↔ regularCrossing r T ρ u :=
    fun u => hf.mem_toFinset
  let passages := (crossings ×ˢ crossings).filter fun e => CompleteExcursion r T ρ e
  have hpass : ∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e := by
    intro e
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro h
      have hh := complete_excursion_endpoint_signs r hr hreg h0 hTρ h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hcross _).mpr hh.1,
        (hcross _).mpr hh.2.1⟩,h⟩
  let unmatched := crossings.filter fun u => ∀ e ∈ passages, u ≠ e.1 ∧ u ≠ e.2
  have hunm : ∀ u ∈ crossings, u ∈ unmatched ↔
      ∀ e ∈ passages, u ≠ e.1 ∧ u ≠ e.2 := by
    intro u hu; simp [unmatched,hu]
  have hno (s t : ℝ) (hs : s ∈ crossings) (ht : t ∈ crossings) (hst : s < t)
      (h : ∀ u ∈ Ioo s t, u ∉ crossings) : ∀ u ∈ Ioo s t, r u ≠ ρ := by
    intro u hu heq
    have hsu := (hcross s).mp hs
    have htu := (hcross t).mp ht
    have hI : u ∈ Ioo 0 T := ⟨hsu.1.1.trans hu.1,hu.2.trans htu.1.2⟩
    have hne : deriv r u ≠ 0 := fun h => hreg ⟨u,⟨⟨hI.1.le,hI.2.le⟩,h⟩,heq⟩
    exact h u hu ((hcross u).mpr ⟨hI,heq,hne⟩)
  have hnext : ∀ u ∈ crossings, deriv r u < 0 → (∃ v ∈ crossings, u < v) →
      ∃ e ∈ passages, u = e.1 := by
    intro u hu hneg h
    let S := crossings.filter fun v => u < v
    have hS : S.Nonempty := by
      obtain ⟨v,hv,huv⟩ := h
      exact ⟨v,Finset.mem_filter.mpr ⟨hv,huv⟩⟩
    let v := S.min' hS
    have hvS : v ∈ S := Finset.min'_mem S hS
    obtain ⟨hv,huv⟩ := Finset.mem_filter.mp hvS
    have huf := (hcross u).mp hu
    have hvf := (hcross v).mp hv
    have hn : ∀ x ∈ Ioo u v, x ∉ crossings := by
      intro x hx hxC
      have hh : x ∈ S := Finset.mem_filter.mpr ⟨hxC,hx.1⟩
      exact (not_lt_of_ge (S.min'_le x hh)) hx.2
    obtain ⟨a,b,ha,hb,hm⟩ := regular_crossing_local r hr u hneg.ne
    have hanti : StrictAntiOn r (Ioo a b) := hm.elim
      (fun h => False.elim (by linarith [h.1])) (fun h => h.2)
    obtain ⟨x,hx1,hx2⟩ := exists_between (lt_min huv hb)
    have hbelow : r x < ρ := by
      have hh := hanti (show u ∈ Ioo a b from ⟨ha,hb⟩)
        (show x ∈ Ioo a b from ⟨ha.trans hx1,hx2.trans_le (min_le_right _ _)⟩) hx1
      linarith [huf.2.1]
    have he : CompleteExcursion r T ρ (u,v) :=
      ⟨huf.1.1.le,huv,hvf.1.2.le,huf.2.1,hvf.2.1,
        below_of_no_level r hr.continuous (hno u v hu hv huv hn)
          ⟨x,⟨hx1,hx2.trans_le (min_le_left _ _)⟩,hbelow⟩⟩
    exact ⟨(u,v),(hpass _).mpr he,rfl⟩
  have hprev : ∀ u ∈ crossings, 0 < deriv r u → (∃ v ∈ crossings, v < u) →
      ∃ e ∈ passages, u = e.2 := by
    intro u hu hpos h
    let S := crossings.filter fun v => v < u
    have hS : S.Nonempty := by
      obtain ⟨v,hv,hvu⟩ := h
      exact ⟨v,Finset.mem_filter.mpr ⟨hv,hvu⟩⟩
    let v := S.max' hS
    have hvS : v ∈ S := Finset.max'_mem S hS
    obtain ⟨hv,hvu⟩ := Finset.mem_filter.mp hvS
    have huf := (hcross u).mp hu
    have hvf := (hcross v).mp hv
    have hn : ∀ x ∈ Ioo v u, x ∉ crossings := by
      intro x hx hxC
      have hh : x ∈ S := Finset.mem_filter.mpr ⟨hxC,hx.2⟩
      exact (not_lt_of_ge (S.le_max' x hh)) hx.1
    obtain ⟨a,b,ha,hb,hm⟩ := regular_crossing_local r hr u hpos.ne'
    have hmono : StrictMonoOn r (Ioo a b) := hm.elim (fun h => h.2)
      (fun h => False.elim (by linarith [h.1]))
    obtain ⟨x,hx1,hx2⟩ := exists_between (max_lt hvu ha)
    have hbelow : r x < ρ := by
      have hh := hmono (show x ∈ Ioo a b from ⟨(le_max_right _ _).trans_lt hx1,hx2.trans hb⟩)
        (show u ∈ Ioo a b from ⟨ha,hb⟩) hx2
      linarith [huf.2.1]
    have he : CompleteExcursion r T ρ (v,u) :=
      ⟨hvf.1.1.le,hvu,huf.1.2.le,hvf.2.1,huf.2.1,
        below_of_no_level r hr.continuous (hno v u hv hu hvu hn)
          ⟨x,⟨(le_max_left _ _).trans_lt hx1,hx2⟩,hbelow⟩⟩
    exact ⟨(v,u),(hpass _).mpr he,rfl⟩
  have hmax : ∀ u ∈ unmatched, deriv r u < 0 → ∀ v ∈ crossings, v ≤ u := by
    intro u hu hneg v hv
    have hh := Finset.mem_filter.mp hu
    by_contra! hlt
    obtain ⟨e,he,heq⟩ := hnext u hh.1 hneg ⟨v,hv,hlt⟩
    exact (hh.2 e he).1 heq
  have hmin : ∀ u ∈ unmatched, 0 < deriv r u → ∀ v ∈ crossings, u ≤ v := by
    intro u hu hpos v hv
    have hh := Finset.mem_filter.mp hu
    by_contra! hlt
    obtain ⟨e,he,heq⟩ := hprev u hh.1 hpos ⟨v,hv,hlt⟩
    exact (hh.2 e he).2 heq
  have hinj : Set.InjOn (fun u => decide (0 < deriv r u)) (↑unmatched : Set ℝ) := by
    intro x hx y hy he
    have hxC := (Finset.mem_filter.mp hx).1
    have hyC := (Finset.mem_filter.mp hy).1
    rcases lt_or_gt_of_ne ((hcross x).mp hxC).2.2 with hxneg|hxpos
    · rcases lt_or_gt_of_ne ((hcross y).mp hyC).2.2 with hyneg|hypos
      · exact le_antisymm (hmax y hy hyneg x hxC) (hmax x hx hxneg y hyC)
      · simp [not_lt_of_ge hxneg.le,hypos] at he
    · rcases lt_or_gt_of_ne ((hcross y).mp hyC).2.2 with hyneg|hypos
      · simp [hxpos,not_lt_of_ge hyneg.le] at he
      · exact le_antisymm (hmin x hx hxpos y hyC) (hmin y hy hypos x hxC)
  have hcard : unmatched.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  refine ⟨crossings,passages,unmatched,hcross,hpass,?_,Finset.filter_subset _ _,hcard,hunm⟩
  intro e he
  have hh := complete_excursion_endpoint_signs r hr hreg h0 hTρ ((hpass _).mp he)
  exact ⟨(hcross _).mpr hh.1,(hcross _).mpr hh.2.1,hh.2.2⟩

end RepulsiveChaos
