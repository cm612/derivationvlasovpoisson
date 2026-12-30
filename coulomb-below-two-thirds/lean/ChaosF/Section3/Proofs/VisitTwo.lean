module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.SamplingDefs
public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.VisitOne

/-! # Part F, Section 3: the two-visit bound and the proof of `visit_probability`

Pair bounds for two marks at two times (two-time decorrelation, and the fibre bounds for a
close pair of times), the covering sums, and the assembly of the final theorem.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open ChaosF S3

/-- The data restricted to the half padding. -/
lemma vp_rep_half (T pad Cf cf : ℝ) (hpad : 0 < pad) (f : ℝ → Phase → ℝ)
    (hf : BaseData T pad Cf cf f) : BaseData T (pad / 2) Cf cf f := by
  have hR := hf
  have hsub : paddedWindow T (pad / 2) ⊆ paddedWindow T pad := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact
    { T_pos := hR.T_pos
      pad_pos := by linarith
      C_pos := hR.C_pos
      c_pos := hR.c_pos
      smooth := hR.smooth.mono (prod_mono hsub subset_rfl)
      positive := fun t ht z => hR.positive t (hsub ht) z
      probability := fun t ht => hR.probability t (hsub ht)
      equation := fun t ht z => hR.equation t (hsub ht) z
      density_derivatives := fun t ht z j hj => hR.density_derivatives t (hsub ht) z j hj
      field_derivatives := fun t ht z j hj => hR.field_derivatives t (hsub ht) z j hj
      score_derivatives := fun t ht z j h1 hj => hR.score_derivatives t (hsub ht) z j h1 hj
      smooth4 := hR.smooth4.mono (prod_mono hsub subset_rfl) }

/-- The reference flow restricted to the half padding. -/
lemma vp_flow_half (T pad : ℝ) (hpad : 0 < pad) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) :
    ReferenceFlow T (pad / 2) f φ := by
  have hsub : paddedWindow T (pad / 2) ⊆ paddedWindow T pad := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact
    { self := fun t ht z => hφ.self t (hsub ht) z
      deriv := fun t ht s hs z => hφ.deriv t (hsub ht) s (hsub hs) z
      comp := fun r hr s hs t ht z => hφ.comp r (hsub hr) s (hsub hs) t (hsub ht) z
      joint_continuous := hφ.joint_continuous.mono (prod_mono hsub (prod_mono hsub subset_rfl)) }

/-- The two-time decorrelation bound, with the constants of `two_time_mass` on the half padding. -/
lemma vp_tm_const (T pad Cf cf : ℝ) (hpad : 0 < pad) (hT : 0 < T) :
    ∃ B0 u0 : ℝ, 0 < B0 ∧ 0 < u0 ∧ ∀ (f : ℝ → Phase → ℝ), BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2), 0 < s - t → s - t ≤ u0 →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1 - z'.1‖ ≤ y ∧ ‖(φ s t z).1 - (φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B0 * (y ^ 3 * r ^ 3 / (s - t) ^ 3)) := by
  obtain ⟨B0, u0, hB0, hu0, hTM⟩ := dns_two_time_mass T (pad / 2) Cf cf
  refine ⟨B0, u0, hB0, hu0, fun f hf φ hφ t ht s hs hst hsu z y r hy hr => ?_⟩
  have hR := vp_rep_half T pad Cf cf hpad f hf
  have hF := vp_flow_half T pad hpad f φ hφ
  have hsub : ∀ u ∈ paddedWindow T (pad / 2), u ∈ Ioo (-pad / 2) (T + pad / 2) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htr : ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2),
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) = CoulombCutoff.initialMeasure (f s) :=
    fun t ht s hs => (sp_flow_push T pad Cf cf f hf φ hφ hpad hT s
      (Ioo_subset_Icc_self (hsub s hs)) t (hsub t ht)).2
  have key := hTM f hR φ hF htr t ht s hs hst hsu z y r hy hr
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le

/-- Pairs of times and the transform of a pair of marks to the time of the first one. -/
lemma vp_pair_eq (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (a b : ℝ) (ha : t₀ + a ∈ paddedWindow T (pad / 2))
    (hb : t₀ + b ∈ paddedWindow T (pad / 2)) (A Bs : Set Phase) (hA : MeasurableSet A)
    (hB : MeasurableSet Bs) :
    markLaw f t₀ {z | ref φ t₀ a z ∈ A ∧ ref φ t₀ b z ∈ Bs} =
      CoulombCutoff.initialMeasure (f (t₀ + a)) (A ∩ (φ (t₀ + b) (t₀ + a)) ⁻¹' Bs) := by
  have hpw : t₀ + a ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hsb : t₀ + b ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hta : t₀ + a ∈ Ioo (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ht0p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hsubp : ∀ u ∈ paddedWindow T (pad / 2), u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hm : Measurable (φ (t₀ + b) (t₀ + a)) :=
    (sp_flow_push T pad Cf cf f hf φ hφ hpad hT (t₀ + b) hsb (t₀ + a) hta).1.measurable
  have hset : {z | ref φ t₀ a z ∈ A ∧ ref φ t₀ b z ∈ Bs} =
      (fun z => ref φ t₀ a z) ⁻¹' (A ∩ (φ (t₀ + b) (t₀ + a)) ⁻¹' Bs) := by
    ext z
    have hz := hφ.comp (t₀ + b) (hsubp _ hb) (t₀ + a) (hsubp _ ha) t₀ ht0p z
    simp only [mem_setOf_eq, mem_preimage, mem_inter_iff]
    unfold ref
    rw [hz]
  rw [hset, vp_ref_mass T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ a hpw _ (hA.inter (hB.preimage hm))]

/-- The pair bound for two position boxes at two times, both boxes measured at the earlier time. -/
lemma vp_pair_pos (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (B0 u0 : ℝ)
    (hTM : ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2), 0 < s - t → s - t ≤ u0 →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t) {z' | ‖z.1 - z'.1‖ ≤ y ∧ ‖(φ s t z).1 - (φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B0 * (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (a b : ℝ) (ha : t₀ + a ∈ paddedWindow T (pad / 2))
    (hb : t₀ + b ∈ paddedWindow T (pad / 2)) (hab : a < b) (hbu : b - a ≤ u0)
    (p p' : Pos) (r1 r2 : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    markLaw f t₀ {z | ‖(ref φ t₀ a z).1 - p‖ ≤ r1 ∧ ‖(ref φ t₀ b z).1 - p'‖ ≤ r2} ≤
      ENNReal.ofReal (B0 * ((2 * r1) ^ 3 * (2 * r2) ^ 3 / (b - a) ^ 3)) := by
  have hA : MeasurableSet {w : Phase | ‖w.1 - p‖ ≤ r1} :=
    measurableSet_le ((measurable_fst.sub_const p).norm) measurable_const
  have hB : MeasurableSet {w : Phase | ‖w.1 - p'‖ ≤ r2} :=
    measurableSet_le ((measurable_fst.sub_const p').norm) measurable_const
  have hset : {z | ‖(ref φ t₀ a z).1 - p‖ ≤ r1 ∧ ‖(ref φ t₀ b z).1 - p'‖ ≤ r2} =
      {z | ref φ t₀ a z ∈ {w : Phase | ‖w.1 - p‖ ≤ r1} ∧
        ref φ t₀ b z ∈ {w : Phase | ‖w.1 - p'‖ ≤ r2}} := rfl
  rw [hset, vp_pair_eq T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ a b ha hb _ _ hA hB]
  by_cases hne : ({w : Phase | ‖w.1 - p‖ ≤ r1} ∩ (φ (t₀ + b) (t₀ + a)) ⁻¹'
      {w : Phase | ‖w.1 - p'‖ ≤ r2}).Nonempty
  · obtain ⟨w, hwA, hwB⟩ := hne
    have hw1 : ‖w.1 - p‖ ≤ r1 := hwA
    have hw2 : ‖(φ (t₀ + b) (t₀ + a) w).1 - p'‖ ≤ r2 := hwB
    have hsub : {w : Phase | ‖w.1 - p‖ ≤ r1} ∩ (φ (t₀ + b) (t₀ + a)) ⁻¹'
        {w : Phase | ‖w.1 - p'‖ ≤ r2} ⊆
        {z' | ‖w.1 - z'.1‖ ≤ 2 * r1 ∧ ‖(φ (t₀ + b) (t₀ + a) w).1 - (φ (t₀ + b) (t₀ + a) z').1‖ ≤ 2 * r2} := by
      rintro z' ⟨h1, h2⟩
      have h1' : ‖z'.1 - p‖ ≤ r1 := h1
      have h2' : ‖(φ (t₀ + b) (t₀ + a) z').1 - p'‖ ≤ r2 := h2
      constructor
      · have e1 : ‖w.1 - z'.1‖ ≤ ‖w.1 - p‖ + ‖z'.1 - p‖ := by
          calc ‖w.1 - z'.1‖ = ‖(w.1 - p) - (z'.1 - p)‖ := by congr 1; abel
            _ ≤ ‖w.1 - p‖ + ‖z'.1 - p‖ := norm_sub_le _ _
        linarith
      · have e2 : ‖(φ (t₀ + b) (t₀ + a) w).1 - (φ (t₀ + b) (t₀ + a) z').1‖ ≤
            ‖(φ (t₀ + b) (t₀ + a) w).1 - p'‖ + ‖(φ (t₀ + b) (t₀ + a) z').1 - p'‖ := by
          calc ‖(φ (t₀ + b) (t₀ + a) w).1 - (φ (t₀ + b) (t₀ + a) z').1‖
              = ‖((φ (t₀ + b) (t₀ + a) w).1 - p') - ((φ (t₀ + b) (t₀ + a) z').1 - p')‖ := by
                congr 1; abel
            _ ≤ _ := norm_sub_le _ _
        linarith
    refine (measure_mono hsub).trans ?_
    have key := hTM (t₀ + a) ha (t₀ + b) hb (by linarith) (by linarith) w (2 * r1) (2 * r2)
      (by linarith) (by linarith)
    rw [show t₀ + b - (t₀ + a) = b - a by ring] at key
    exact key
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
    exact zero_le

/-- The pair bound with the velocity box at the earlier time and the position box at the later one. -/
lemma vp_pair_fv (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (a b : ℝ) (ha : t₀ + a ∈ paddedWindow T (pad / 2))
    (hb : t₀ + b ∈ paddedWindow T (pad / 2)) (hab : a ≤ b)
    (hsm : max 1 Cf * (b - a) ≤ 1 / 21)
    (hW : ∀ w ∈ Icc (t₀ + a) (t₀ + b), w ∈ paddedWindow T pad)
    (p q : Pos) (ρv ρp : ℝ) (hρv : 0 ≤ ρv) (hρp : 0 ≤ ρp) :
    markLaw f t₀ {z | ‖(ref φ t₀ a z).2 - q‖ ≤ ρv ∧ ‖(ref φ t₀ b z).1 - p‖ ≤ ρp} ≤
      ENNReal.ofReal (Cf * (sp_C0 * ρv ^ 3) * (sp_C0 * (4 * ρp) ^ 3)) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hA : MeasurableSet {w : Phase | ‖w.2 - q‖ ≤ ρv} :=
    measurableSet_le ((measurable_snd.sub_const q).norm) measurable_const
  have hB : MeasurableSet {w : Phase | ‖w.1 - p‖ ≤ ρp} :=
    measurableSet_le ((measurable_fst.sub_const p).norm) measurable_const
  have hset : {z | ‖(ref φ t₀ a z).2 - q‖ ≤ ρv ∧ ‖(ref φ t₀ b z).1 - p‖ ≤ ρp} =
      {z | ref φ t₀ a z ∈ {w : Phase | ‖w.2 - q‖ ≤ ρv} ∧
        ref φ t₀ b z ∈ {w : Phase | ‖w.1 - p‖ ≤ ρp}} := rfl
  rw [hset, vp_pair_eq T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ a b ha hb _ _ hA hB]
  have hpe : t₀ + a ∈ paddedWindow T pad := ⟨by linarith [ha.1, hpad], by linarith [ha.2, hpad]⟩
  have hpl : t₀ + b ∈ paddedWindow T pad := ⟨by linarith [hb.1, hpad], by linarith [hb.2, hpad]⟩
  have hfib := vp_fiber_vp T pad Cf cf f hf φ hφ (t₀ + a) (t₀ + b) hpe hpl (by linarith) hW (by rw [show t₀ + b - (t₀ + a) = b - a by ring]; exact hsm)
    q p ρv ρp hρv hρp
  have hg : ∀ z, 0 < f (t₀ + a) z ∧ f (t₀ + a) z ≤ Cf := fun z => sp_density_le T pad Cf cf f hf (t₀ + a) hpe z
  refine (sp_init_le (f (t₀ + a)) Cf hg _).trans ?_
  have h1 : 0 ≤ Cf * (sp_C0 * ρv ^ 3) := mul_nonneg hCf (mul_nonneg sp_C0_nonneg (pow_nonneg hρv 3))
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hCf, mul_assoc]
  gcongr
  exact hfib

/-- The pair bound with the position box at the earlier time and the velocity box at the later one. -/
lemma vp_pair_pv (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (a b : ℝ) (ha : t₀ + a ∈ paddedWindow T (pad / 2))
    (hb : t₀ + b ∈ paddedWindow T (pad / 2)) (hab : a ≤ b)
    (hsm : max 1 Cf * (b - a) ≤ 1 / 21)
    (hW : ∀ w ∈ Icc (t₀ + a) (t₀ + b), w ∈ paddedWindow T pad)
    (p q : Pos) (ρv ρp : ℝ) (hρv : 0 ≤ ρv) (hρp : 0 ≤ ρp) :
    markLaw f t₀ {z | ‖(ref φ t₀ a z).1 - p‖ ≤ ρp ∧ ‖(ref φ t₀ b z).2 - q‖ ≤ ρv} ≤
      ENNReal.ofReal (Cf * (sp_C0 * ρp ^ 3) * (sp_C0 * (4 * ρv) ^ 3)) := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hA : MeasurableSet {w : Phase | ‖w.1 - p‖ ≤ ρp} :=
    measurableSet_le ((measurable_fst.sub_const p).norm) measurable_const
  have hB : MeasurableSet {w : Phase | ‖w.2 - q‖ ≤ ρv} :=
    measurableSet_le ((measurable_snd.sub_const q).norm) measurable_const
  have hset : {z | ‖(ref φ t₀ a z).1 - p‖ ≤ ρp ∧ ‖(ref φ t₀ b z).2 - q‖ ≤ ρv} =
      {z | ref φ t₀ a z ∈ {w : Phase | ‖w.1 - p‖ ≤ ρp} ∧
        ref φ t₀ b z ∈ {w : Phase | ‖w.2 - q‖ ≤ ρv}} := rfl
  rw [hset, vp_pair_eq T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ a b ha hb _ _ hA hB]
  have hpe : t₀ + a ∈ paddedWindow T pad := ⟨by linarith [ha.1, hpad], by linarith [ha.2, hpad]⟩
  have hpl : t₀ + b ∈ paddedWindow T pad := ⟨by linarith [hb.1, hpad], by linarith [hb.2, hpad]⟩
  have hfib := vp_fiber_pv T pad Cf cf f hf φ hφ (t₀ + a) (t₀ + b) hpe hpl (by linarith) hW (by rw [show t₀ + b - (t₀ + a) = b - a by ring]; exact hsm)
    q p ρv ρp hρv hρp
  have hg : ∀ z, 0 < f (t₀ + a) z ∧ f (t₀ + a) z ≤ Cf := fun z => sp_density_le T pad Cf cf f hf (t₀ + a) hpe z
  refine (sp_init_le (f (t₀ + a)) Cf hg _).trans ?_
  have h1 : 0 ≤ Cf * (sp_C0 * ρp ^ 3) := mul_nonneg hCf (mul_nonneg sp_C0_nonneg (pow_nonneg hρp 3))
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hCf, mul_assoc]
  gcongr
  exact hfib

/-- A union bound over a product of two finite families of sets. -/
lemma vp_sum_cover {α β : Type} (I : Finset α) (J : Finset β) (E : α → β → Set Phase)
    (S : Set Phase) (ν : Measure Phase) (c : ℝ≥0∞) (hS : S ⊆ ⋃ j ∈ I, ⋃ k ∈ J, E j k)
    (hE : ∀ j ∈ I, ∀ k ∈ J, ν (E j k) ≤ c) :
    ν S ≤ ((I.card * J.card : ℕ) : ℝ≥0∞) * c := by
  refine (measure_mono hS).trans ?_
  refine (measure_biUnion_finset_le I _).trans ?_
  have h2 : ∀ j ∈ I, ν (⋃ k ∈ J, E j k) ≤ (J.card : ℝ≥0∞) * c := fun j hj =>
    (measure_biUnion_finset_le J _).trans (by
      calc ∑ k ∈ J, ν (E j k) ≤ ∑ k ∈ J, c := Finset.sum_le_sum fun k hk => hE j hj k hk
        _ = (J.card : ℝ≥0∞) * c := by rw [Finset.sum_const, nsmul_eq_mul])
  calc ∑ j ∈ I, ν (⋃ k ∈ J, E j k) ≤ ∑ j ∈ I, (J.card : ℝ≥0∞) * c := Finset.sum_le_sum h2
    _ = ((I.card * J.card : ℕ) : ℝ≥0∞) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

/-- The symmetry of the two-visit event. -/
lemma vp_hit2_comm (φ : ℝ → ℝ → Phase → Phase) (t₀ K D' : ℝ) (τ τ' : VisitTest) (z : Phase) :
    τ.Hit₂ φ t₀ K D' τ' z z ↔ τ'.Hit₂ φ t₀ K D' τ z z := by
  constructor
  · rintro ⟨u, u', h, h1, h2⟩
    exact ⟨u', u, by rw [abs_sub_comm]; exact h, h2, h1⟩
  · rintro ⟨u, u', h, h1, h2⟩
    exact ⟨u', u, by rw [abs_sub_comm]; exact h, h2, h1⟩


/-- Relative times in `[0, 4H]` lie in the half padding. -/
lemma vp_mem_win (T pad H t₀ a : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (hpad : 0 < pad) (hHp : 0 < H)
    (hH8 : 8 * H ≤ pad / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 4 * H) :
    t₀ + a ∈ paddedWindow T (pad / 2) :=
  ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩

/-- Relative times in `[0, 4H]` lie in the padded window, with their intervals. -/
lemma vp_hW (T pad H t₀ a b : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (hpad : 0 < pad) (hHp : 0 < H)
    (hH8 : 8 * H ≤ pad / 2) (hb1 : b ≤ 4 * H) (ha0 : 0 ≤ a) :
    ∀ w ∈ Icc (t₀ + a) (t₀ + b), w ∈ paddedWindow T pad :=
  fun w hw => ⟨by linarith [ht₀.1, hw.1], by linarith [ht₀.2, hw.2]⟩

/-- The Lipschitz constant times a time difference stays within `1/21`. -/
lemma vp_hsm (Cf H d : ℝ) (hK1 : 0 ≤ max 1 Cf) (hd : d ≤ 4 * H) (hHs : max 1 Cf * (4 * H) ≤ 1 / 21) :
    max 1 Cf * d ≤ 1 / 21 :=
  (mul_le_mul_of_nonneg_left hd hK1).trans hHs

/-- The number of grid points of a test and of a second test. -/
lemma vp_cnt (x x' : ℝ) (hx : 1 ≤ x) (hx' : 1 ≤ x') :
    (((⌈x⌉₊ + 1) * (⌈x'⌉₊ + 1) : ℕ) : ℝ) ≤ 9 * x * x' := by
  have h1 : ((⌈x⌉₊ : ℝ) + 1) ≤ 3 * x := by
    have := vp_mesh_count x hx
    push_cast at this
    exact this
  have h2 : ((⌈x'⌉₊ : ℝ) + 1) ≤ 3 * x' := by
    have := vp_mesh_count x' hx'
    push_cast at this
    exact this
  push_cast
  calc ((⌈x⌉₊ : ℝ) + 1) * ((⌈x'⌉₊ : ℝ) + 1) ≤ (3 * x) * (3 * x') :=
        mul_le_mul h1 h2 (by positivity) (by linarith)
    _ = 9 * x * x' := by ring

/-- The pair bound for two position boxes at two distinct times, in either order. -/
lemma vp_pair_any (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (B0 u0 : ℝ)
    (hTM : ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2), 0 < s - t → s - t ≤ u0 →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t) {z' | ‖z.1 - z'.1‖ ≤ y ∧ ‖(φ s t z).1 - (φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B0 * (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (x y : ℝ) (hx : t₀ + x ∈ paddedWindow T (pad / 2))
    (hy : t₀ + y ∈ paddedWindow T (pad / 2)) (hxy : x ≠ y) (hd : |x - y| ≤ u0)
    (p p' : Pos) (r1 r2 : ℝ) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    markLaw f t₀ ({z | ‖(ref φ t₀ x z).1 - p‖ ≤ r1} ∩ {z | ‖(ref φ t₀ y z).1 - p'‖ ≤ r2}) ≤
      ENNReal.ofReal (B0 * ((2 * r1) ^ 3 * (2 * r2) ^ 3 / |x - y| ^ 3)) := by
  have hset : ({z | ‖(ref φ t₀ x z).1 - p‖ ≤ r1} ∩ {z | ‖(ref φ t₀ y z).1 - p'‖ ≤ r2}) =
      {z | ‖(ref φ t₀ x z).1 - p‖ ≤ r1 ∧ ‖(ref φ t₀ y z).1 - p'‖ ≤ r2} := rfl
  rw [hset]
  rcases lt_or_gt_of_ne hxy with h | h
  · have hd' : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [hd']
    rw [hd'] at hd
    exact vp_pair_pos T pad Cf cf f hf φ hφ hpad hT B0 u0 hTM t₀ ht₀ x y hx hy h hd p p' r1 r2 hr1 hr2
  · have hd' : |x - y| = x - y := abs_of_pos (by linarith)
    rw [hd']
    rw [hd'] at hd
    have hs : {z | ‖(ref φ t₀ x z).1 - p‖ ≤ r1 ∧ ‖(ref φ t₀ y z).1 - p'‖ ≤ r2} =
        {z | ‖(ref φ t₀ y z).1 - p'‖ ≤ r2 ∧ ‖(ref φ t₀ x z).1 - p‖ ≤ r1} := by
      ext z; exact and_comm
    rw [hs]
    have key := vp_pair_pos T pad Cf cf f hf φ hφ hpad hT B0 u0 hTM t₀ ht₀ y x hy hx h hd p' p r2 r1
      hr2 hr1
    rw [show (2 * r1) ^ 3 * (2 * r2) ^ 3 / (x - y) ^ 3 = (2 * r2) ^ 3 * (2 * r1) ^ 3 / (x - y) ^ 3 by ring]
    exact key

/-- The grid points of a test lie in `[0, 4H]`. -/
lemma vp_grid_in (H : ℝ) (τ : VisitTest) (K Cf : ℝ) (hc0 : 0 < vp_c K Cf)
    (hc42 : vp_c K Cf ≤ 1 / 42) (hB : 0 < τ.B)
    (hU : 0 < τ.U) (hmesh : τ.B / τ.U ≤ τ.len) (hs0 : 0 ≤ τ.start)
    (hslab : τ.start + τ.len ≤ 3 * H) (hHp : 0 < H) (j : ℕ)
    (hj : j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1)) :
    0 ≤ τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ∧
      τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ≤ 4 * H := by
  have hx0 : 0 < τ.B / τ.U := div_pos hB hU
  have hσ0 : 0 ≤ vp_c K Cf * τ.B / τ.U := div_nonneg (mul_nonneg hc0.le hB.le) hU.le
  have hσH : vp_c K Cf * τ.B / τ.U ≤ H := by
    rw [show vp_c K Cf * τ.B / τ.U = vp_c K Cf * (τ.B / τ.U) by ring]
    calc vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (τ.B / τ.U) :=
          mul_le_mul_of_nonneg_right hc42 hx0.le
      _ ≤ (1 / 42) * τ.len := mul_le_mul_of_nonneg_left hmesh (by norm_num)
      _ ≤ H := by linarith
  have hjσ : (0 : ℝ) ≤ (j : ℝ) * (vp_c K Cf * τ.B / τ.U) := mul_nonneg (Nat.cast_nonneg _) hσ0
  have hj' : j ≤ ⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hg := vp_grid_bound τ.start τ.len (vp_c K Cf * τ.B / τ.U) j
    (div_pos (mul_pos hc0 hB) hU) (le_trans hx0.le hmesh) hj
  constructor
  · linarith
  · linarith

/-- The algebra of case (b): the count times the fibre bound is at most `Kb mean₂`. -/
lemma vp_real_b (c B U B' U' L L' D' Q0 : ℝ) (hc : 0 < c) (hB : 0 < B) (hU : 0 < U)
    (hB' : 0 < B') (hU' : 0 < U') (hD : 0 < D') (hQ0 : 0 ≤ Q0) (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (hσ : D' / 8 < c * B / U) :
    9 * (L / (c * B / U)) * (L' / (c * B' / U')) * (Q0 * U ^ 3 * B' ^ 3) ≤
      4608 * Q0 * c * (L * L' * U * U' * B ^ 2 * B' ^ 2 / D' ^ 3) := by
  have hUD : U * D' ≤ 8 * c * B := by
    have h := (lt_div_iff₀ hU).1 hσ
    nlinarith
  have hpow : (U * D') ^ 3 ≤ (8 * c * B) ^ 3 := pow_le_pow_left₀ (mul_nonneg hU.le hD.le) hUD 3
  have h5 : 9 * (U * D') ^ 3 ≤ 4608 * c ^ 3 * B ^ 3 := by
    have e : (8 * c * B) ^ 3 = 512 * c ^ 3 * B ^ 3 := by ring
    rw [e] at hpow
    linarith
  have key2 : 9 * U ^ 3 * B' ^ 3 / (c ^ 2 * B * B') ≤ 4608 * c * B ^ 2 * B' ^ 2 / D' ^ 3 := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos (pow_pos hc 2) hB) hB') (pow_pos hD 3)]
    have h6 : B' ^ 3 * (9 * (U * D') ^ 3) ≤ B' ^ 3 * (4608 * c ^ 3 * B ^ 3) :=
      mul_le_mul_of_nonneg_left h5 (pow_pos hB' 3).le
    calc 9 * U ^ 3 * B' ^ 3 * D' ^ 3 = B' ^ 3 * (9 * (U * D') ^ 3) := by ring
      _ ≤ B' ^ 3 * (4608 * c ^ 3 * B ^ 3) := h6
      _ = 4608 * c * B ^ 2 * B' ^ 2 * (c ^ 2 * B * B') := by ring
  have hnn : 0 ≤ Q0 * L * L' * U * U' :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hQ0 hL) hL') hU.le) hU'.le
  calc 9 * (L / (c * B / U)) * (L' / (c * B' / U')) * (Q0 * U ^ 3 * B' ^ 3)
      = (Q0 * L * L' * U * U') * (9 * U ^ 3 * B' ^ 3 / (c ^ 2 * B * B')) := by
        field_simp
    _ ≤ (Q0 * L * L' * U * U') * (4608 * c * B ^ 2 * B' ^ 2 / D' ^ 3) :=
        mul_le_mul_of_nonneg_left key2 hnn
    _ = 4608 * Q0 * c * (L * L' * U * U' * B ^ 2 * B' ^ 2 / D' ^ 3) := by ring

/-- Case (a) of the two-visit bound: both grid steps are at most `D'/8`. -/
lemma vp_case_a (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (H : ℝ) (hHp : 0 < H) (hH8 : 8 * H ≤ pad / 2)
    (hH1 : H ≤ 1 / 21) (hHs : max 1 Cf * (4 * H) ≤ 1 / 21) (K : ℝ) (hK : 0 < K)
    (B0 u0 : ℝ) (hB0 : 0 < B0)
    (hTM : ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2), 0 < s - t → s - t ≤ u0 →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t) {z' | ‖z.1 - z'.1‖ ≤ y ∧ ‖(φ s t z).1 - (φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B0 * (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    (hHu : 4 * H ≤ u0) (τ τ' : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len)
    (hpath' : (∃ zs : Phase, τ'.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ'.path = (fun u => (p1 + u • p2, p2)) ∧ τ'.B ≤ τ'.U ^ 2))
    (hB' : 0 < τ'.B) (hU' : 0 < τ'.U) (hs0' : 0 ≤ τ'.start) (hslab' : τ'.start + τ'.len ≤ 3 * H)
    (hmesh' : τ'.B / τ'.U ≤ τ'.len)
    (D' : ℝ) (hD : 0 < D') (hσ : vp_c K Cf * τ.B / τ.U ≤ D' / 8)
    (hσ' : vp_c K Cf * τ'.B / τ'.U ≤ D' / 8) :
    markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤
      ENNReal.ofReal (9 * 32768 * B0 / (vp_c K Cf) ^ 2 * τ.mean₂ D' τ') := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hK1 : 0 ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hcB' : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rwa [le_div_iff₀ (by linarith [le_max_left 1 Cf])] at this
  have hc42 : vp_c K Cf ≤ 1 / 42 := by nlinarith [le_max_left 1 Cf]
  have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
  have hσpos' : 0 < vp_c K Cf * τ'.B / τ'.U := div_pos (mul_pos hc0 hB') hU'
  have hσlen : vp_c K Cf * τ.B / τ.U ≤ τ.len := by
    have hx0 : 0 < τ.B / τ.U := div_pos hB hU
    rw [show vp_c K Cf * τ.B / τ.U = vp_c K Cf * (τ.B / τ.U) by ring]
    calc vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (τ.B / τ.U) :=
          mul_le_mul_of_nonneg_right hc42 hx0.le
      _ ≤ τ.len := by linarith
  have hσlen' : vp_c K Cf * τ'.B / τ'.U ≤ τ'.len := by
    have hx0 : 0 < τ'.B / τ'.U := div_pos hB' hU'
    rw [show vp_c K Cf * τ'.B / τ'.U = vp_c K Cf * (τ'.B / τ'.U) by ring]
    calc vp_c K Cf * (τ'.B / τ'.U) ≤ (1 / 42) * (τ'.B / τ'.U) :=
          mul_le_mul_of_nonneg_right hc42 hx0.le
      _ ≤ τ'.len := by linarith
  have hx1 : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) := (one_le_div hσpos).2 hσlen
  have hx1' : 1 ≤ τ'.len / (vp_c K Cf * τ'.B / τ'.U) := (one_le_div hσpos').2 hσlen'
  have hcnt := vp_cnt _ _ hx1 hx1'
  have hcover : {z | τ.Hit₂ φ t₀ K D' τ' z z} ⊆
      ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
        ⋃ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
          (if D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
              (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))|
            then {z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B} ∩
              {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}
            else ∅) := by
    intro z hz
    obtain ⟨u, u', hD2, hu, hu'⟩ := hz
    obtain ⟨j, hj, hs0j, hs4j, huj, hjσ, hbox⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT H
      (by linarith) hH1 K hK τ hpath hB hU hs0 hslab hmesh z u hu
    obtain ⟨k, hk, hs0k, hs4k, hu'k, hkσ, hbox'⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT H
      (by linarith) hH1 K hK τ' hpath' hB' hU' hs0' hslab' hmesh' z u' hu'
    refine mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, ?_⟩⟩
    have hdist : D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
        (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| := by
      rcases le_abs'.1 hD2 with h | h
      · apply le_abs.2; right; linarith
      · apply le_abs.2; left; linarith
    rw [if_pos hdist]
    exact ⟨hbox.1, hbox'.1⟩
  have hE : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
      ∀ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
      markLaw f t₀ (if D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
              (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))|
            then {z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).1 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B} ∩
              {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}
            else ∅) ≤
        ENNReal.ofReal (B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3)) := by
    intro j hj k hk
    obtain ⟨hs0j, hs4j⟩ := vp_grid_in H τ K Cf hc0 hc42 hB hU hmesh hs0 hslab hHp j hj
    obtain ⟨hs0k, hs4k⟩ := vp_grid_in H τ' K Cf (vp_c_pos K Cf hK hCf) hc42 hB' hU' hmesh' hs0' hslab' hHp k hk
    have ha := vp_mem_win T pad H t₀ _ ht₀ hpad hHp hH8 hs0j hs4j
    have hb := vp_mem_win T pad H t₀ _ ht₀ hpad hHp hH8 hs0k hs4k
    split_ifs with hdist
    · have hxy : τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U) ≠
          τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U) := by
        intro h
        rw [h, sub_self, abs_zero] at hdist
        linarith
      have hd : |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
          (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| ≤ u0 := by
        rw [abs_sub_le_iff]; constructor <;> linarith
      have hpair := vp_pair_any T pad Cf cf f hf φ hφ hpad hT B0 u0 hTM t₀ ht₀ _ _ ha hb hxy hd
        (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1
        (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1 (2 * τ.B) (2 * τ'.B)
        (by linarith) (by linarith)
      refine hpair.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ hB0.le
      have hpow : (D' / 2) ^ 3 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
          (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| ^ 3 :=
        pow_le_pow_left₀ (by linarith) hdist 3
      have hd3 : D' ^ 3 / 8 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
          (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| ^ 3 := by
        have e : D' ^ 3 / 8 = (D' / 2) ^ 3 := by ring
        rw [e]; exact hpow
      have hX0 : 0 ≤ (2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 :=
        mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 3)
      calc (2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 /
            |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
              (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| ^ 3
          ≤ (2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 / (D' ^ 3 / 8) :=
            div_le_div_of_nonneg_left hX0 (div_pos (pow_pos hD 3) (by norm_num)) hd3
        _ = (2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3 := by field_simp
    · rw [measure_empty]; exact zero_le
  refine (vp_sum_cover _ _ _ _ (markLaw f t₀) (ENNReal.ofReal
    (B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3))) hcover hE).trans ?_
  have hCa0 : 0 ≤ B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3) :=
    mul_nonneg hB0.le (div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg (by linarith) 3)) (by norm_num))
      (pow_nonneg hD.le 3))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.card_range, Finset.card_range]
  have eqK : 9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U)) *
      (B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3)) =
      9 * 32768 * B0 / (vp_c K Cf) ^ 2 * τ.mean₂ D' τ' := by
    unfold VisitTest.mean₂
    have hc : vp_c K Cf ≠ 0 := hc0.ne'
    have hB1 : τ.B ≠ 0 := hB.ne'
    have hB2 : τ'.B ≠ 0 := hB'.ne'
    have hU1 : τ.U ≠ 0 := hU.ne'
    have hU2 : τ'.U ≠ 0 := hU'.ne'
    have hD1 : D' ≠ 0 := hD.ne'
    field_simp
    ring
  calc ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ)) *
        (B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3))
      ≤ 9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U)) *
          (B0 * ((2 * (2 * τ.B)) ^ 3 * (2 * (2 * τ'.B)) ^ 3 * 8 / D' ^ 3)) :=
        mul_le_mul_of_nonneg_right hcnt hCa0
    _ = 9 * 32768 * B0 / (vp_c K Cf) ^ 2 * τ.mean₂ D' τ' := eqK

/-- Case (b) of the two-visit bound: the first grid step is larger than `D'/8`. -/
lemma vp_case_b (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (H : ℝ) (hHp : 0 < H) (hH8 : 8 * H ≤ pad / 2)
    (hH1 : H ≤ 1 / 21) (hHs : max 1 Cf * (4 * H) ≤ 1 / 21) (K : ℝ) (hK : 0 < K)
    (τ τ' : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len)
    (hpath' : (∃ zs : Phase, τ'.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ'.path = (fun u => (p1 + u • p2, p2)) ∧ τ'.B ≤ τ'.U ^ 2))
    (hB' : 0 < τ'.B) (hU' : 0 < τ'.U) (hs0' : 0 ≤ τ'.start) (hslab' : τ'.start + τ'.len ≤ 3 * H)
    (hmesh' : τ'.B / τ'.U ≤ τ'.len)
    (D' : ℝ) (hD : 0 < D') (hσb : D' / 8 < vp_c K Cf * τ.B / τ.U) :
    markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤
      ENNReal.ofReal (4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf * τ.mean₂ D' τ') := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hK1 : 0 ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hcB' : vp_c K Cf * (42 * max 1 Cf) ≤ 1 := by
    have := vp_c_le_B K Cf
    rwa [le_div_iff₀ (by linarith [le_max_left 1 Cf])] at this
  have hc42 : vp_c K Cf ≤ 1 / 42 := by nlinarith [le_max_left 1 Cf]
  have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
  have hσpos' : 0 < vp_c K Cf * τ'.B / τ'.U := div_pos (mul_pos hc0 hB') hU'
  have hσlen' : vp_c K Cf * τ'.B / τ'.U ≤ τ'.len := by
    have hx0 : 0 < τ'.B / τ'.U := div_pos hB' hU'
    rw [show vp_c K Cf * τ'.B / τ'.U = vp_c K Cf * (τ'.B / τ'.U) by ring]
    calc vp_c K Cf * (τ'.B / τ'.U) ≤ (1 / 42) * (τ'.B / τ'.U) :=
          mul_le_mul_of_nonneg_right hc42 hx0.le
      _ ≤ τ'.len := by linarith
  have hσlen : vp_c K Cf * τ.B / τ.U ≤ τ.len := by
    have hx0 : 0 < τ.B / τ.U := div_pos hB hU
    rw [show vp_c K Cf * τ.B / τ.U = vp_c K Cf * (τ.B / τ.U) by ring]
    calc vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (τ.B / τ.U) :=
          mul_le_mul_of_nonneg_right hc42 hx0.le
      _ ≤ τ.len := by linarith
  have hx1 : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) := (one_le_div hσpos).2 hσlen
  have hx1' : 1 ≤ τ'.len / (vp_c K Cf * τ'.B / τ'.U) := (one_le_div hσpos').2 hσlen'
  have hcnt := vp_cnt _ _ hx1 hx1'
  have hcover : {z | τ.Hit₂ φ t₀ K D' τ' z z} ⊆
      ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
        ⋃ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
          ({z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} ∩
              {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}) := by
    intro z hz
    obtain ⟨u, u', hD2, hu, hu'⟩ := hz
    obtain ⟨j, hj, hs0j, hs4j, huj, hjσ, hbox⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT H
      (by linarith) hH1 K hK τ hpath hB hU hs0 hslab hmesh z u hu
    obtain ⟨k, hk, hs0k, hs4k, hu'k, hkσ, hbox'⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT H
      (by linarith) hH1 K hK τ' hpath' hB' hU' hs0' hslab' hmesh' z u' hu'
    exact mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, ⟨hbox.2, hbox'.1⟩⟩⟩
  have hE : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
      ∀ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
      markLaw f t₀ ({z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} ∩
              {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}) ≤
        ENNReal.ofReal (Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3)) := by
    intro j hj k hk
    obtain ⟨hs0j, hs4j⟩ := vp_grid_in H τ K Cf hc0 hc42 hB hU hmesh hs0 hslab hHp j hj
    obtain ⟨hs0k, hs4k⟩ := vp_grid_in H τ' K Cf hc0 hc42 hB' hU' hmesh' hs0' hslab' hHp k hk
    have ha := vp_mem_win T pad H t₀ _ ht₀ hpad hHp hH8 hs0j hs4j
    have hb := vp_mem_win T pad H t₀ _ ht₀ hpad hHp hH8 hs0k hs4k
    have hρv : 0 ≤ (K + 1) * τ.U := mul_nonneg (by linarith) hU.le
    have hρp : 0 ≤ 2 * τ'.B := by linarith
    rcases le_total (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))
        (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) with hle | hle
    · have hsm : max 1 Cf * ((τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) -
          (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))) ≤ 1 / 21 :=
        vp_hsm _ _ _ hK1 (by linarith) hHs
      have hW := vp_hW T pad H t₀ _ _ ht₀ hpad hHp hH8 hs4k hs0j
      exact vp_pair_fv T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ _ _ ha hb hle hsm hW
        (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1
        (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2 ((K + 1) * τ.U) (2 * τ'.B) hρv hρp
    · have hsm : max 1 Cf * ((τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
          (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))) ≤ 1 / 21 :=
        vp_hsm _ _ _ hK1 (by linarith) hHs
      have hW := vp_hW T pad H t₀ _ _ ht₀ hpad hHp hH8 hs4j hs0k
      have hpv := vp_pair_pv T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ _ _ hb ha hle hsm hW
        (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1
        (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2 ((K + 1) * τ.U) (2 * τ'.B) hρv hρp
      have hs : ({z | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} ∩
              {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}) =
          {z | ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) z).1 -
                (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B ∧
              ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) z).2 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U} := by
        ext z; exact and_comm
      rw [hs]
      refine hpv.trans (ENNReal.ofReal_le_ofReal ?_)
      exact le_of_eq (by ring)
  have hQ0 : 0 ≤ Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3) :=
    mul_nonneg (mul_nonneg hCf (mul_nonneg sp_C0_nonneg
      (pow_nonneg (mul_nonneg (by linarith) hU.le) 3))) (mul_nonneg sp_C0_nonneg
      (pow_nonneg (by linarith) 3))
  refine (vp_sum_cover _ _ _ _ (markLaw f t₀) (ENNReal.ofReal
    (Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3))) hcover hE).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.card_range, Finset.card_range]
  have eQ : Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3) =
      (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * τ.U ^ 3 * τ'.B ^ 3 := by ring
  have hQ0' : 0 ≤ 512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf) (pow_nonneg sp_C0_nonneg 2))
      (pow_nonneg (by linarith) 3)
  have hL : 0 ≤ τ.len := le_trans (div_pos hB hU).le hmesh
  have hL' : 0 ≤ τ'.len := le_trans (div_pos hB' hU').le hmesh'
  calc ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ)) *
        (Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3))
      ≤ 9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U)) *
          (Cf * (sp_C0 * ((K + 1) * τ.U) ^ 3) * (sp_C0 * (4 * (2 * τ'.B)) ^ 3)) :=
        mul_le_mul_of_nonneg_right hcnt hQ0
    _ = 9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U)) *
          ((512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * τ.U ^ 3 * τ'.B ^ 3) := by rw [eQ]
    _ ≤ 4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf *
          (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 / D' ^ 3) :=
        vp_real_b (vp_c K Cf) τ.B τ.U τ'.B τ'.U τ.len τ'.len D' (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3)
          hc0 hB hU hB' hU' hD hQ0' hL hL' hσb
    _ = 4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf * τ.mean₂ D' τ' := by
        unfold VisitTest.mean₂; ring


/-- The mean of a test is nonnegative. -/
lemma vp_mean_nonneg (τ : VisitTest) (hL : 0 ≤ τ.len) (hU : 0 ≤ τ.U) : 0 ≤ τ.mean := by
  unfold VisitTest.mean
  exact mul_nonneg (mul_nonneg (mul_nonneg hL (sq_nonneg _)) hU) (le_min zero_le_one (pow_nonneg hU 3))

/-- The two-visit mean is nonnegative. -/
lemma vp_mean2_nonneg (D' : ℝ) (hD : 0 < D') (τ τ' : VisitTest) (hL : 0 ≤ τ.len) (hL' : 0 ≤ τ'.len)
    (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) : 0 ≤ τ.mean₂ D' τ' := by
  unfold VisitTest.mean₂
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL hL') hU) hU')
    (sq_nonneg _)) (sq_nonneg _)) (pow_nonneg hD.le 3)

/-- The data of an admissible test, in the form used by the estimates. -/
lemma vp_ok_data (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (τ : VisitTest)
    (hN : 1 ≤ N) (hτ : τ.Ok φ t₀ N m) :
    ((∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2)) ∧
    0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * sc eH N ∧ τ.B / τ.U ≤ τ.len ∧ 0 < τ.B ∧ 0 < τ.U := by
  obtain ⟨z, _, hc⟩ := hτ.path
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos : ∀ x ∈ ({τ.B, τ.U} : Set ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hτ.poly x hx).1
  have hB := hpos τ.B (Set.mem_insert _ _)
  have hU := hpos τ.U (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨?_, hτ.slab.1, hτ.slab.2, hτ.mesh, hB, hU⟩
  rcases hc with h | ⟨h, hBU⟩
  · exact Or.inl ⟨z, h⟩
  · exact Or.inr ⟨z.1, z.2, h, hBU⟩

/-- The two-visit bound for two admissible tests at a given separation. -/
lemma vp_two_visit (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : BaseData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (H : ℝ) (hHp : 0 < H) (hH8 : 8 * H ≤ pad / 2)
    (hH1 : H ≤ 1 / 21) (hHs : max 1 Cf * (4 * H) ≤ 1 / 21) (K : ℝ) (hK : 0 < K)
    (B0 u0 : ℝ) (hB0 : 0 < B0)
    (hTM : ∀ t ∈ paddedWindow T (pad / 2), ∀ s ∈ paddedWindow T (pad / 2), 0 < s - t → s - t ≤ u0 →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t) {z' | ‖z.1 - z'.1‖ ≤ y ∧ ‖(φ s t z).1 - (φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B0 * (y ^ 3 * r ^ 3 / (s - t) ^ 3)))
    (hHu : 4 * H ≤ u0) (τ τ' : VisitTest)
    (hpath : (∃ zs : Phase, τ.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ.path = (fun u => (p1 + u • p2, p2)) ∧ τ.B ≤ τ.U ^ 2))
    (hB : 0 < τ.B) (hU : 0 < τ.U) (hs0 : 0 ≤ τ.start) (hslab : τ.start + τ.len ≤ 3 * H)
    (hmesh : τ.B / τ.U ≤ τ.len)
    (hpath' : (∃ zs : Phase, τ'.path = fun u => ref φ t₀ u zs) ∨
      (∃ p1 p2 : Pos, τ'.path = (fun u => (p1 + u • p2, p2)) ∧ τ'.B ≤ τ'.U ^ 2))
    (hB' : 0 < τ'.B) (hU' : 0 < τ'.U) (hs0' : 0 ≤ τ'.start) (hslab' : τ'.start + τ'.len ≤ 3 * H)
    (hmesh' : τ'.B / τ'.U ≤ τ'.len)
    (D' : ℝ) (hD : 0 < D') :
    markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤
      ENNReal.ofReal ((9 * 32768 * B0 / (vp_c K Cf) ^ 2 +
        4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf) * τ.mean₂ D' τ') := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf
  have hm2 : 0 ≤ τ.mean₂ D' τ' :=
    vp_mean2_nonneg D' hD τ τ' (le_trans (div_pos hB hU).le hmesh) (le_trans (div_pos hB' hU').le hmesh')
      hU.le hU'.le
  have hm2' : 0 ≤ τ'.mean₂ D' τ := by
    have := vp_mean2_nonneg D' hD τ' τ (le_trans (div_pos hB' hU').le hmesh')
      (le_trans (div_pos hB hU).le hmesh) hU'.le hU.le
    exact this
  have hKa : 0 ≤ 9 * 32768 * B0 / (vp_c K Cf) ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB0.le) (sq_nonneg _)
  have hKb : 0 ≤ 4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf)
      (pow_nonneg sp_C0_nonneg 2)) (pow_nonneg (by linarith) 3))) hc0.le
  by_cases h1 : D' / 8 < vp_c K Cf * τ.B / τ.U
  · refine (vp_case_b T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ H hHp hH8 hH1 hHs K hK τ τ' hpath hB hU
      hs0 hslab hmesh hpath' hB' hU' hs0' hslab' hmesh' D' hD h1).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_right _ hm2
    linarith
  · push_neg at h1
    by_cases h2 : vp_c K Cf * τ'.B / τ'.U ≤ D' / 8
    · refine (vp_case_a T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ H hHp hH8 hH1 hHs K hK B0 u0 hB0 hTM hHu
        τ τ' hpath hB hU hs0 hslab hmesh hpath' hB' hU' hs0' hslab' hmesh' D' hD h1 h2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ hm2
      linarith
    · push_neg at h2
      have hset : {z | τ.Hit₂ φ t₀ K D' τ' z z} = {z | τ'.Hit₂ φ t₀ K D' τ z z} := by
        ext z; exact vp_hit2_comm φ t₀ K D' τ τ' z
      rw [hset]
      refine (vp_case_b T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ H hHp hH8 hH1 hHs K hK τ' τ hpath' hB' hU'
        hs0' hslab' hmesh' hpath hB hU hs0 hslab hmesh D' hD h2).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : τ'.mean₂ D' τ = τ.mean₂ D' τ' := by unfold VisitTest.mean₂; ring
      rw [e]
      apply mul_le_mul_of_nonneg_right _ hm2
      linarith

/-- The one-mark bounds: one visit, and two visits separated by `D'` (`pc:two`), L1511-1541. -/
theorem visit_probability_proof (T pad Cf cf K : ℝ) (hK : 0 < K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T,
        (∀ τ : VisitTest, τ.Ok φ t₀ N m → markLaw f t₀ {z | ∃ u, τ.Hit φ t₀ K u z} ≤ ENNReal.ofReal (C * τ.mean)) ∧
        ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → ∀ D' : ℝ, 0 < D' →
          markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤ ENNReal.ofReal (C * τ.mean₂ D' τ') := by
  by_cases hgood : 0 < T ∧ 0 < pad ∧ 0 < Cf ∧ 0 < cf
  · obtain ⟨hT, hpad, hCf, hcf⟩ := hgood
    obtain ⟨M, hM0, hM⟩ := vp_vel_lint cf hcf
    obtain ⟨B0, u0, hB0, hu0, hTMall⟩ := vp_tm_const T pad Cf cf hpad hT
    have hε : 0 < min (min (pad / 16) (1 / 21)) (min (u0 / 4) (1 / (84 * max 1 Cf))) := by
      have hm1 : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
      exact lt_min (lt_min (by linarith) (by norm_num))
        (lt_min (by linarith) (div_pos (by norm_num) (by linarith)))
    obtain ⟨N₀, hN₀⟩ := vp_sc_small _ hε
    have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf.le
    have hC1 : 0 ≤ vp_C1 K Cf M := by
      unfold vp_C1 vp_Cbox
      exact div_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf.le) sp_C0_nonneg)
          (add_nonneg (mul_nonneg sp_C0_nonneg (pow_nonneg (by linarith) 3)) hM0))) hc0.le
    have hKa : 0 ≤ 9 * 32768 * B0 / (vp_c K Cf) ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) hB0.le) (sq_nonneg _)
    have hKb : 0 ≤ 4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCf.le)
        (pow_nonneg sp_C0_nonneg 2)) (pow_nonneg (by linarith) 3))) hc0.le
    refine ⟨vp_C1 K Cf M + ((9 * 32768 * B0 / (vp_c K Cf) ^ 2 +
        4608 * (512 * Cf * sp_C0 ^ 2 * (K + 1) ^ 3) * vp_c K Cf) + 1), by linarith,
      max N₀ 1, fun f hf φ hφ N hN t₀ ht₀ => ?_⟩
    have hNN : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hHp : 0 < sc eH N := Real.rpow_pos_of_pos hNpos _
    have hHε := hN₀ N hNN
    have hH8 : 8 * sc eH N ≤ pad / 2 := by
      have h1 : sc eH N ≤ pad / 16 := le_trans hHε (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith
    have hH1 : sc eH N ≤ 1 / 21 := le_trans hHε (le_trans (min_le_left _ _) (min_le_right _ _))
    have hHu : 4 * sc eH N ≤ u0 := by
      have h1 : sc eH N ≤ u0 / 4 := le_trans hHε (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    have hHs : max 1 Cf * (4 * sc eH N) ≤ 1 / 21 := by
      have hm : 0 < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
      have h2 : sc eH N ≤ 1 / (84 * max 1 Cf) :=
        le_trans hHε (le_trans (min_le_right _ _) (min_le_right _ _))
      have h3 : sc eH N * (84 * max 1 Cf) ≤ 1 := (le_div_iff₀ (by linarith)).1 h2
      nlinarith
    have hH4 : 4 * sc eH N ≤ pad / 2 := by linarith
    refine ⟨fun τ hτ => ?_, fun τ τ' hτ hτ' D' hD => ?_⟩
    · obtain ⟨hpath, hs0, hslab, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ hN1 hτ
      have hv := vp_one_visit_test T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT (sc eH N) hH4 hH1 K hK M hM0 hM
        τ hpath hB hU hs0 hslab hmesh
      refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ (vp_mean_nonneg τ (le_trans (div_pos hB hU).le hmesh) hU.le)
      linarith
    · obtain ⟨hpath, hs0, hslab, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ hN1 hτ
      obtain ⟨hpath', hs0', hslab', hmesh', hB', hU'⟩ := vp_ok_data φ t₀ N m τ' hN1 hτ'
      refine (vp_two_visit T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ (sc eH N) hHp hH8 hH1 hHs K hK B0 u0 hB0
        (hTMall f hf φ hφ) hHu τ τ' hpath hB hU hs0 hslab hmesh hpath' hB' hU' hs0' hslab' hmesh' D' hD).trans
        (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_right _ (vp_mean2_nonneg D' hD τ τ' (le_trans (div_pos hB hU).le hmesh)
        (le_trans (div_pos hB' hU').le hmesh') hU.le hU'.le)
      linarith
  · refine ⟨1, one_pos, 0, fun f hf φ hφ N _ t₀ _ => ?_⟩
    exfalso
    apply hgood
    exact ⟨hf.T_pos, hf.pad_pos, hf.C_pos, hf.c_pos⟩

end ChaosF.Proofs
