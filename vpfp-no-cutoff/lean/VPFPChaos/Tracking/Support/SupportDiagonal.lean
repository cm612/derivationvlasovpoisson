module

public import VPFPChaos.Tracking.Support.SupportBasic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Support library for H2--H4: almost-everywhere distinctness and `𝔥_k` splitting

The Lean Newton defect `g` is nonnegative only away from the origin.  In the
projection integral, the exceptional configurations where two relevant positions
coincide form a finite union of coordinate diagonals, hence a Lebesgue-null set.
This file proves the coordinate and diagonal nullity facts and derives the
almost-everywhere form of
`𝔥_{k+j}(z,y) ≥ 𝔥_k(z) + ∑ |v_y|²`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- In phase space, fixing the position `x` leaves a null set. -/
lemma trkSupport_phase_pos_eq_zero (c : Pos) :
    (volume : Measure Phase) {x : Phase | x.1 = c} = 0 := by
  have hset : {x : Phase | x.1 = c} = ({c} : Set Pos) ×ˢ (Set.univ : Set Pos) := by
    ext x; simp
  rw [hset, MeasureTheory.Measure.volume_eq_prod Pos Pos, Measure.prod_prod]
  simp [measure_singleton]

/-- In `Fin j → Phase`, fixing one coordinate's position leaves a null set. -/
lemma trkSupport_fin_coord_pos_eq_zero {j : ℕ} (l : Fin j) (c : Pos) :
    (volume : Measure (Fin j → Phase)) {y : Fin j → Phase | (y l).1 = c} = 0 := by
  let s : Fin j → Set Phase :=
    fun i => if i = l then {x : Phase | x.1 = c} else Set.univ
  have hpi : {y : Fin j → Phase | (y l).1 = c} = Set.univ.pi s := by
    ext y
    simp [s, Set.mem_pi, eq_comm]
  rw [hpi]
  rw [show (volume : Measure (Fin j → Phase)) =
      Measure.pi (fun _ : Fin j => (volume : Measure Phase)) from volume_pi]
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
  simp [s, trkSupport_phase_pos_eq_zero c]

/-- In `Fin j → Phase`, two distinct coordinates having equal positions is null. -/
lemma trkSupport_fin_pair_pos_eq_zero {j : ℕ} {l l' : Fin j} (hne : l ≠ l') :
    (volume : Measure (Fin j → Phase)) {y : Fin j → Phase | (y l).1 = (y l').1} = 0 := by
  cases j with
  | zero => exact Fin.elim0 l
  | succ n =>
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := l') (y := l) hne.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) l
    let S : Set (Phase × (Fin n → Phase)) := {p | p.1.1 = (p.2 r).1}
    have hEeq : {y : Fin (n + 1) → Phase | (y l).1 = (y l').1} = e ⁻¹' S := by
      ext y
      simp [S, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, hr]
    rw [hEeq]
    have hSmeas : MeasurableSet S := by
      have h1 : Measurable fun p : Phase × (Fin n → Phase) => p.1.1 :=
        (continuous_fst.comp continuous_fst).measurable
      have h2 : Measurable fun p : Phase × (Fin n → Phase) => (p.2 r).1 := by
        have hproj : Continuous (fun q : Phase => q.1) := continuous_fst
        exact (hproj.comp ((continuous_apply r).comp continuous_snd)).measurable
      exact measurableSet_eq_fun h1 h2
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => Phase) l
    rw [← Measure.map_apply e.measurable hSmeas, hmp.map_eq]
    rw [MeasureTheory.Measure.volume_eq_prod Phase (Fin n → Phase)]
    have hzero : ∀ x : Phase,
        (volume : Measure (Fin n → Phase)) (Prod.mk x ⁻¹' S) = 0 := by
      intro x
      have hsec : Prod.mk x ⁻¹' S =
          {rest : Fin n → Phase | (rest r).1 = x.1} := by
        ext rest
        simp [S, eq_comm]
      rw [hsec]
      exact trkSupport_fin_coord_pos_eq_zero r x.1
    exact MeasureTheory.Measure.measure_prod_null_of_ae_null hSmeas
      (Filter.Eventually.of_forall hzero)

/-- The set where two exterior coordinates have equal positions is measurable. -/
lemma trkSupport_fin_ext_bad_measurable (j : ℕ) :
    MeasurableSet {y : Fin j → Phase | ∃ l l' : Fin j, l < l' ∧ (y l).1 = (y l').1} := by
  have hset : {y : Fin j → Phase | ∃ l l' : Fin j, l < l' ∧ (y l).1 = (y l').1} =
      ⋃ x : Fin j × Fin j, {y : Fin j → Phase | x.1 < x.2 ∧ (y x.1).1 = (y x.2).1} := by
    ext y; simp
  rw [hset]
  refine MeasurableSet.iUnion fun x => ?_
  have hA : MeasurableSet {y : Fin j → Phase | x.1 < x.2} := by
    by_cases h : x.1 < x.2
    · have : {y : Fin j → Phase | x.1 < x.2} = Set.univ := by ext; simp [h]
      rw [this]; exact MeasurableSet.univ
    · have : {y : Fin j → Phase | x.1 < x.2} = ∅ := by ext; simp [h]
      rw [this]; exact MeasurableSet.empty
  have h1 : Measurable fun y : Fin j → Phase => (y x.1).1 :=
    (continuous_fst.comp (continuous_apply x.1)).measurable
  have h2 : Measurable fun y : Fin j → Phase => (y x.2).1 :=
    (continuous_fst.comp (continuous_apply x.2)).measurable
  exact hA.inter (measurableSet_eq_fun h1 h2)

/-- The set where some retained and some exterior positions coincide is measurable. -/
lemma trkSupport_fin_cross_bad_measurable (k j : ℕ) :
    MeasurableSet {p : (Fin k → Phase) × (Fin j → Phase) |
      ∃ i : Fin k, ∃ l : Fin j, (p.1 i).1 = (p.2 l).1} := by
  have hset : {p : (Fin k → Phase) × (Fin j → Phase) |
      ∃ i : Fin k, ∃ l : Fin j, (p.1 i).1 = (p.2 l).1} =
      ⋃ x : Fin k × Fin j, {p : (Fin k → Phase) × (Fin j → Phase) |
        (p.1 x.1).1 = (p.2 x.2).1} := by
    ext p; simp
  rw [hset]
  refine MeasurableSet.iUnion fun x => ?_
  have h1 : Measurable fun p : (Fin k → Phase) × (Fin j → Phase) => (p.1 x.1).1 := by
    have hproj : Continuous (fun q : Phase => q.1) := continuous_fst
    exact (hproj.comp ((continuous_apply x.1).comp continuous_fst)).measurable
  have h2 : Measurable fun p : (Fin k → Phase) × (Fin j → Phase) => (p.2 x.2).1 := by
    have hproj : Continuous (fun q : Phase => q.1) := continuous_fst
    exact (hproj.comp ((continuous_apply x.2).comp continuous_snd)).measurable
  exact measurableSet_eq_fun h1 h2

/-- Distinct exterior positions coincide only on a null set. -/
lemma trkSupport_measure_ext_bad_zero (j : ℕ) :
    (volume : Measure (Fin j → Phase))
      {y : Fin j → Phase | ∃ l l' : Fin j, l < l' ∧ (y l).1 = (y l').1} = 0 := by
  have hset : {y : Fin j → Phase | ∃ l l' : Fin j, l < l' ∧ (y l).1 = (y l').1} =
      ⋃ x : Fin j × Fin j, {y : Fin j → Phase | x.1 < x.2 ∧ (y x.1).1 = (y x.2).1} := by
    ext y; simp
  rw [hset]
  refine measure_iUnion_null fun x => ?_
  by_cases hlt : x.1 < x.2
  · have hsub : {y : Fin j → Phase | x.1 < x.2 ∧ (y x.1).1 = (y x.2).1} ⊆
        {y : Fin j → Phase | (y x.1).1 = (y x.2).1} := fun _ hy => hy.2
    exact measure_mono_null hsub (trkSupport_fin_pair_pos_eq_zero (ne_of_lt hlt))
  · have hempty : {y : Fin j → Phase | x.1 < x.2 ∧ (y x.1).1 = (y x.2).1} = ∅ := by
      ext y; simp [hlt]
    rw [hempty]; simp

/-- For fixed retained positions, an exterior coordinate meeting a retained position
is a null event. -/
lemma trkSupport_fin_cross_section_zero (k j : ℕ) (z : Fin k → Phase) :
    (volume : Measure (Fin j → Phase))
      {y : Fin j → Phase | ∃ i : Fin k, ∃ l : Fin j, (z i).1 = (y l).1} = 0 := by
  have hset : {y : Fin j → Phase | ∃ i : Fin k, ∃ l : Fin j, (z i).1 = (y l).1} =
      ⋃ x : Fin k × Fin j, {y : Fin j → Phase | (z x.1).1 = (y x.2).1} := by
    ext y; simp
  rw [hset]
  refine measure_iUnion_null fun x => ?_
  have h : {y : Fin j → Phase | (z x.1).1 = (y x.2).1} =
      {y : Fin j → Phase | (y x.2).1 = (z x.1).1} := by
    ext y; exact eq_comm
  rw [h]
  exact trkSupport_fin_coord_pos_eq_zero x.2 (z x.1).1

set_option maxHeartbeats 800000 in
/-- Almost-everywhere lower bound of the generic energy along `Fin.append`. -/
lemma trkSupport_HkGen_append_ge_ae {g : Pos → ℝ}
    (hg : ∀ x : Pos, x ≠ 0 → 0 ≤ g x) (N k j : ℕ) :
    ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
        (volume : Measure (Fin j → Phase))),
      trkSupport_HkGen g N k p.1 + (∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) ≤
        trkSupport_HkGen g N (k + j) (Fin.append p.1 p.2) := by
  let ExtBad : Set (Fin j → Phase) :=
    {y | ∃ l l' : Fin j, l < l' ∧ (y l).1 = (y l').1}
  let CrossBad : Set ((Fin k → Phase) × (Fin j → Phase)) :=
    {p | ∃ i : Fin k, ∃ l : Fin j, (p.1 i).1 = (p.2 l).1}
  let Bad : Set ((Fin k → Phase) × (Fin j → Phase)) :=
    Prod.snd ⁻¹' ExtBad ∪ CrossBad
  have hExt_meas : MeasurableSet ExtBad := trkSupport_fin_ext_bad_measurable j
  have hCross_meas : MeasurableSet CrossBad := trkSupport_fin_cross_bad_measurable k j
  have hBad_meas : MeasurableSet Bad :=
    (hExt_meas.preimage measurable_snd).union hCross_meas
  have hsec : ∀ z : Fin k → Phase,
      (volume : Measure (Fin j → Phase)) (Prod.mk z ⁻¹' Bad) = 0 := by
    intro z
    have hset : Prod.mk z ⁻¹' Bad =
        ExtBad ∪ {y : Fin j → Phase | ∃ i : Fin k, ∃ l : Fin j,
          (z i).1 = (y l).1} := by
      ext y
      simp [Bad, CrossBad]
    rw [hset]
    exact measure_union_null (trkSupport_measure_ext_bad_zero j)
      (trkSupport_fin_cross_section_zero k j z)
  have hprod_null : ((volume : Measure (Fin k → Phase)).prod
        (volume : Measure (Fin j → Phase))) Bad = 0 :=
    MeasureTheory.Measure.measure_prod_null_of_ae_null hBad_meas
      (Filter.Eventually.of_forall hsec)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hprod_null] with p hp
  refine trkSupport_HkGen_append_ge_of_ne (g := g) (N := N) hg ?_ ?_
  · intro l l' hll' heq
    exact hp (Or.inl ⟨l, l', hll', heq⟩)
  · intro i l heq
    exact hp (Or.inr ⟨i, l, heq⟩)

/-- Almost-everywhere `𝔥_{k+j} ≥ 𝔥_k + ∑ |v_y|²` for the H3 energy. -/
lemma trkSupport_trkH3_Hk_append_ge_ae {φ : Pos → ℝ}
    (hφ : Interface.trkH3_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (k j : ℕ) :
    ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
        (volume : Measure (Fin j → Phase))),
      Interface.trkH3_Hk φ N k p.1 + (∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) ≤
        Interface.trkH3_Hk φ N (k + j) (Fin.append p.1 p.2) := by
  have h := trkSupport_HkGen_append_ge_ae
    (g := Interface.trkH3_g φ (Interface.trkH3_a N))
    (fun x hx => trkSupport_trkH3_g_nonneg hφ (trkSupport_trkH3_a_pos (by omega)) x hx) N k j
  simpa only [trkSupport_HkGen_eq_trkH3] using h

/-- Almost-everywhere `𝔥_{k+j} ≥ 𝔥_k + ∑ |v_y|²` for the H4 energy. -/
lemma trkSupport_trkH4_Hk_append_ge_ae {φ : Pos → ℝ}
    (hφ : Interface.trkH4_Mollifier φ) {N : ℕ} (hN : 2 ≤ N) (k j : ℕ) :
    ∀ᵐ p ∂((volume : Measure (Fin k → Phase)).prod
        (volume : Measure (Fin j → Phase))),
      Interface.trkH4_Hk φ N k p.1 + (∑ l : Fin j, ‖(p.2 l).2‖ ^ 2) ≤
        Interface.trkH4_Hk φ N (k + j) (Fin.append p.1 p.2) := by
  have h := trkSupport_HkGen_append_ge_ae
    (g := Interface.trkH4_g φ (Interface.trkH4_a N))
    (fun x hx => trkSupport_trkH4_g_nonneg hφ (trkSupport_trkH4_a_pos (by omega)) x hx) N k j
  simpa only [trkSupport_HkGen_eq_trkH4] using h

end VPFPChaos.Tracking.Support
