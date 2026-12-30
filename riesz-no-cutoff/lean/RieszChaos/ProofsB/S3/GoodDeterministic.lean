module

public import RieszChaos.ProofsB.S3.GoodRowBounds

/-!
# Deterministic tools for `eq:good`

Omission comparison of the row sums, the complement of the omitted index
set (at most two labels), the decomposition of the omitted force process,
the deterministic bound and interval integrability of the force integrand,
and the membership of mesh points in `[0,h]`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma predictionOmitIndex_subset_erase {N : ℕ} (i j k : Fin N) :
    predictionOmitIndex i j k ⊆ Finset.univ.erase i := by
  intro l hl
  rw [mem_predictionOmitIndex] at hl
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact hl.1

/-- Omitting more labels can only decrease the sum of the nonnegative
row majorants `H^l_{ik}`. -/
lemma predictionHSum_le_full (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j k : Fin N) (Z : Config N)
    (hN : 1 ≤ N) (hl : 0 < lval) :
    predictionHSum row N lval Φ s i j k Z ≤
      predictionHSum row N lval Φ s i i i Z := by
  rw [predictionHSum, predictionHSum, predictionOmitIndex_self]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact predictionOmitIndex_subset_erase i j k
  · intro l hlmem hnot
    exact predictionHPair_nonneg row hN hl Φ s (Z i) (Z l)

/-- The complement of an omitted-pair index set inside `univ.erase i` has
at most two elements. -/
lemma card_sdiff_omit_le_two {N : ℕ} (i j k : Fin N) :
    (Finset.univ.erase i \ predictionOmitIndex i j k).card ≤ 2 := by
  have hsub : Finset.univ.erase i \ predictionOmitIndex i j k ⊆
      ({j, k} : Finset (Fin N)) := by
    intro l hl
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      mem_predictionOmitIndex] at hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push_neg at h
    exact hl.2 ⟨hl.1, h.1, h.2⟩
  calc (Finset.univ.erase i \ predictionOmitIndex i j k).card
      ≤ ({j, k} : Finset (Fin N)).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      calc ({j, k} : Finset (Fin N)).card ≤ ({k} : Finset (Fin N)).card + 1 :=
            Finset.card_insert_le j {k}
        _ = 2 := by simp

/-- Difference between the omitted and the full force process. -/
lemma predictionForceProcess_sub_full_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (lval : ℝ) (i j k : Fin N)
    (Z : Config N) :
    predictionForceProcess α T χ f row flow s N lval i j k u Z -
        predictionForceProcess α T χ f row flow s N lval i i i u Z =
      -∑ l ∈ (Finset.univ.erase i \ predictionOmitIndex i j k),
          predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l) := by
  have hdec1 := predictionForceProcess_eq hα hbase.toC2 hχ row flow hbase.hT
    hs hu hrow hN lval i j k Z
  have hdec2 := predictionForceProcess_eq hα hbase.toC2 hχ row flow hbase.hT
    hs hu hrow hN lval i i i Z
  rw [hdec1, hdec2, predictionOmitIndex_self]
  have hsub : predictionOmitIndex (N := N) i j k ⊆ Finset.univ.erase i :=
    predictionOmitIndex_subset_erase i j k
  have hsd := Finset.sum_sdiff (s₁ := predictionOmitIndex (N := N) i j k)
    (s₂ := Finset.univ.erase i)
    (f := fun l => predictionForcePair α χ row N lval flow.Φ s u (Z i) (Z l)) hsub
  rw [← hsd]
  abel

/-- Pointwise bound on the full-row force integrand on `[0,h]`. -/
lemma predictionForceIntegrand_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hbase : BaseProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hr : r ∈ Set.Icc (0 : ℝ) (signH row N))
    (i : Fin N) (Z : Config N) {lval CQ CE : ℝ} (hl : 0 < lval) (hCQ : 0 ≤ CQ)
    (hCE0 : 0 ≤ CE)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ CQ * lval ^ (-2 : ℝ))
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE) :
    ‖predictionForceIntegrand α T χ f row flow s N lval i i i r Z‖ ≤
      CQ * lval ^ (-2 : ℝ) + CE := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hr1 : r ≤ 1 := le_trans hr.2 hh1
  have hsr : s + r ∈ profileTimeInterval T :=
    s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP : 0 ≤ CQ * lval ^ (-2 : ℝ) :=
    mul_nonneg hCQ (Real.rpow_nonneg hl.le _)
  have hsum_bound : ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z‖ ≤
      CQ * lval ^ (-2 : ℝ) := by
    unfold predictionForceSum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnormsum : ‖∑ l ∈ predictionOmitIndex (N := N) i i i,
        predictionQ α χ row N lval
          (position (independentRel flow.Φ s r (Z i) (Z l)))
          (velocity (independentRel flow.Φ s r (Z i) (Z l)))‖ ≤
        ∑ l ∈ predictionOmitIndex (N := N) i i i, CQ * lval ^ (-2 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum fun l hl => hQb _ _
    calc (1 / (N : ℝ)) * ‖∑ l ∈ predictionOmitIndex (N := N) i i i,
          predictionQ α χ row N lval
            (position (independentRel flow.Φ s r (Z i) (Z l)))
            (velocity (independentRel flow.Φ s r (Z i) (Z l)))‖
        ≤ (1 / (N : ℝ)) * ∑ l ∈ predictionOmitIndex (N := N) i i i,
            CQ * lval ^ (-2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hnormsum (by positivity)
      _ = (1 / (N : ℝ)) * (((N - 1 : ℕ) : ℝ) * (CQ * lval ^ (-2 : ℝ))) := by
          rw [Finset.sum_const, predictionOmitIndex_self,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ CQ * lval ^ (-2 : ℝ) := by
          have hratio : (1 / (N : ℝ)) * ((N - 1 : ℕ) : ℝ) ≤ 1 := by
            have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub hN]; simp
            rw [hcast]
            calc (1 / (N : ℝ)) * ((N : ℝ) - 1) = ((N : ℝ) - 1) / (N : ℝ) := by ring
              _ ≤ 1 := (div_le_one hNpos).mpr (by linarith)
          calc (1 / (N : ℝ)) * (((N - 1 : ℕ) : ℝ) * (CQ * lval ^ (-2 : ℝ)))
              = ((1 / (N : ℝ)) * ((N - 1 : ℕ) : ℝ)) * (CQ * lval ^ (-2 : ℝ)) := by ring
            _ ≤ 1 * (CQ * lval ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_right hratio hP
            _ = CQ * lval ^ (-2 : ℝ) := one_mul _
  have hfield_bound : ‖profileRieszField α T f
      (s + r, position (independentPath flow.Φ s r (Z i)))‖ ≤ CE := by
    rw [profileRieszField_eq_of_mem (p := (s + r,
      position (independentPath flow.Φ s r (Z i)))) hsr]
    exact hCE (s + r) hsr _
  have hint : predictionForceIntegrand α T χ f row flow s N lval i i i r Z =
      predictionForceSum α χ row N lval flow.Φ s i i i r Z -
        profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i))) := by
    simp [predictionForceIntegrand, hsr]
  rw [hint]
  calc ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z -
          profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i)))‖
      ≤ ‖predictionForceSum α χ row N lval flow.Φ s i i i r Z‖ +
          ‖profileRieszField α T f (s + r, position (independentPath flow.Φ s r (Z i)))‖ :=
        norm_sub_le _ _
    _ ≤ CQ * lval ^ (-2 : ℝ) + CE := add_le_add hsum_bound hfield_bound

/-- Interval integrability of the full-row force integrand on subintervals
of `[0,h]`. -/
lemma predictionForceIntegrand_intervalIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i : Fin N) (Z : Config N) {lval CQ CE : ℝ} (hl : 0 < lval) (hCQ : 0 ≤ CQ)
    (hCE0 : 0 ≤ CE)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ CQ * lval ^ (-2 : ℝ))
    (hCE : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ CE)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (signH row N))
    (hb : b ∈ Set.Icc (0 : ℝ) (signH row N)) :
    IntervalIntegrable
      (fun r : ℝ => predictionForceIntegrand α T χ f row flow s N lval i i i r Z)
      volume a b := by
  have hjmeas := measurable_predictionForceIntegrand
    (α := α) (T := T) (f := f) (χ := χ) hα hbase.toC2 hχ row flow s N lval i i i
  have hmeas : Measurable (fun r : ℝ =>
      predictionForceIntegrand α T χ f row flow s N lval i i i r Z) := by
    have hpairm : Measurable (fun r : ℝ => (r, Z)) :=
      measurable_id.prodMk measurable_const
    exact hjmeas.comp hpairm
  have hbound : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖predictionForceIntegrand α T χ f row flow s N lval i i i r Z‖ ≤
        CQ * lval ^ (-2 : ℝ) + CE :=
    fun r hr => predictionForceIntegrand_norm_le hbase row hrow hN hs hr i Z
      hl hCQ hCE0 hQb hCE
  have hCb : 0 ≤ CQ * lval ^ (-2 : ℝ) + CE := by
    have hp : 0 ≤ lval ^ (-2 : ℝ) := Real.rpow_nonneg hl.le _
    positivity
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      Real.isFiniteMeasure_restrict_Ioc a b
    refine Integrable.of_bound ?_ (CQ * lval ^ (-2 : ℝ) + CE) ?_
    · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbound r ⟨le_trans ha.1 (le_of_lt hr.1), le_trans hr.2 hb.2⟩
  · have hInt : IntervalIntegrable
        (fun r : ℝ => predictionForceIntegrand α T χ f row flow s N lval i i i r Z)
        volume b a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hba]
      haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc b a)) :=
        Real.isFiniteMeasure_restrict_Ioc b a
      refine Integrable.of_bound ?_ (CQ * lval ^ (-2 : ℝ) + CE) ?_
      · exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hbound r ⟨le_trans hb.1 (le_of_lt hr.1), le_trans hr.2 ha.2⟩
    exact hInt.symm

/-- Mesh points of the uniform mesh with `M` cells lie in `[0,h]`. -/
lemma mesh_point_mem {h : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    (m : Fin (M + 1)) :
    ((m : ℕ) : ℝ) * h / (M : ℝ) ∈ Set.Icc (0 : ℝ) h := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hm_le_M : (m : ℕ) ≤ M := Nat.lt_succ_iff.mp m.isLt
  constructor
  · positivity
  · rw [div_le_iff₀ hMpos]
    calc ((m : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_M) hh.le
      _ = h * M := by ring

end RieszChaos
