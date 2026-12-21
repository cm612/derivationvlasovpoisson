module

public import CoulombCutoff.Long.S5Paths.PartnerPairAux
public import CoulombCutoff.Long.S5Paths.PartnerGridAux

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Time indicators used to select speed and radius bins preserve integrability. -/
theorem partner_intervalIntegrable_indicator {F : ℝ → ℝ} (hF : Continuous F)
    {P : Set ℝ} (hP : MeasurableSet P) (a b : ℝ) :
    IntervalIntegrable (P.indicator F) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hF.intervalIntegrable a b)).indicator hP)

/-- Sum nonnegative, possibly overlapping mask contributions. A cover suffices: the masks
need not form a partition or be disjoint at their endpoints. -/
theorem partner_mask_cover_sum {ι J : Type*} (A : Finset ι) (G : Finset J)
    {a b C : ℝ} (hab : a ≤ b) (F : ι → ℝ → ℝ) (P : J → ι → Set ℝ)
    (hnonneg : ∀ i ∈ A, ∀ t ∈ Set.Icc a b, 0 ≤ F i t)
    (hcover : ∀ i ∈ A, ∀ t ∈ Set.Icc a b, 0 < F i t → ∃ j ∈ G, t ∈ P j i)
    (hFin : ∀ i ∈ A, IntervalIntegrable (F i) volume a b)
    (hMask : ∀ i ∈ A, ∀ j ∈ G, IntervalIntegrable ((P j i).indicator (F i)) volume a b)
    (hbin : ∀ j ∈ G, (∑ i ∈ A, ∫ t in a..b, (P j i).indicator (F i) t) ≤ C) :
    (∑ i ∈ A, ∫ t in a..b, F i t) ≤ (G.card : ℝ) * C := by
  classical
  have hpn (i : ι) (hi : i ∈ A) (t : ℝ) (ht : t ∈ Set.Icc a b) (j : J) :
      0 ≤ (P j i).indicator (F i) t := by
    by_cases h : t ∈ P j i
    · simpa only [Set.indicator_of_mem h] using hnonneg i hi t ht
    · simp [Set.indicator_of_notMem h]
  have hpoint (i : ι) (hi : i ∈ A) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      F i t ≤ ∑ j ∈ G, (P j i).indicator (F i) t := by
    by_cases hp : 0 < F i t
    · obtain ⟨j, hj, hj'⟩ := hcover i hi t ht hp
      calc F i t = (P j i).indicator (F i) t := (Set.indicator_of_mem hj' (F i)).symm
           _ ≤ _ := Finset.single_le_sum (fun k _ => hpn i hi t ht k) hj
    · exact (le_of_not_gt hp).trans (Finset.sum_nonneg (fun j _ => hpn i hi t ht j))
  have hi (i : ι) (hiA : i ∈ A) :
      (∫ t in a..b, F i t) ≤ ∑ j ∈ G, ∫ t in a..b, (P j i).indicator (F i) t := by
    rw [← intervalIntegral.integral_finsetSum (fun j hj => hMask i hiA j hj)]
    apply intervalIntegral.integral_mono_on hab (hFin i hiA) _ (hpoint i hiA)
    rw [← show (∑ j ∈ G, (P j i).indicator (F i)) =
      (fun x => ∑ j ∈ G, (P j i).indicator (F i) x) by funext x; simp [Finset.sum_apply]]
    exact IntervalIntegrable.sum G (fun j hj => hMask i hiA j hj)
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ G, ∫ t in a..b, (P j i).indicator (F i) t :=
      Finset.sum_le_sum hi
    _ = ∑ j ∈ G, ∑ i ∈ A, ∫ t in a..b, (P j i).indicator (F i) t := Finset.sum_comm
    _ ≤ ∑ _j ∈ G, C := Finset.sum_le_sum hbin
    _ = _ := by simp [nsmul_eq_mul]

/-- Sum nonnegative, possibly overlapping mask contributions. A cover suffices: the masks
need not form a partition or be disjoint at their endpoints. -/
theorem partner_mask_cover_sum_weighted {ι J : Type*} (A : Finset ι) (G : Finset J)
    {a b : ℝ} (hab : a ≤ b) (C : J → ℝ) (F : ι → ℝ → ℝ) (P : J → ι → Set ℝ)
    (hnonneg : ∀ i ∈ A, ∀ t ∈ Set.Icc a b, 0 ≤ F i t)
    (hcover : ∀ i ∈ A, ∀ t ∈ Set.Icc a b, 0 < F i t → ∃ j ∈ G, t ∈ P j i)
    (hFin : ∀ i ∈ A, IntervalIntegrable (F i) volume a b)
    (hMask : ∀ i ∈ A, ∀ j ∈ G, IntervalIntegrable ((P j i).indicator (F i)) volume a b)
    (hbin : ∀ j ∈ G, (∑ i ∈ A, ∫ t in a..b, (P j i).indicator (F i) t) ≤ C j) :
    (∑ i ∈ A, ∫ t in a..b, F i t) ≤ ∑ j ∈ G, C j := by
  classical
  have hpn (i : ι) (hi : i ∈ A) (t : ℝ) (ht : t ∈ Set.Icc a b) (j : J) :
      0 ≤ (P j i).indicator (F i) t := by
    by_cases h : t ∈ P j i
    · simpa only [Set.indicator_of_mem h] using hnonneg i hi t ht
    · simp [Set.indicator_of_notMem h]
  have hpoint (i : ι) (hi : i ∈ A) (t : ℝ) (ht : t ∈ Set.Icc a b) :
      F i t ≤ ∑ j ∈ G, (P j i).indicator (F i) t := by
    by_cases hp : 0 < F i t
    · obtain ⟨j, hj, hj'⟩ := hcover i hi t ht hp
      calc F i t = (P j i).indicator (F i) t := (Set.indicator_of_mem hj' (F i)).symm
           _ ≤ _ := Finset.single_le_sum (fun k _ => hpn i hi t ht k) hj
    · exact (le_of_not_gt hp).trans (Finset.sum_nonneg (fun j _ => hpn i hi t ht j))
  have hi (i : ι) (hiA : i ∈ A) :
      (∫ t in a..b, F i t) ≤ ∑ j ∈ G, ∫ t in a..b, (P j i).indicator (F i) t := by
    rw [← intervalIntegral.integral_finsetSum (fun j hj => hMask i hiA j hj)]
    apply intervalIntegral.integral_mono_on hab (hFin i hiA) _ (hpoint i hiA)
    rw [← show (∑ j ∈ G, (P j i).indicator (F i)) =
      (fun x => ∑ j ∈ G, (P j i).indicator (F i) x) by funext x; simp [Finset.sum_apply]]
    exact IntervalIntegrable.sum G (fun j hj => hMask i hiA j hj)
  calc
    _ ≤ ∑ i ∈ A, ∑ j ∈ G, ∫ t in a..b, (P j i).indicator (F i) t :=
      Finset.sum_le_sum hi
    _ = ∑ j ∈ G, ∑ i ∈ A, ∫ t in a..b, (P j i).indicator (F i) t := Finset.sum_comm
    _ ≤ ∑ j ∈ G, C j := Finset.sum_le_sum hbin

end CoulombCutoff
