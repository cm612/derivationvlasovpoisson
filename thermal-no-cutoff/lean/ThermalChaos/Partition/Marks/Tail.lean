module
public import ThermalChaos.Partition.Defs
public import ThermalChaos.Setting.Equilibrium

/-! Gate E2b, block P, FM1-FM2.  Tail of a marked array: the last `N - k` coordinates are i.i.d. `mu`
under `markedLaw`, and the centred sum `Bkernel` splits into the tail part and the pairs with a mark. -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- Last `N - k` coordinates of an array (the non-prescribed ones). -/
def tail {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (X : Fin N → α) : Fin (N - k) → α :=
  fun i => X ⟨k + i.1, by have := i.2; omega⟩

theorem measurable_tail {α : Type*} [MeasurableSpace α] {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    Measurable (tail (α := α) (N := N) k hk) :=
  measurable_pi_iff.2 (fun _ => measurable_pi_apply _)

/-- Index shift `i ↦ k + i` from `Fin (N - k)` into `Fin N`. -/
def shiftFin {N : ℕ} (k : ℕ) (hk : k ≤ N) (i : Fin (N - k)) : Fin N :=
  ⟨k + i.1, by have := i.2; omega⟩

theorem shiftFin_injective {N : ℕ} (k : ℕ) (hk : k ≤ N) : Function.Injective (shiftFin k hk) := by
  intro a b hab
  exact Fin.ext (by have := congrArg Fin.val hab; simp only [shiftFin] at this; omega)

/-- Sum or product over `Fin N` whose terms vanish (resp. equal `1`) below `k` reduces to the shifted
indices `k, ..., N-1`. -/
@[to_additive]
theorem prod_shift {M : Type*} [CommMonoid M] {N : ℕ} (k : ℕ) (hk : k ≤ N) (F : Fin N → M)
    (hF : ∀ i : Fin N, (i : ℕ) < k → F i = 1) :
    ∏ i : Fin N, F i = ∏ i : Fin (N - k), F (shiftFin k hk i) := by
  have h1 : ∏ i ∈ Finset.univ.image (shiftFin k hk), F i = ∏ i : Fin N, F i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    apply hF
    by_contra hlt
    push_neg at hlt
    exact hi (Finset.mem_image.2 ⟨⟨i - k, by omega⟩, Finset.mem_univ _,
      Fin.ext (by simp only [shiftFin]; omega)⟩)
  rw [← h1, Finset.prod_image (fun a _ b _ hab => shiftFin_injective k hk hab)]

theorem image_shift_Ioi {N : ℕ} (k : ℕ) (hk : k ≤ N) (i : Fin (N - k)) :
    (Finset.Ioi i).image (shiftFin k hk) = Finset.Ioi (shiftFin k hk i) := by
  ext j
  simp only [Finset.mem_image, Finset.mem_Ioi, Fin.lt_def]
  constructor
  · rintro ⟨j', hj', rfl⟩
    simp only [shiftFin] at hj' ⊢
    omega
  · intro hj
    simp only [shiftFin] at hj
    refine ⟨⟨(j : ℕ) - k, by have := j.2; omega⟩, ?_, ?_⟩
    · simp only [shiftFin]; omega
    · exact Fin.ext (by simp only [shiftFin]; omega)

/-- FM1.  The last `N-k` coordinates of `markedLaw` are i.i.d. `mu`
(`Measure.pi_eq` on boxes: the preimage of a box is a box whose factors are `univ` below `k`). -/
theorem fm_tail_law (g : Geometry) (Cρ : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    {N : ℕ} (k : ℕ) (hk : k ≤ N) (x : Fin N → Position g) :
    (markedLaw g ρ k x).map (tail k hk) = Measure.pi (fun _ : Fin (N - k) => mu g ρ) := by
  haveI := mu_probability g Cρ ρ hρ
  haveI : ∀ i : Fin N, IsProbabilityMeasure
      (if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ) := fun i => by
    split_ifs <;> infer_instance
  have hmeas : Measurable (tail (α := Position g) k hk) := measurable_tail k hk
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  set t : Fin N → Set (Position g) := fun i => if h : k ≤ (i : ℕ) then s ⟨i - k, by omega⟩ else univ
    with ht
  have key : ∀ i : Fin (N - k), t (shiftFin k hk i) = s i := by
    intro i
    have hh : k ≤ ((shiftFin k hk i : Fin N) : ℕ) := by simp [shiftFin]
    simp only [ht, dif_pos hh]
    congr 1
    exact Fin.ext (by simp [shiftFin])
  have hpre : tail k hk ⁻¹' (univ.pi s) = univ.pi t := by
    ext X
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hX i
      by_cases h : k ≤ (i : ℕ)
      · have e : tail k hk X ⟨(i : ℕ) - k, by omega⟩ = X i :=
          congrArg X (Fin.ext (by simp only [tail]; omega))
        have h2 := hX ⟨(i : ℕ) - k, by omega⟩
        rw [e] at h2
        have h3 : t i = s ⟨(i : ℕ) - k, by omega⟩ := by simp only [ht, dif_pos h]
        rw [h3]
        exact h2
      · have h3 : t i = univ := by simp only [ht, dif_neg h]
        rw [h3]; exact mem_univ _
    · intro hX i
      have h1 := hX (shiftFin k hk i)
      rw [key i] at h1
      exact h1
  have hF : ∀ i : Fin N, (i : ℕ) < k →
      (if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ) (t i) = 1 := by
    intro i hi
    have h3 : t i = univ := by simp only [ht, dif_neg (not_le.2 hi)]
    simp only [hi, if_true, h3]
    exact measure_univ
  rw [hpre]
  unfold markedLaw
  rw [Measure.pi_pi, prod_shift k hk _ hF]
  apply Finset.prod_congr rfl
  intro i _
  have hn : ¬ ((shiftFin k hk i : Fin N) : ℕ) < k := by simp [shiftFin]
  simp only [hn, if_false, key]

/-- FM2.  Pure combinatorics, any kernel and measure: the centred sum splits into the pairs of
two free indices (`≥ k`) and the pairs with at least one mark `i < k` (`i < j`). -/
theorem fm_bkernel_tail {α : Type*} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ)
    {N : ℕ} (k : ℕ) (hk : k ≤ N) (X : Fin N → α) :
    Bkernel ν h N X = Bkernel ν h N (tail k hk X) +
      q N * ∑ i : Fin N, if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0 := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) =
      (if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) +
      (if k ≤ (i : ℕ) then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · simp [hi, not_le.2 hi]
    · simp [hi, not_lt.1 hi]
  have hT : ∑ i : Fin N, (if k ≤ (i : ℕ) then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) =
      ∑ i' : Fin (N - k), ∑ j' ∈ Finset.Ioi i', centered ν h (tail k hk X i') (tail k hk X j') := by
    rw [sum_shift k hk (fun i : Fin N =>
      if k ≤ (i : ℕ) then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0)
      (fun i hi => if_neg (not_le.2 hi))]
    apply Finset.sum_congr rfl
    intro i' _
    have hh : k ≤ ((shiftFin k hk i' : Fin N) : ℕ) := by simp [shiftFin]
    simp only [hh, ite_true]
    rw [← image_shift_Ioi k hk i', Finset.sum_image (fun a _ b _ hab => shiftFin_injective k hk hab)]
    rfl
  unfold Bkernel
  rw [← mul_add]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hT, add_comm]

end ThermalChaos.PartitionProofs
