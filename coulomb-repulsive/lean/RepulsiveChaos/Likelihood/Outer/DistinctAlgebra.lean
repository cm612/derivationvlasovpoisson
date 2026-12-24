module
public import RepulsiveChaos.Likelihood.Outer.DistinctGram
public import RepulsiveChaos.Likelihood.Outer.DistinctColour

/-! A07: two-colour factorisation, with the repeated source removed. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

def outerSource {N : ℕ} (σ : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i => σ i = false)

noncomputable def outerDelta {N : ℕ} (I : Finset (Fin N))
    (U : Phase → Phase → Pos) (Z : Config N) (i : Fin N) : Pos :=
  ∑ k ∈ I.erase i, U (Z i) (Z k)

noncomputable def outerDistinctKernel {N : ℕ} (g U : Phase → Phase → Pos)
    (Z : Config N) (i j k : Fin N) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then inner ℝ (g (Z i) (Z j)) (U (Z i) (Z k)) else 0

noncomputable def outerFibreSum {N : ℕ} (σ : Fin N → Bool)
    (g U : Phase → Phase → Pos) (X Y : Config N) : ℝ :=
  ∑ j, if σ j then outerXi (outerSource σ) X g (outerDelta (outerSource σ) U X) (Y j) else 0

theorem outer_distinct_zero {N : ℕ} (g U : Phase → Phase → Pos) (Z : Config N) :
    ∀ i j k, i=j ∨ i=k ∨ j=k → outerDistinctKernel g U Z i j k = 0 := by
  intro i j k h
  rcases h with h|h|h <;> simp [outerDistinctKernel,h]

theorem outer_colourSum_eq_fibre {N : ℕ} (σ : Fin N → Bool)
    (g U : Phase → Phase → Pos) (X Y : Config N) :
    outerColourSum (outerDistinctKernel g U (outerMix σ X Y)) σ =
      outerFibreSum σ g U X Y := by
  unfold outerColourSum outerFibreSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hJ : σ j = true
  · simp only [hJ,if_true,true_and]
    unfold outerXi outerSource
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hI : σ i=false
    · rw [if_pos hI]
      have hij : i ≠ j := by intro he; subst he; simp [hJ] at hI
      simp only [hI,true_and]
      unfold outerDelta
      rw [inner_sum]
      have he : (Finset.univ.filter fun k => σ k = false).erase i =
          Finset.univ.filter (fun k => k ≠ i ∧ σ k = false) := by ext k; simp
      rw [he,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hK : σ k=false
      · have hjk : j ≠ k := by intro he; subst he; simp [hJ] at hK
        by_cases hik : i=k
        · simp [outerDistinctKernel,hK,hik]
        · simp [outerDistinctKernel,outerMix,hJ,hI,hK,hij,hik,hjk,Ne.symm hik]
      · simp [hK]
    · simp [hI]
  · simp [hJ]

theorem outer_delta_mix {N : ℕ} (σ : Fin N → Bool) (U : Phase → Phase → Pos)
    (X Y : Config N) {i : Fin N} (hi : σ i = false) :
    outerDelta (outerSource σ) U (outerMix σ X Y) i =
      outerDelta (outerSource σ) U X i := by
  unfold outerDelta
  apply Finset.sum_congr rfl
  intro k hk
  have hK : σ k = false := by
    have h := Finset.mem_of_mem_erase hk
    simpa [outerSource] using h
  simp [outerMix,hi,hK]

theorem outer_gram_source_mix {N : ℕ} (σ : Fin N → Bool) (H : Phase → Phase → ℝ)
    (X Y : Config N) {i : Fin N} (hi : σ i = false) :
    (∑ j ∈ outerSource σ, H (outerMix σ X Y i) (outerMix σ X Y j)) =
      ∑ j ∈ outerSource σ, H (X i) (X j) := by
  apply Finset.sum_congr rfl
  intro j hj
  have hJ : σ j=false := by simpa [outerSource] using hj
  simp [outerMix,hi,hJ]

/-- The all-colour absolute bound, used only on the small exceptional fraction. -/
theorem outer_colour_cap {N : ℕ} (σ : Fin N → Bool) (g U : Phase → Phase → Pos)
    (Z : Config N) {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hg : ∀ z w, ‖g z w‖ ≤ b) (hU : ∀ z w, ‖U z w‖ ≤ d) :
    |outerColourSum (outerDistinctKernel g U Z) σ| ≤ (N:ℝ)^3*b*d := by
  unfold outerColourSum
  have hpt (i j k : Fin N) :
      |(if σ j = true ∧ σ i = false ∧ σ k = false then outerDistinctKernel g U Z i j k else 0)| ≤ b*d := by
    unfold outerDistinctKernel
    split
    · split
      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg _ _) (hU _ _) (norm_nonneg _) hb)
      · rw [abs_zero]; positivity
    · rw [abs_zero]; positivity
  calc
    _ ≤ ∑ i, |∑ j, ∑ k, if σ j = true ∧ σ i = false ∧ σ k = false then outerDistinctKernel g U Z i j k else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, b*d := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hpt i j k)
    _ = _ := by simp; ring

end RepulsiveChaos
