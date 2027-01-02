module

public import VPFPChaos.Tracking.H2.Close.DynTimeCells

/-!
# H2 closing, step A3: mesh sums of the cell integrands

Uniform mesh `s = a 0 < … < a n = r` on `[s, r]`, the step functions `Hn` and `Kn` taking the
value of the cell containing `q`, and the identity turning the sum of cell integrals into one
`q`-integral. The joint measurability of `A` in `(time, sample)` is also proved here.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Joint measurability of the killing integral in `(time, sample)`. -/
theorem trkH2c_meas_A {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) (hcb : ∀ u p, |c u p| ≤ Cc)
    {ζ : Samp U N → ℝ≥0∞} {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t)) :
    Measurable fun x : ℝ × Samp U N => A x.1.toNNReal x.2 := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (i : ℝ) (p : Samp U N) => A i.toNNReal p) (fun p => ?_) (fun i => ?_)
  · refine (LipschitzWith.of_dist_le_mul (K := ⟨|Cc|, abs_nonneg _⟩) fun i j => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    have h1 := trkH2c_A_lip hcm hcb hAdef p j.toNNReal i.toNNReal
    have h2 : |(i.toNNReal : ℝ) - (j.toNNReal : ℝ)| ≤ |i - j| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    calc |A i.toNNReal p - A j.toNNReal p| ≤ Cc * |(i.toNNReal : ℝ) - (j.toNNReal : ℝ)| := h1
      _ ≤ |Cc| * |i - j| := by
        have hh : Cc * |(i.toNNReal : ℝ) - (j.toNNReal : ℝ)| ≤ |Cc| * |(i.toNNReal : ℝ) - (j.toNNReal : ℝ)| :=
          mul_le_mul_of_nonneg_right (le_abs_self Cc) (abs_nonneg _)
        exact hh.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = |Cc| * |i - j| := rfl
  · exact (hAad i.toNNReal).mono (filt_le _) le_rfl

/-- Mesh points on the real line. -/
noncomputable def trkH2c_pt (s r : ℝ≥0) (n m : ℕ) : ℝ := ((mesh s r n m : ℝ≥0) : ℝ)

theorem trkH2c_pt_zero (s r : ℝ≥0) (n : ℕ) : trkH2c_pt s r n 0 = s := by
  simp [trkH2c_pt, mesh_zero]

theorem trkH2c_pt_last (s r : ℝ≥0) {n : ℕ} (hn : 0 < n) (hsr : s ≤ r) :
    trkH2c_pt s r n n = r := by
  simp [trkH2c_pt, mesh_last s r hn hsr]

theorem trkH2c_pt_mono (s r : ℝ≥0) {n : ℕ} (hn : 0 < n) (hsr : s ≤ r) :
    Monotone (trkH2c_pt s r n) :=
  monotone_nat_of_le_succ fun m => by
    unfold trkH2c_pt
    rw [mesh_step s r hn hsr m]
    exact NNReal.coe_le_coe.2 le_self_add

/-- Step function `Hn`: on the cell `(a m, a (m+1)]` it is the generator cell integrand with the
test frozen at the left endpoint. -/
noncomputable def trkH2c_Hn {k : ℕ} (σ : ℝ) (Ψ : ℝ≥0 → (Fin k → Phase) → ℝ)
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (c : ℝ≥0 → Samp U N → ℝ) (A : ℝ≥0 → Samp U N → ℝ)
    (s r : ℝ≥0) (n : ℕ) (q : ℝ) (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range n, if q ∈ Ioc (trkH2c_pt s r n m) (trkH2c_pt s r n (m + 1)) then
    trkH2c_cellG σ (Ψ (mesh s r n m)) ζ Z b c A q p else 0

/-- Step function `Kn`: on the cell `(a m, a (m+1)]` it is the derivative cell integrand gated at
the right endpoint `a (m+1)`. -/
noncomputable def trkH2c_Kn {k : ℕ} (t : ℝ≥0) (Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ)
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ)
    (s r : ℝ≥0) (n : ℕ) (q : ℝ) (p : Samp U N) : ℝ :=
  ∑ m ∈ Finset.range n, if q ∈ Ioc (trkH2c_pt s r n m) (trkH2c_pt s r n (m + 1)) then
    trkH2c_cellK t Ψ' ζ Z A (mesh s r n (m + 1)) q p else 0

/-- Only the cell containing `q` contributes to a sum of indicator cells. -/
theorem trkH2c_sum_ind (a : ℕ → ℝ) (ha : Monotone a) (g : ℕ → ℝ → Samp U N → ℝ) (n j : ℕ)
    (hj : j < n) (q : ℝ) (p : Samp U N) (hq : a j < q) (hq' : q ≤ a (j + 1)) :
    ∑ m ∈ Finset.range n, (if q ∈ Ioc (a m) (a (m + 1)) then g m q p else 0) = g j q p := by
  rw [Finset.sum_eq_single j]
  · exact if_pos ⟨hq, hq'⟩
  · intro m _ hne
    rw [if_neg]
    intro hmem
    rcases lt_or_gt_of_ne hne with h | h
    · have := ha (by omega : m + 1 ≤ j)
      linarith [hmem.2]
    · have := ha (by omega : j + 1 ≤ m)
      linarith [hmem.1]
  · intro hj'
    exact absurd (Finset.mem_range.2 hj) hj'

/-- The sum of cell integrals of `f j` equals the integral over `[a 0, a n]` of the step function
`G` whose restriction to each cell is `f j`, integrated against a finite measure. -/
theorem trkH2c_cell_sum (μ : Measure (Samp U N)) [IsFiniteMeasure μ] (a : ℕ → ℝ)
    (ha : Monotone a) (n : ℕ) (G : ℝ → Samp U N → ℝ) (f : ℕ → ℝ → Samp U N → ℝ)
    (hGi : ∀ p, IntervalIntegrable (fun q => G q p) volume (a 0) (a n))
    (hcell : ∀ j < n, ∀ q p, a j < q → q ≤ a (j + 1) → G q p = f j q p)
    (hXi : ∀ j < n, Integrable (fun p => ∫ q in a j..a (j + 1), f j q p) μ) :
    ∑ j ∈ Finset.range n, ∫ p, (∫ q in a j..a (j + 1), f j q p) ∂μ
      = ∫ p, (∫ q in a 0..a n, G q p) ∂μ := by
  have hsplit : ∀ p, ∫ q in a 0..a n, G q p = ∑ j ∈ Finset.range n, ∫ q in a j..a (j + 1), f j q p := by
    intro p
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun q => G q p) (a := a) (n := n) (fun j hj => by
        refine (hGi p).mono_set (Set.uIcc_subset_uIcc ?_ ?_)
        · exact Set.mem_uIcc.2 (Or.inl ⟨ha (Nat.zero_le _), ha (by omega)⟩)
        · exact Set.mem_uIcc.2 (Or.inl ⟨ha (Nat.zero_le _), ha (by omega)⟩))
    rw [← hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun q hq => ?_)
    rw [Set.uIoc_of_le (ha (by omega : j ≤ j + 1))] at hq
    exact hcell j hj' q p hq.1 hq.2
  calc ∑ j ∈ Finset.range n, ∫ p, (∫ q in a j..a (j + 1), f j q p) ∂μ
      = ∫ p, ∑ j ∈ Finset.range n, (∫ q in a j..a (j + 1), f j q p) ∂μ :=
        (MeasureTheory.integral_finsetSum _ fun j hj => hXi j (Finset.mem_range.1 hj)).symm
    _ = ∫ p, (∫ q in a 0..a n, G q p) ∂μ := by
        congr 1
        funext p
        exact (hsplit p).symm

end VPFPChaos.Tracking.H2.Close
