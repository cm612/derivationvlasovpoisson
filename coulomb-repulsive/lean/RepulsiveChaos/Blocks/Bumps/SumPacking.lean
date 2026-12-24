module
public import RepulsiveChaos.Stress.Rest.Removable.Defs

/-! # Part BE, packing of `1`-separated points in a phase ball (BS11). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

theorem norm_fst_le_phase (w : Phase) : ‖w.1‖ ≤ phaseEuclideanNorm w := by
  unfold phaseEuclideanNorm
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  nlinarith [sq_nonneg ‖w.2‖]

theorem norm_snd_le_phase (w : Phase) : ‖w.2‖ ≤ phaseEuclideanNorm w := by
  unfold phaseEuclideanNorm
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  nlinarith [sq_nonneg ‖w.1‖]

/-- Euclidean norm of a vector of `Pos` in coordinates. -/
theorem pos_norm_sq_eq (v : Pos) : ‖v‖^2 = ∑ k : Fin 3, (v k)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- (BS11) Packing in the phase space: `1`-separated points in a ball of radius `20` have cardinality `≤ K`. -/
theorem phase_packing : ∃ K : ℕ, ∀ (S : Finset Phase) (c : Phase),
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ phaseEuclideanNorm (x - y)) →
    (∀ x ∈ S, phaseEuclideanNorm (x - c) ≤ 20) → S.card ≤ K := by
  refine ⟨121^6, fun S c hsep hball => ?_⟩
  let cell : Phase → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun x => (fun k => ⌊3 * x.1 k⌋, fun k => ⌊3 * x.2 k⌋)
  let T : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
    (Fintype.piFinset fun k => Finset.Icc (⌊3 * c.1 k⌋ - 60) (⌊3 * c.1 k⌋ + 60)) ×ˢ
      (Fintype.piFinset fun k => Finset.Icc (⌊3 * c.2 k⌋ - 60) (⌊3 * c.2 k⌋ + 60))
  have hT : T.card = 121^6 := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Int.card_Icc,
      Fintype.card_fin]
    have h1 : ∀ z : ℤ, (z + 60 + 1 - (z - 60)).toNat = 121 := by
      intro z; omega
    simp only [h1]
    norm_num
  -- coordinates of points of `S` lie in the boxes
  have hmaps : ∀ x ∈ S, cell x ∈ T := by
    intro x hx
    have hx' := hball x hx
    have hn1 : ‖(x - c).1‖ ≤ 20 := (norm_fst_le_phase _).trans hx'
    have hn2 : ‖(x - c).2‖ ≤ 20 := (norm_snd_le_phase _).trans hx'
    simp only [T, cell, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro k
      have hk : |x.1 k - c.1 k| ≤ 20 := by
        have := PiLp.norm_apply_le (x - c).1 k
        rw [Real.norm_eq_abs] at this
        simpa [PiLp.sub_apply] using this.trans hn1
      have h1 : (⌊3 * c.1 k⌋ : ℝ) ≤ 3 * c.1 k := Int.floor_le _
      have h2 : 3 * c.1 k < ⌊3 * c.1 k⌋ + 1 := Int.lt_floor_add_one _
      have hab := abs_le.1 hk
      constructor
      · exact Int.le_floor.2 (by push_cast; linarith)
      · have : ⌊3 * x.1 k⌋ < ⌊3 * c.1 k⌋ + 61 := Int.floor_lt.2 (by push_cast; linarith)
        omega
    · intro k
      have hk : |x.2 k - c.2 k| ≤ 20 := by
        have := PiLp.norm_apply_le (x - c).2 k
        rw [Real.norm_eq_abs] at this
        simpa [PiLp.sub_apply] using this.trans hn2
      have h1 : (⌊3 * c.2 k⌋ : ℝ) ≤ 3 * c.2 k := Int.floor_le _
      have h2 : 3 * c.2 k < ⌊3 * c.2 k⌋ + 1 := Int.lt_floor_add_one _
      have hab := abs_le.1 hk
      constructor
      · exact Int.le_floor.2 (by push_cast; linarith)
      · have : ⌊3 * x.2 k⌋ < ⌊3 * c.2 k⌋ + 61 := Int.floor_lt.2 (by push_cast; linarith)
        omega
  have hinj : Set.InjOn cell S := by
    intro x hx y hy hxy
    by_contra hne
    have hsep' := hsep x hx y hy hne
    have hc1 : cell x = cell y := hxy
    simp only [cell, Prod.mk.injEq] at hc1
    obtain ⟨h1, h2⟩ := hc1
    have hd1 : ∀ k, (x.1 k - y.1 k)^2 < 1/9 := by
      intro k
      have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h1 k)
      have h3 : |x.1 k - y.1 k| < 1/3 := by
        have h5 : |3 * x.1 k - 3 * y.1 k| < 1 := this
        have h6 : 3 * x.1 k - 3 * y.1 k = 3 * (x.1 k - y.1 k) := by ring
        rw [h6, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h5
        linarith
      have h4 : |x.1 k - y.1 k| ^ 2 < (1/3)^2 := by
        apply pow_lt_pow_left₀ h3 (abs_nonneg _) (by norm_num)
      rw [sq_abs] at h4; linarith
    have hd2 : ∀ k, (x.2 k - y.2 k)^2 < 1/9 := by
      intro k
      have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h2 k)
      have h3 : |x.2 k - y.2 k| < 1/3 := by
        have h5 : |3 * x.2 k - 3 * y.2 k| < 1 := this
        have h6 : 3 * x.2 k - 3 * y.2 k = 3 * (x.2 k - y.2 k) := by ring
        rw [h6, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at h5
        linarith
      have h4 : |x.2 k - y.2 k| ^ 2 < (1/3)^2 := by
        apply pow_lt_pow_left₀ h3 (abs_nonneg _) (by norm_num)
      rw [sq_abs] at h4; linarith
    have s1 : ∑ k : Fin 3, (x.1 k - y.1 k)^2 < ∑ k : Fin 3, (1/9:ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hd1 k)
    have s2 : ∑ k : Fin 3, (x.2 k - y.2 k)^2 < ∑ k : Fin 3, (1/9:ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hd2 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
    have hn : phaseEuclideanNorm (x - y) ^ 2 = ‖(x - y).1‖^2 + ‖(x - y).2‖^2 := by
      unfold phaseEuclideanNorm
      rw [Real.sq_sqrt (by positivity)]
    have e1 : ‖(x - y).1‖^2 = ∑ k : Fin 3, (x.1 k - y.1 k)^2 := by
      rw [pos_norm_sq_eq]; simp [PiLp.sub_apply]
    have e2 : ‖(x - y).2‖^2 = ∑ k : Fin 3, (x.2 k - y.2 k)^2 := by
      rw [pos_norm_sq_eq]; simp [PiLp.sub_apply]
    nlinarith
  exact (by
    have := Finset.card_le_card_of_injOn cell (s := S) (t := T) hmaps (fun x hx y hy h => hinj hx hy h)
    rw [hT] at this
    exact this)

end RepulsiveChaos.BlockTestSplit
