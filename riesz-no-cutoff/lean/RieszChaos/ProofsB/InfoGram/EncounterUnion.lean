module

public import RieszChaos.Proofs.TbGrid4

/-! # Count disjoint crossing windows without fixing velocities -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped ENNReal

/-- The union of clock-separated crossing boxes has mass at least
`c t r² / 32`. Its set can depend on both crossing velocities. -/
theorem infoGram_encounter_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℝ → Set Ω) (sep : ℝ → Ω → ℝ) {t r c : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hr64 : r ≤ t/64) (hc : 0 ≤ c)
    (hM : ∀ σ ∈ Icc (t/4) (3*t/4), MeasurableSet (E σ))
    (hV : ∀ σ ∈ Icc (t/4) (3*t/4), ENNReal.ofReal (c*r^3) ≤ μ (E σ))
    (hLo : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ p ∈ E σ, ∀ s ∈ Icc 0 t,
      (r+|s-σ|)/4 ≤ sep s p)
    (hHi : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ p ∈ E σ, sep σ p ≤ 2*r) :
    ENNReal.ofReal ((c/32)*(t*r^2)) ≤
      μ (⋃ k ∈ Finset.range ⌊t/(16*r)⌋₊, E (t/4+8*r*k)) := by
  let n := ⌊t/(16*r)⌋₊
  let σ (k : ℕ) := t/4+8*r*k
  have hmem (k) (hk : k ∈ Finset.range n) : σ k ∈ Icc (t/4) (3*t/4) :=
    tb_sigma_mem ht hr (Finset.mem_range.mp hk)
  have hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (fun k => E (σ k)) := by
    intro k hk j hj hkj
    have hk' : k ∈ Finset.range n := hk
    have hj' : j ∈ Finset.range n := hj
    have hs : σ k ∈ Icc (0:ℝ) t := ⟨by linarith [(hmem k hk').1],by linarith [(hmem k hk').2]⟩
    have hd : (1:ℝ) ≤ |(k:ℝ)-j| := by
      rcases Nat.lt_or_gt_of_ne hkj with h | h
      · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
        exact le_abs.mpr (Or.inr (by linarith))
      · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
        exact le_abs.mpr (Or.inl (by linarith))
    have hσd : 8*r ≤ |σ k-σ j| := by
      have he : σ k-σ j = 8*r*((k:ℝ)-j) := by unfold σ; ring
      rw [he,abs_mul,abs_of_pos (show 0 < 8*r by positivity)]
      exact le_mul_of_one_le_right (by positivity) hd
    refine Set.disjoint_left.mpr (fun p hp hq => ?_)
    have h₁ := hHi _ (hmem k hk') p hp
    have h₂ := hLo _ (hmem j hj') p hq _ hs
    linarith
  have h4 : 4 ≤ t/(16*r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hfloor := Nat.lt_floor_add_one (t/(16*r))
  have hn : t/(32*r) ≤ (n:ℝ) := by
    have he : t/(32*r) = (t/(16*r))/2 := by ring
    rw [he]
    dsimp only [n]
    linarith
  have hmeas : ∀ k ∈ Finset.range n, MeasurableSet (E (σ k)) := fun k hk => hM _ (hmem k hk)
  change _ ≤ μ (⋃ k ∈ Finset.range n, E (σ k))
  rw [measure_biUnion_finset hdis hmeas]
  calc
    _ ≤ ENNReal.ofReal ((n:ℝ)*(c*r^3)) := by
      apply ENNReal.ofReal_le_ofReal
      have he : (c/32)*(t*r^2) = t/(32*r)*(c*r^3) := by field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (c*r^3) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun k hk => hV _ (hmem k hk))

end RieszChaos
