module

public import RieszChaos.Setting.Prelude

@[expose] public section

namespace RieszChaos.ProofsB

open Set

/-- The finite grid on the observation window at exponential mesh size. -/
theorem varSup_grid (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : 2 ≤ N) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Finset ℝ, (∀ s ∈ g, s ∈ Set.Icc (T/2) T) ∧
      (g.card : ℝ) ≤ (T+2)*N*Real.exp (8*u) ∧ ∀ t ∈ Set.Icc (T/2) T,
        ∃ s ∈ g, (N:ℝ)*|t-s| ≤ Real.exp (-8*u) := by
  classical
  let Q : ℝ := N * Real.exp (8*u)
  let d : ℝ := Real.exp (-8*u) / N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN₁
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hN₁ (Real.one_le_exp (by linarith))
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hd : 0 < d := div_pos (Real.exp_pos _) hN₀
  have hdN : (N : ℝ) * d = Real.exp (-8*u) := by
    unfold d
    exact mul_div_cancel₀ _ hN₀.ne'
  have hQd : Q*d = 1 := by
    calc
      Q*d = Real.exp (8*u) * ((N : ℝ)*d) := by unfold Q; ring
      _ = 1 := by rw [hdN, ← Real.exp_add]; simp
  let k : ℕ := ⌊(T/2)*Q⌋₊
  let point : ℕ → ℝ := fun j => T/2 + j*d
  let g := (Finset.range (k+1)).image point
  have hk : (k : ℝ) ≤ (T/2)*Q := Nat.floor_le (mul_nonneg (by positivity) hQ₀)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have hjk : (j : ℝ) ≤ k := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have H := mul_le_mul_of_nonneg_right (hjk.trans hk) hd.le
    rw [mul_assoc, hQd, mul_one] at H
    exact ⟨le_add_of_nonneg_right (by positivity), by dsimp [point]; linarith⟩
  · have hg : g.card ≤ k+1 :=
      Finset.card_image_le.trans_eq (Finset.card_range _)
    have hg' : (g.card : ℝ) ≤ (k : ℝ)+1 := by exact_mod_cast hg
    calc
      (g.card : ℝ) ≤ (T/2)*Q+1 := hg'.trans (add_le_add hk le_rfl)
      _ ≤ (T+2)*Q := by nlinarith [mul_nonneg hT.le hQ₀]
      _ = (T+2)*N*Real.exp (8*u) := by unfold Q; ring
  · intro t ht
    let x := (t-T/2)*Q
    let j : ℕ := ⌊x⌋₊
    have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr ht.1) hQ₀
    have hxk : x ≤ (T/2)*Q := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hQ₀
    have hjk : j ≤ k := Nat.floor_mono hxk
    refine ⟨point j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    have hxd : x*d = t-T/2 := by unfold x; rw [mul_assoc,hQd,mul_one]
    have hlow := mul_le_mul_of_nonneg_right (Nat.floor_le hx) hd.le
    have hhigh := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one x) hd
    change (j : ℝ)*d ≤ x*d at hlow
    change x*d < ((j : ℝ)+1)*d at hhigh
    rw [hxd] at hlow hhigh
    have hpt : point j ≤ t := by dsimp [point]; linarith
    have herr : t - point j ≤ d := by dsimp [point]; linarith only [hhigh]
    rw [abs_of_nonneg (sub_nonneg.mpr hpt), ← hdN]
    exact mul_le_mul_of_nonneg_left herr hN₀.le

end RieszChaos.ProofsB
