module

public import ChaosF.Section6.Proofs.GuardIntegrals

@[expose] public section

namespace ChaosF.Proofs
open Set Finset MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

/-- A positive multiplier forces each cutoff in either row to have argument below two. -/
theorem pth_mult_row {F : Pred} {N : ℕ} {s : ℝ} {Z : Config N} (hP : F.P.Ok)
    {i j k : Fin N} (hm : 0 < F.mult s Z i j) (hk : k ∈ (Finset.univ.erase i).erase j) :
    gz 2 N * F.Lrow s Z i k < 2 ∧ gz 2 N * F.Lrow s Z j k < 2 := by
  unfold Pred.mult at hm
  have hfactor : F.P.χ (gz 2 N * F.Lrow s Z i k) *
      F.P.χ (gz 2 N * F.Lrow s Z j k) ≠ 0 := by
    intro he
    exact hm.ne' (Finset.prod_eq_zero hk he)
  constructor
  · apply lt_of_not_ge
    intro hi
    exact hfactor (by rw [hP.χ.outer _ hi, zero_mul])
  · apply lt_of_not_ge
    intro hj
    exact hfactor (by rw [hP.χ.outer _ hj, mul_zero])

private theorem pth_cap_add {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ 1000 * (a + b)) :
    min 1 x ≤ 1000 * (min 1 a + min 1 b) := by
  by_cases ha₁ : a ≤ 1
  · rw [min_eq_right ha₁]
    by_cases hb₁ : b ≤ 1
    · rw [min_eq_right hb₁]
      exact (min_le_right 1 x).trans hx
    · rw [min_eq_left (le_of_not_ge hb₁)]
      exact (min_le_left 1 x).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge ha₁)]
    exact (min_le_left 1 x).trans (by linarith [le_min zero_le_one hb])

/-- The capped multiplier row is controlled by the coarse row tests at the launch array. -/
theorem pth_min_row {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hf : 4 * scRf N ≤ 2 * scYf N) (hy : 4 * scRf N ≤ 2 * scYv N)
    (hu : 4 * scRf N ≤ 2 * scUv N) {A Λ : ℝ} {S : Finset (Fin N)}
    (hS : F.Coarse s Z A Λ S) {i : Fin N} (hi : i ∈ S) (j : Fin N) :
    ∑ k ∈ (Finset.univ.erase i).erase j, min 1 (gz 3 N * F.Lrow s Z i k) ≤ 1000 * Λ := by
  have hN : 0 < N := by have := h.two; omega
  have hN₁ : 1 ≤ N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hz₃ := guard_gz_pos N hN 3
  have hz₄ := guard_gz_pos N hN 4
  have hz₁₆ := guard_gz_pos N hN 16
  let J := Icc F.α F.θ
  let B := fun k => F.Bw s Z J i k
  let C := fun k => F.Cw s Z J i k
  let row := fun k => F.bplus s Z i k + F.crow s Z i k + F.drow s Z i k
  have hB (k : Fin N) : 0 ≤ B k := guard_B_nonneg s Z J i k hR hτ
  have hC (k : Fin N) : 0 ≤ C k := guard_C_nonneg s Z J i k hR hτ
  have hb (k : Fin N) : 0 ≤ gz 4 N * B k := mul_nonneg hz₄.le (hB k)
  have hd (k : Fin N) : 0 ≤ gz 3 N * C k / scRf N :=
    div_nonneg (mul_nonneg hz₃.le (hC k)) hR.le
  have hc (k : Fin N) : 0 ≤ F.crow s Z i k := by
    unfold Pred.crow
    exact le_min zero_le_one (mul_nonneg hz₁₆.le (by positivity))
  have hrow (k : Fin N) : 0 ≤ row k :=
    add_nonneg (add_nonneg (le_min zero_le_one (hb k)) (hc k)) (le_min zero_le_one (hd k))
  have hshift : shift Z (fun _ => (0 : Pos)) = Z := by
    funext k
    unfold shift
    rw [smul_zero, sub_zero]
  have hterm (k : Fin N) : min 1 (gz 3 N * F.Lrow s Z i k) ≤ 1000 * row k := by
    have hL : F.Lrow s Z i k ≤ 1000 * B k + 1000 / scRf N * C k := by
      simpa only [hshift, B, C, J] using
        (guard_Lrow_bound s Z (fun _ => (0 : Pos)) P Bs T pad Cf cf h hP hexp
          (fun _ => by simp) i k hR hτ hf hy hu)
    have hzB : gz 3 N * B k ≤ gz 4 N * B k :=
      mul_le_mul_of_nonneg_right (guard_gz_ge N hN₁ (by norm_num : (3 : ℝ) ≤ 4)) (hB k)
    have hx : gz 3 N * F.Lrow s Z i k ≤ 1000 * (gz 4 N * B k + gz 3 N * C k / scRf N) := by
      calc
        _ ≤ gz 3 N * (1000 * B k + 1000 / scRf N * C k) :=
          mul_le_mul_of_nonneg_left hL hz₃.le
        _ = 1000 * (gz 3 N * B k + gz 3 N * C k / scRf N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hzB le_rfl) (by norm_num)
    calc
      _ ≤ 1000 * (F.bplus s Z i k + F.drow s Z i k) := pth_cap_add (hb k) (hd k) hx
      _ ≤ 1000 * row k := by dsimp [row]; linarith [hc k]
  calc
    _ ≤ ∑ k ∈ (Finset.univ.erase i).erase j, 1000 * row k :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = 1000 * ∑ k ∈ (Finset.univ.erase i).erase j, row k := by rw [Finset.mul_sum]
    _ ≤ 1000 * Λ :=
      mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _)
          (fun k _ _ => hrow k)).trans (hS.rows i hi)) (by norm_num)

theorem pth_Lrow_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (hP : F.P.Ok) (horder : F.α ≤ F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (i k : Fin N) : 0 ≤ F.Lrow s Z i k := by
  unfold Pred.Lrow
  refine mul_nonneg (by unfold charge; positivity) (intervalIntegral.integral_nonneg horder ?_)
  intro u _
  exact add_nonneg (by positivity) (div_nonneg (guard_psi_bounds F N hP _ _).1 (by positivity))

/-- Below the multiplier threshold, the bound on capped rows also controls the uncapped sum. -/
theorem pth_sum_row {F : Pred} {N : ℕ} {s : ℝ} {Z : Config N} (hN : 1 ≤ N)
    {i j : Fin N} {Λ : ℝ}
    (hL : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ F.Lrow s Z i k)
    (hcap : ∀ k ∈ (Finset.univ.erase i).erase j, gz 2 N * F.Lrow s Z i k < 2)
    (hrow : ∑ k ∈ (Finset.univ.erase i).erase j, min 1 (gz 3 N * F.Lrow s Z i k) ≤ 1000 * Λ) :
    ∑ k ∈ (Finset.univ.erase i).erase j, F.Lrow s Z i k ≤ 2000 * Λ / gz 2 N := by
  have hN₀ : 0 < N := by omega
  have hz₂ := guard_gz_pos N hN₀ 2
  have hz₂₃ := guard_gz_ge N hN (by norm_num : (2 : ℝ) ≤ 3)
  have hterm (k : Fin N) (hk : k ∈ (Finset.univ.erase i).erase j) :
      gz 2 N * F.Lrow s Z i k ≤ 2 * min 1 (gz 3 N * F.Lrow s Z i k) := by
    by_cases hlarge : 1 ≤ gz 3 N * F.Lrow s Z i k
    · rw [min_eq_left hlarge, mul_one]
      exact (hcap k hk).le
    · rw [min_eq_right (le_of_not_ge hlarge)]
      have hb := mul_le_mul_of_nonneg_right hz₂₃ (hL k hk)
      have ha : 0 ≤ gz 2 N * F.Lrow s Z i k := mul_nonneg hz₂.le (hL k hk)
      linarith only [ha, hb]
  apply (le_div_iff₀ hz₂).mpr
  calc
    _ = ∑ k ∈ (Finset.univ.erase i).erase j, gz 2 N * F.Lrow s Z i k := by
      rw [mul_comm, Finset.mul_sum]
    _ ≤ ∑ k ∈ (Finset.univ.erase i).erase j, 2 * min 1 (gz 3 N * F.Lrow s Z i k) :=
      Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ (Finset.univ.erase i).erase j, min 1 (gz 3 N * F.Lrow s Z i k) := by
      rw [Finset.mul_sum]
    _ ≤ 2000 * Λ := by linarith

#print axioms pth_mult_row
#print axioms pth_min_row
#print axioms pth_Lrow_nonneg
#print axioms pth_sum_row

end ChaosF.Proofs
