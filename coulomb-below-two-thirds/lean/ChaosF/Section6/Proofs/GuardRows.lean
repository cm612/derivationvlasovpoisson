module
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem guard_gz_pos (N : ℕ) (hN : 0 < N) (j : ℝ) : 0 < gz j N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem guard_gz_ge (N : ℕ) (hN : 1 ≤ N) {i j : ℝ} (hij : i ≤ j) : gz i N ≤ gz j N := by
  unfold gz
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  gcongr
  unfold eta
  norm_num

theorem guard_gz_pow (N : ℕ) (hN : 0 < N) (j : ℝ) (m : ℕ) : gz j N ^ m = gz (m*j) N := by
  unfold gz
  rw [← Real.rpow_mul_natCast (by exact_mod_cast (Nat.zero_le N))]
  congr 1
  ring

theorem guard_B_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (J : Set ℝ) (i k : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) : 0 ≤ F.Bw s Z J i k := by
  unfold Pred.Bw
  exact mul_nonneg (by unfold charge; positivity) (integral_nonneg fun u => by positivity)

theorem guard_Xi_bounds (N : ℕ) (x v : Pos) : 0 ≤ Pred.Xi N x v ∧ Pred.Xi N x v ≤ 2 := by
  unfold Pred.Xi
  split_ifs <;> norm_num

theorem guard_C_nonneg {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (J : Set ℝ) (i k : Fin N)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) : 0 ≤ F.Cw s Z J i k := by
  unfold Pred.Cw
  exact mul_nonneg (by unfold charge; positivity) (integral_nonneg fun u =>
    div_nonneg (guard_Xi_bounds N _ _).1 (sq_nonneg _))

theorem guard_selected_ind {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hN : 2 ≤ N)
    (i j k : Fin N) (hsel : F.Selected s Z i j) (hki : k ≠ i) (hkj : k ≠ j) :
    gz 4 N * F.Bw s Z (Icc F.α F.θ) i k  ≤  1 ∧
    gz 4 N * (F.Cw s Z (Icc F.α F.θ) i k/scRf N)  ≤  1 := by
  have hN0 : 0 < N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hb := guard_B_nonneg (F := F) s Z (Icc F.α F.θ) i k hR hτ
  have hc := guard_C_nonneg (F := F) s Z (Icc F.α F.θ) i k hR hτ
  let b := F.Bw s Z (Icc F.α F.θ) i k
  let c := F.Cw s Z (Icc F.α F.θ) i k / scRf N
  have hc0 : 0 ≤ c := div_nonneg hc hR.le
  have hz := guard_gz_pos N hN0 4
  have hz4 : gz 4 N ^ 4 = gz 16 N := by rw [guard_gz_pow N hN0]; norm_num
  have hsel' := (hsel k hki hkj).1
  unfold Pred.crow at hsel'
  have hsum : gz 16 N * (b^4+c^4) < 1 := by
    have hh := (min_lt_iff.mp hsel').resolve_left (by norm_num)
    simpa [b,c,div_pow] using hh
  have hbb : (gz 4 N*b)^4 < 1 := by
    rw [mul_pow,hz4]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hc0 _)) (guard_gz_pos N hN0 16).le).trans_lt hsum
  have hcc : (gz 4 N*c)^4 < 1 := by
    rw [mul_pow,hz4]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hb _)) (guard_gz_pos N hN0 16).le).trans_lt hsum
  refine ⟨?_,?_⟩
  · by_contra! hn
    have hh := pow_lt_pow_left₀ hn zero_le_one (by decide : 4 ≠ 0)
    norm_num at hh
    linarith
  · by_contra! hn
    have hh := pow_lt_pow_left₀ hn zero_le_one (by decide : 4 ≠ 0)
    norm_num at hh
    linarith

theorem guard_selected_rows {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hN : 2 ≤ N) (A Λ : ℝ)
    (S : Finset (Fin N)) (hS : F.Coarse s Z A Λ S) (i j : Fin N)
    (hi : i ∈ S) (hsel : F.Selected s Z i j) :
    ∑ k  ∈  (Finset.univ.erase i).erase j, F.Bw s Z (Icc F.α F.θ) i k  ≤  Λ/(gz 4 N) ∧
    ∑ k  ∈  (Finset.univ.erase i).erase j, F.Cw s Z (Icc F.α F.θ) i k  ≤  scRf N*(Λ/(gz 3 N)) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  let U := (Finset.univ.erase i).erase j
  have hB (k : Fin N) := guard_B_nonneg (F := F) s Z (Icc F.α F.θ) i k hR hτ
  have hC (k : Fin N) := guard_C_nonneg (F := F) s Z (Icc F.α F.θ) i k hR hτ
  have hz3 := guard_gz_pos N hN0 3
  have hz4 := guard_gz_pos N hN0 4
  have hz16 := guard_gz_pos N hN0 16
  have hbplus (k : Fin N) : 0 ≤ F.bplus s Z i k := le_min zero_le_one (mul_nonneg hz4.le (hB k))
  have hc (k : Fin N) : 0 ≤ F.crow s Z i k := le_min zero_le_one (mul_nonneg hz16.le
      (add_nonneg (pow_nonneg (hB k) _) (div_nonneg (pow_nonneg (hC k) _) (by positivity))))
  have hd (k : Fin N) : 0 ≤ F.drow s Z i k := le_min zero_le_one (div_nonneg (mul_nonneg hz3.le (hC k)) hR.le)
  have hrow := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j _) (fun k hk hku =>
      add_nonneg (add_nonneg (hbplus k) (hc k)) (hd k))).trans (hS.rows i hi)
  have hsel' (k : Fin N) (hk : k ∈ U) :
    gz 4 N * F.Bw s Z (Icc F.α F.θ) i k  ≤  1 ∧ gz 4 N*(F.Cw s Z (Icc F.α F.θ) i k/scRf N) ≤ 1 :=
      guard_selected_ind s Z hN i j k hsel (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
  have hbe (k : Fin N) (hk : k ∈ U) : F.bplus s Z i k = gz 4 N * F.Bw s Z (Icc F.α F.θ) i k := min_eq_right (hsel' k hk).1
  have hde (k : Fin N) (hk : k ∈ U) : F.drow s Z i k = gz 3 N*(F.Cw s Z (Icc F.α F.θ) i k/scRf N) := by
    unfold Pred.drow
    rw [mul_div_assoc]
    apply min_eq_right
    exact (mul_le_mul_of_nonneg_right (guard_gz_ge N hN1 (by norm_num : (3:ℝ) ≤ 4)) (div_nonneg (hC k) hR.le)).trans (hsel' k hk).2
  have hsB : ∑ k ∈ U,gz 4 N*F.Bw s Z (Icc F.α F.θ) i k ≤ Λ := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans hrow
    rw [←hbe k hk]
    linarith [hc k,hd k]
  have hsC : ∑ k ∈ U,gz 3 N*(F.Cw s Z (Icc F.α F.θ) i k/scRf N) ≤ Λ := by
    refine (Finset.sum_le_sum fun k hk => ?_).trans hrow
    rw [←hde k hk]
    linarith [hbplus k,hc k]
  rw [←Finset.mul_sum] at hsB hsC
  simp_rw [div_eq_mul_inv,←Finset.sum_mul] at hsC
  refine ⟨?_,?_⟩
  · apply (le_div_iff₀ hz4).mpr
    simpa [mul_comm] using hsB
  · have hh : (∑ k ∈ U, F.Cw s Z (Icc F.α F.θ) i k)*gz 3 N ≤ Λ*scRf N := by
      have hh' := mul_le_mul_of_nonneg_left hsC hR.le
      convert hh' using 1 <;> field_simp [hR.ne'] <;> ring
    exact ((le_div_iff₀ hz3).mpr hh).trans_eq (by ring)

end ChaosF.Proofs
