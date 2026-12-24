module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set

noncomputable def coarseGrid (a b : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ := a+(b-a)*(i:ℝ)/n

theorem coarseGrid_mem (a b : ℝ) (hab : a ≤ b) (n : ℕ) (hn : 0<n) (i : Fin (n+1)) :
    coarseGrid a b n i ∈ Icc a b := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : (i:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
  have hratio : (i:ℝ)/(n:ℝ) ≤ 1 := (div_le_one₀ hn').mpr hi
  unfold coarseGrid
  constructor
  · have hh : 0 ≤ (b-a)*(i:ℝ)/n := by positivity
    linarith
  · have hh := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hab)
    rw [mul_one] at hh
    rw [mul_div_assoc]
    linarith

theorem coarseGrid_cover (a b : ℝ) (hab : a ≤ b) (n : ℕ) (hn : 0<n) (u : ℝ) (hu : u∈Icc a b) :
    ∃ i : Fin (n+1), |u-coarseGrid a b n i| ≤ (b-a)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases hh : a=b
  · have he : u=a := by linarith [hu.1,hu.2]
    subst b
    rw [he]
    exact ⟨0,by simp [coarseGrid]⟩
  have hab' : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne hab hh)
  let r := (u-a)/(b-a)*n
  have hr : 0 ≤ r := by unfold r; exact mul_nonneg (div_nonneg (sub_nonneg.mpr hu.1) hab'.le) hn'.le
  have hrn : r ≤ n := by
    unfold r
    exact (mul_le_mul_of_nonneg_right ((div_le_one₀ hab').mpr (by linarith [hu.2])) hn'.le).trans_eq (one_mul _)
  let k := ⌊r⌋₊
  have hk : (k:ℝ) ≤ r := Nat.floor_le hr
  have hk' : r < (k:ℝ)+1 := Nat.lt_floor_add_one r
  have hkn : k ≤ n := by exact_mod_cast (hk.trans hrn)
  let i : Fin (n+1) := ⟨k,by omega⟩
  refine ⟨i,?_⟩
  unfold coarseGrid
  change |u-(a+(b-a)*(k:ℝ)/n)| ≤ (b-a)/n
  have he : u-(a+(b-a)*(k:ℝ)/n) = (b-a)/n*(r-k) := by unfold r; field_simp; ring
  rw [he,abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk))]
  exact (mul_le_mul_of_nonneg_left (show r-(k:ℝ) ≤ 1 by linarith) (by positivity : 0 ≤ (b-a)/n)).trans_eq (mul_one _)
end ChaosF.Proofs
