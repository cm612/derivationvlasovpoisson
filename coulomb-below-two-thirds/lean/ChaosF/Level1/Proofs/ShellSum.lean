module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.Proofs
open Finset

private theorem geo_finite (S : Finset ℤ) (j : ℤ→ℕ) (hj : Set.InjOn j (↑S : Set ℤ)) :
    ∑ k ∈ S, (5/7:ℝ)^(j k) ≤ 7/2 := by
  rw [←Finset.sum_image (g:=j) (f:=fun i=>(5/7:ℝ)^i) hj]
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤5/7) (by norm_num : (5/7:ℝ)<1)).sum_le_tsum
    (S.image j) (fun _ _=>by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤5/7) (by norm_num : (5/7:ℝ)<1)] at h
  norm_num at h ⊢
  exact h

theorem shell_sum_geometric_proof (a : ℝ) (ha : 0 < a) (K : Finset ℤ) :
    ∑ k ∈ K, min (Real.sqrt (a * 2 ^ k)) (1 / Real.sqrt (a * 2 ^ k)) ≤ 7 := by
  let p := ⌊Real.logb 2 a⁻¹⌋
  have hp : (2:ℝ)^p≤a⁻¹ := by
    rw [←Real.rpow_intCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (inv_pos.mpr ha)).mp (Int.floor_le _)
  have hp' : a⁻¹ ≤ (2:ℝ)^(p+1) := by
    rw [←Real.rpow_intCast,Int.cast_add,Int.cast_one]
    exact ((Real.logb_lt_iff_lt_rpow (by norm_num) (inv_pos.mpr ha)).mp (Int.lt_floor_add_one _)).le
  have hp1 : a*(2:ℝ)^p≤1 := by
    have hh:=mul_le_mul_of_nonneg_left hp ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at hh
  have hp2 : 1≤a*(2:ℝ)^(p+1) := by
    have hh := mul_le_mul_of_nonneg_left hp' ha.le
    rwa [mul_inv_cancel₀ ha.ne'] at hh
  let r := (Real.sqrt 2)⁻¹
  have hr : 0<r := by positivity
  have hr2 : r^2=(2:ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hr57 : r≤5/7 := by nlinarith [sq_nonneg (r-5/7)]
  let L := K.filter (fun k=>k≤p)
  let R := K.filter (fun k=>p<k)
  have hL (k : ℤ) (hk : k∈L) :
      min (Real.sqrt (a*2^k)) (1/Real.sqrt (a*2^k)) ≤ (5/7:ℝ)^((p-k).toNat) := by
    let j := (p-k).toNat
    have hj : (j:ℤ)=p-k := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)
    have he : (2:ℝ)^k*(2:ℝ)^j=(2:ℝ)^p := by
      rw [←zpow_natCast,←zpow_add₀ (by norm_num : (2:ℝ)≠0),hj]; congr 1; omega
    have hc : (a*(2:ℝ)^k)*(2:ℝ)^j≤1 := by rw [mul_assoc,he]; exact hp1
    have hs : Real.sqrt (a*(2:ℝ)^k)≤r^j := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · rw [←pow_mul,mul_comm j 2,pow_mul,hr2,inv_pow]
        rw [←one_div,le_div_iff₀ (by positivity)]
        exact hc
    exact (min_le_left _ _).trans (hs.trans (pow_le_pow_left₀ hr.le hr57 _))
  have hR (k : ℤ) (hk : k∈R) :
      min (Real.sqrt (a*2^k)) (1/Real.sqrt (a*2^k)) ≤ (5/7:ℝ)^((k-(p+1)).toNat) := by
    let j := (k-(p+1)).toNat
    have hj : (j:ℤ)=k-(p+1) := Int.toNat_of_nonneg (by have h:=(Finset.mem_filter.mp hk).2; omega)
    have he : (2:ℝ)^(p+1)*(2:ℝ)^j=(2:ℝ)^k := by
      rw [←zpow_natCast,←zpow_add₀ (by norm_num : (2:ℝ)≠0),hj]; congr 1; omega
    have hc : (2:ℝ)^j≤a*(2:ℝ)^k := by
      rw [←he,←mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hp2 (by positivity : 0≤(2:ℝ)^j)
    have hs : (Real.sqrt 2)^j≤Real.sqrt (a*(2:ℝ)^k) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [←pow_mul,mul_comm j 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      exact hc
    have hh : 1/Real.sqrt (a*(2:ℝ)^k)≤r^j := by
      rw [one_div,show r=((Real.sqrt 2)⁻¹) from rfl,inv_pow]
      exact inv_anti₀ (by positivity) hs
    exact (min_le_right _ _).trans (hh.trans (pow_le_pow_left₀ hr.le hr57 _))
  have hLj : Set.InjOn (fun k=> (p-k).toNat) (↑L : Set ℤ) := by
    intro k hk l hl h
    change (p-k).toNat=(p-l).toNat at h
    have hk' := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hk).2)
    have hl' := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hl).2)
    omega
  have hRj : Set.InjOn (fun k=> (k-(p+1)).toNat) (↑R : Set ℤ) := by
    intro k hk l hl h
    change (k-(p+1)).toNat=(l-(p+1)).toNat at h
    have hk' := Int.toNat_of_nonneg (by have := (Finset.mem_filter.mp hk).2; omega : 0≤k-(p+1))
    have hl' := Int.toNat_of_nonneg (by have := (Finset.mem_filter.mp hl).2; omega : 0≤l-(p+1))
    omega
  have hK : L∪R=K := by
    ext k
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    constructor
    · aesop
    · intro hk
      rcases le_or_gt k p with h|h
      · exact Or.inl ⟨hk,h⟩
      · exact Or.inr ⟨hk,h⟩
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro k hk hl
    exact (not_lt_of_ge (Finset.mem_filter.mp hk).2) (Finset.mem_filter.mp hl).2
  rw [←hK,Finset.sum_union hdisj]
  have h1 := (Finset.sum_le_sum hL).trans (geo_finite L _ hLj)
  have h2 := (Finset.sum_le_sum hR).trans (geo_finite R _ hRj)
  linarith

end ChaosF.Proofs
