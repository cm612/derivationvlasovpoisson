module
public import ChaosF.Section4.FrameDefs

@[expose] public section
namespace ChaosF.Proofs
open Set
set_option backward.isDefEq.respectTransparency false

/-- Exact scalar exponents of the block count. The saving 10 eta is below
the smallest margin (60 eta); the radius bound is at the exact endpoint. -/
theorem block_count_scales_proof :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      hc' N ≤ (N : ℝ) ^ (-c) * scH N ∧
      hc' N ≤ (N : ℝ) ^ (-c) * powScale (-108590) N ∧
      N * hc' N * (max (scd N) (hc' N * powScale (-108590) N)) ^ 2 ≤ 1 ∧
      (scW N / powScale (-108590) N) ^ 3 ≤ (N : ℝ) ^ (-c) * (scBigH N / hc' N) ∧
      likelihoodScale N * Real.sqrt (charge N * scW N / scBigH N) ≤
        (N : ℝ) ^ (-c) * (powScale (-108590) N) ^ 2 := by
  refine ⟨10*eta,by unfold eta; norm_num,1,?_⟩
  intro N hN
  let n : ℝ := N
  have hn : 1≤n := by dsimp [n]; exact_mod_cast hN
  have hn0 : 0<n := by linarith
  have hh : hc' N=n^(-(260940:ℝ)/1000000) := by
    unfold hc' scD powScale eta
    change n^(-(1/3:ℝ))*(n^(((-108590:ℤ):ℝ)*(1/1000000)))^(-(2/3:ℝ))=_
    rw [←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
    congr 1
    norm_num
  have hw : powScale (-108590) N=n^(-(108590:ℝ)/1000000) := by unfold powScale eta; dsimp [n]; norm_num
  have hh' : scH N=n^(-(260880:ℝ)/1000000) := by unfold scH powScale eta; dsimp [n]; norm_num
  have hd : scd N=n^(-(370559:ℝ)/1000000) := by unfold scd powScale eta; dsimp [n]; norm_num
  have hW : scW N=n^(-(80276:ℝ)/1000000) := by unfold scW powScale eta; dsimp [n]; norm_num
  have hH : scBigH N=n^(-(173979:ℝ)/1000000) := by unfold scBigH powScale eta; dsimp [n]; norm_num
  have hp : likelihoodScale N=n^((100315:ℝ)/1000000) := by unfold likelihoodScale eta; dsimp [n]; norm_num
  have hq : charge N=n^(-(1:ℝ)) := by unfold RepulsiveChaos.charge; rw [Real.rpow_neg hn0.le,Real.rpow_one]
  have hsave : (N:ℝ)^(-(10*eta))=n^(-(10:ℝ)/1000000) := by unfold eta; congr 1; norm_num
  have hrc : max (scd N) (hc' N*powScale (-108590) N)=n^(-(369530:ℝ)/1000000) := by
    rw [hh,hw,hd,←Real.rpow_add hn0,show -(260940:ℝ)/1000000+ -(108590:ℝ)/1000000=-(369530:ℝ)/1000000 by norm_num]
    exact max_eq_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  rw [hrc,hh,hw,hh',hW,hH,hp,hq,hsave]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  · rw [←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  · change n*n^(-(260940:ℝ)/1000000)*(n^(-(369530:ℝ)/1000000))^2≤1
    calc
      _ = n^(1:ℝ)*n^(-(260940:ℝ)/1000000)*(n^(-(369530:ℝ)/1000000))^2 := by rw [Real.rpow_one]
      _ = n^(0:ℝ) := by
        rw [←Real.rpow_natCast (n^(-(369530:ℝ)/1000000)) 2,←Real.rpow_mul hn0.le,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        congr 1; norm_num
      _ ≤ _ := by simp
  · rw [←Real.rpow_sub hn0,←Real.rpow_natCast _ 3,←Real.rpow_mul hn0.le,←Real.rpow_sub hn0,←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  · rw [Real.sqrt_eq_rpow,←Real.rpow_add hn0,←Real.rpow_sub hn0,←Real.rpow_mul hn0.le,←Real.rpow_add hn0,
        ←Real.rpow_natCast _ 2,←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end ChaosF.Proofs
