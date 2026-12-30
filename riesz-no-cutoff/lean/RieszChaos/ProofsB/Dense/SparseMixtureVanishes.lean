module

public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # The mixture Hilbert--Schmidt error actually vanishes -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

/-- With the original particle count, the optional mixture error is
small enough to keep the same strictly positive spectral lower bound
(up to a fixed factor). -/
theorem dense_sparse_mixture_vanishes {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (K : ℝ) : Tendsto (fun j=>(K*(G.m j:ℝ)^24/(G.s j:ℝ))^2) atTop (𝓝 0) := by
  have hs : Tendsto (fun j=>(G.s j:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp G.hs.tendsto_atTop
  have h := (tendsto_inv_atTop_zero.comp hs).const_mul (K^2)
  have h' : Tendsto (fun j=>K^2*(G.s j:ℝ)⁻¹) atTop (𝓝 0) := by simpa only [mul_zero,Function.comp_def] using h
  refine squeeze_zero (fun _=>sq_nonneg _) (fun j=>?_) h'
  let m := G.m j
  let N := G.s j
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from (by decide : 1≤2).trans (G.population j).1)
  have hN : (0:ℝ) < N := by linarith
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hmesh := (G.mesh j).1
  change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) at hmesh
  have hp : (m:ℝ)^48 ≤ N := by
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/10000))^48 := pow_le_pow_left₀ hm hmesh _
      _ = (N:ℝ)^((48:ℝ)/10000) := by rw [← Real.rpow_mul_natCast hN.le]; norm_num
      _ ≤ (N:ℝ) := (Real.rpow_le_rpow_of_exponent_le hN₁
        (by norm_num : (48:ℝ)/10000 ≤ 1)).trans_eq (Real.rpow_one _)
  change (K*(m:ℝ)^24/(N:ℝ))^2 ≤ K^2*(N:ℝ)⁻¹
  calc
    _ = K^2*((m:ℝ)^48/((N:ℝ)^2)) := by ring
    _ ≤ K^2*((N:ℝ)/((N:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp

end RieszChaos.ProofsB
