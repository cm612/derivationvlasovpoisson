module
public import ChaosF.Section7.Proofs.W1NearGrid

@[expose] public section
namespace ChaosF.Proofs

/-- A finite dyadic grid and a two-way choice of past-edge endpoint pay
only a fourth power of the logarithm. -/
theorem w1_near_grid_size (N K : ℕ) (hN : 200≤N) (hK : (K:ℝ)≤5*Real.log N+2) :
    (2:ℝ)*(K+1)^4≤(N:ℝ)^9 ∧ (2:ℝ)*(K+1)^4≤8192*(Real.log N)^4 := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlog : 1≤Real.log N := by
    rw [←Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    have h := Real.exp_one_lt_d9
    have hN' : (200:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hlogN := Real.log_le_sub_one_of_pos hn
  have hKlog : (K:ℝ)+1≤8*Real.log N := by linarith
  have hKpow : (K:ℝ)+1≤(N:ℝ)^2 := by
    have hn' : (200:ℝ)≤N := by exact_mod_cast hN
    nlinarith only [hKlog,hlogN,hn',sq_nonneg ((N:ℝ)-4)]
  have hpow : ((K:ℝ)+1)^4≤((N:ℝ)^2)^4 :=
    pow_le_pow_left₀ (by positivity) hKpow _
  have hN2 : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  constructor
  · calc
      _ ≤ 2*((N:ℝ)^2)^4 := by gcongr
      _ ≤ (N:ℝ)*((N:ℝ)^2)^4 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 2*(8*Real.log N)^4 := by gcongr
      _ = _ := by ring

end ChaosF.Proofs
