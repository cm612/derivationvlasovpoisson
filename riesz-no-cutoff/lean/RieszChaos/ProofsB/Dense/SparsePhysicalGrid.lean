module

public import RieszChaos.ProofsB.Dense.SparseLogAtTop

/-! # Eventually the same lattice resolves each positive physical time -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

theorem dense_sparse_physical_grid {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) (n : ℕ) :
    ∀ᶠ j in atTop, n ≤ G.m j ∧ 1/(2*(G.m j:ℝ)) ≤ ξ/4 ∧
      (G.m j:ℝ)^(-(1/2:ℝ)) ≤ t := by
  have h := dense_sparse_log_atTop G (show (0:ℝ)<1 by norm_num)
  simp only [one_mul] at h
  let L := max 1 (max (n:ℝ) (2/ξ))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [(tendsto_atTop.1 h) (Real.log L),(tendsto_atTop.1 h) (-2*Real.log t)] with j hj h'
  have hm : (0:ℝ) < G.m j := by exact_mod_cast (show 0 < G.m j from (by decide : 0<2).trans_le (G.hm j))
  have hLm : L ≤ (G.m j:ℝ) := by
    simpa only [Real.exp_log hL,Real.exp_log hm] using Real.exp_le_exp.mpr hj
  have hn : (n:ℝ) ≤ G.m j := ((le_max_left (n:ℝ) (2/ξ)).trans (le_max_right 1 _)).trans hLm
  have hmξ : 2/ξ ≤ (G.m j:ℝ) := ((le_max_right (n:ℝ) (2/ξ)).trans (le_max_right 1 _)).trans hLm
  refine ⟨by exact_mod_cast hn,?_ ,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [(div_le_iff₀ hξ).mp hmξ])
  · rw [Real.rpow_def_of_pos hm,← Real.exp_log ht]
    exact Real.exp_le_exp.mpr (by linarith)

end RieszChaos.ProofsB
