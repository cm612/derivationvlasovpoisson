module

public import RieszChaos.ProofsB.InfoGram.SmoothGeometricMesh

/-! # Every sufficiently large observation count uses a retained mesh block -/

@[expose] public section
namespace RieszChaos
open Filter Set
open scoped Topology

theorem infoGram_geometric_smooth_mesh_tail (ε D : ℝ) (hε : 0<ε)
    (hSmall : ε ≤ (1:ℝ)/10000) (hD : 0≤D)
    (hWidth : ε*(D+3) ≤ (1:ℝ)/100) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop,∃ j : ℕ,J≤j ∧
      let m := (2^(2^j:ℕ):ℕ)
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+j+1)) ∧
      (ε/4)*fixedLN N ≤ Real.log m := by
  let M := (2^(2^J:ℕ):ℕ)
  have hRate : Tendsto (fun N=> (ε/4)*fixedLN N) atTop atTop :=
    infoGram_fixedLN_tendsto.const_mul_atTop (by positivity)
  filter_upwards [infoGram_geometric_smooth_mesh ε D hε hSmall hD hWidth,
    hRate.eventually_gt_atTop (Real.log (M:ℝ))] with N hN hBig
  obtain ⟨j,hj₁,hj₂,hj₃⟩ := hN
  refine ⟨j,?_,hj₁,hj₂,hj₃⟩
  by_contra! hj
  have hp : (2^(2^j:ℕ):ℕ) ≤ M :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj.le)
  have hlog := Real.log_le_log (show 0<((2^(2^j:ℕ):ℕ):ℝ) by positivity)
    (show ((2^(2^j:ℕ):ℕ):ℝ) ≤ M by exact_mod_cast hp)
  exact (not_lt_of_ge (hj₃.trans hlog)) hBig

end RieszChaos
