module
public import ChaosF.Section7.Proofs.PincIntegralJets
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace ChaosF.S7
open Set S6 RepulsiveChaos ChaosF.Proofs Filter
open scoped ContDiff Topology
set_option backward.isDefEq.respectTransparency false

/-- Exact unscaled Vlasov increment bound, uniformly over all starting
positions and velocities, all impulses, and all physical suffix times. -/
theorem pinc_bound_proof (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→L.Outer→
      ∀ (z w : Phase),∀ u∈Icc L.I.b L.T',
      ContDiff ℝ 2 (fun x : Pos=>pinc F L (x,z.2) u w) ∧
      (∀ k≤2,‖iteratedFDeriv ℝ k (fun x : Pos=>pinc F L (x,z.2) u w) z.1‖≤C*scTau N*‖w‖) ∧
      ‖deriv (fun u=>pinc F L z u w) u‖≤C*‖w‖ := by
  by_cases hp : 0<pad
  swap
  · exact ⟨1,by norm_num,0,fun F N L Λ _ hF=>False.elim (hp hF.env.data.pad_pos)⟩
  by_cases hCf : 0≤Cf
  swap
  · exact ⟨1,by norm_num,0,fun F N L Λ _ hF=>False.elim (hCf hF.env.data.C_pos.le)⟩
  obtain ⟨K,hK,hV⟩ := pinc_velocity_jets Cf pad hCf hp
  let C := K+1+Real.exp (max 1 Cf)
  have hC : 0<C := by unfold C; positivity
  have ht : Tendsto (fun N : ℕ=>scTau N) atTop (𝓝 0) := by
    have he : scTau = fun N : ℕ => (N:ℝ)^(-(100194*eta)) := by
      funext N; unfold scTau powScale; congr 1; norm_num
    rw [he]
    exact (tendsto_rpow_neg_atTop (show 0<100194*eta by norm_num [eta])).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (ht.eventually (eventually_le_nhds (show 0<min 1 (pad/2) from lt_min (by norm_num) (by positivity))))
  refine ⟨C,hC,N₀,?_⟩
  intro F N L Λ hN hF hL ho z w u hu
  obtain ⟨hs,hj⟩ := pinc_integral_jets L P Bs T pad Cf cf Λ hF hL ho z w u hu K hK.le
    (fun t ht=>hV L P Bs T cf Λ hF hL ho (hN₀ N hN) z w t ht)
  obtain ⟨h0,h1⟩ := pinc_time_bound L P Bs T pad Cf cf Λ hF hL ho z w u hu
  have hτ : 0≤scTau N := by unfold scTau powScale; positivity
  have hCK : K≤C := by unfold C; linarith [Real.exp_pos (max 1 Cf)]
  have hCE : 1+Real.exp (max 1 Cf)≤C := by unfold C; linarith
  refine ⟨hs,?_,h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
  intro k hk
  by_cases hz : k=0
  · subst k
    rw [norm_iteratedFDeriv_zero]
    exact h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCE hτ) (norm_nonneg _))
  · exact (hj z.1 k (by omega) hk).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hτ) (norm_nonneg _))

end ChaosF.S7
