module
public import RieszChaos.ProofsB.InfoData.PerturbThirdJetLimit
public import RieszChaos.ProofsB.InfoData.PerturbParamPicard

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

/-- The exact missing Picard-rank input suffices for the nonlinear
inverse-characteristic parameter estimate, including the entire
closed doubled box. Uniform convergence of the actual rank iterates
is the checked Picard convergence, not an extra smoothness assumption. -/
theorem w1_actual_picard_limit (ell : ℕ) (a δ K : ℝ) (ha : 0<a) (hK : 1≤K)
    (φn : ParameterSpace ell→ℕ→ℝ→ℝ→Phase→Phase)
    (φ : ParameterSpace ell→ℝ→ℝ→Phase→Phase)
    (hconv : TendstoUniformly (fun n (p : (w1ReserveBox a ell 0)×ℝ×Phase)=>
          φn p.1 n 0 (CoulombCutoff.clampLE δ p.2.1) p.2.2)
          (fun p=>φ p.1 0 (CoulombCutoff.clampLE δ p.2.1) p.2.2) atTop)
    (hreg : ∀ n t z,ContDiffOn ℝ 4 (fun η=>φn η n 0 (CoulombCutoff.clampLE δ t) z) (w1ReserveBox a ell 0))
    (hbd : ∀ j : ℕ,1≤j→j≤4→∀ n t z η,η∈w1ReserveBox a ell 0→
      ‖iteratedFDeriv ℝ j (fun ξ=>φn ξ n 0 (CoulombCutoff.clampLE δ t) z) η‖≤K^j) :
    ∀ t z,(ContDiffOn ℝ 3 (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) (doubledParameterBox a ell)) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ η∈doubledParameterBox a ell,
        ‖iteratedFDerivWithin ℝ j (fun ξ=>φ ξ 0 (CoulombCutoff.clampLE δ t) z)
          (doubledParameterBox a ell) η‖≤K^j := by
  intro t z
  have hconv' : TendstoUniformlyOn (fun n η=>φn η n 0 (CoulombCutoff.clampLE δ t) z)
      (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) atTop (w1ReserveBox a ell 0) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with n hn η hη
    exact hn (⟨η,hη⟩,t,z)
  obtain ⟨hc,hb⟩ := w1_third_jet_limit (fun n η=>φn η n 0 (CoulombCutoff.clampLE δ t) z)
    (fun η=>φ η 0 (CoulombCutoff.clampLE δ t) z) (w1ReserveBox a ell)
    (w1_reserve_antitone ha ell) (w1_reserve_open a ell) (w1_reserve_convex a ell) a ha
    (fun j x hx=>w1_reserve_buffer ha ell j x hx) K hK (fun n=>hreg n t z)
    (fun j hj hj4 n x hx=>hbd j hj hj4 n t z x hx) hconv'
  have hsub := w1_doubled_subset_reserve ha ell
  refine ⟨hc.mono hsub,?_⟩
  intro j hj hj3 η hη
  have hD := (hc.contDiffAt ((w1_reserve_open a ell 3).mem_nhds (hsub hη)))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (w1_doubled_uniqueDiff ha ell) (hD.of_le (by exact_mod_cast hj3)) hη]
  exact hb j hj hj3 η (hsub hη)

end RieszChaos.ProofsB
