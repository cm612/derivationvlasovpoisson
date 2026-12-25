module
public import RieszChaos.ProofsB.InfoData.PerturbJetLimit
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

/-- Bounded fourth jets of a uniformly convergent sequence on a buffered
parameter domain yield C³ and preserve all positive first-to-third jet
bounds on the inner domain. No dimension-dependent compactness constant
is introduced. All domains may be open parameter boxes. -/
theorem w1_third_jet_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→E→F) (g : E→F) (s : ℕ→Set E) (hs : Antitone s)
    (ho : ∀ j,IsOpen (s j)) (hc : ∀ j,Convex ℝ (s j))
    (R : ℝ) (hR : 0<R) (hbuf : ∀ j x,x∈s (j+1)→closedBall x R⊆s j)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n,ContDiffOn ℝ 4 (f n) (s 0))
    (hbd : ∀ j : ℕ,1≤j→j≤4→∀ n x,x∈s 0→‖iteratedFDeriv ℝ j (f n) x‖≤K^j)
    (hconv : TendstoUniformlyOn f g atTop (s 0)) :
    ContDiffOn ℝ 3 g (s 3) ∧
      ∀ j : ℕ,1≤j→j≤3→∀ x∈s 3,‖iteratedFDeriv ℝ j g x‖≤K^j := by
  have hconv₀ : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 0 (f n)) (iteratedFDeriv ℝ 0 g) atTop (s 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with n hn x hx
    have hh := hn x hx
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh
  have hconvj : ∀ j : ℕ,j≤3→TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n)) (iteratedFDeriv ℝ j g) atTop (s j) := by
    intro j
    induction j with
    | zero => intro _; exact hconv₀
    | succ j ih =>
      intro hj
      have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
        ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤4 by omega)))
      exact (w1_iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
        hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
        (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx)) (ih (by omega))).2
  have hDj (j : ℕ) (hj : j<3) : ∀ x∈s 3,DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x := by
    have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
      ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤4 by omega)))
    have hd := (w1_iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
      hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
      (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx))
      (hconvj j (by omega))).1
    exact fun x hx=>hd x (hs (show j+1≤3 by omega) hx)
  have hconv3 (j : ℕ) (hj : j≤3) : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n))
      (iteratedFDeriv ℝ j g) atTop (s 3) := (hconvj j hj).mono (hs hj)
  have hCj (j : ℕ) (hj : j≤3) : ContinuousOn (iteratedFDeriv ℝ j g) (s 3) := by
    apply (hconv3 j hj).continuousOn
    refine Frequently.of_forall fun n=>?_
    have hreg' := (hreg n).mono (hs (show 0≤3 by omega))
    exact (hreg'.continuousOn_iteratedFDerivWithin (by exact_mod_cast (show j≤4 by omega))
      (ho 3).uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen j (ho 3)).symm
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn (ho 3).uniqueDiffOn).2 ⟨?_,?_⟩,?_⟩
  · intro j hj
    exact (hCj j hj).congr (iteratedFDerivWithin_of_isOpen j (ho 3))
  · intro j hj
    have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ j g) (s 3) := fun x hx=>(hDj j hj x hx).differentiableWithinAt
    exact hd.congr (iteratedFDerivWithin_of_isOpen j (ho 3))
  · intro j hj hj3 x hx
    apply le_of_tendsto (((hconv3 j hj3).tendsto_at hx).norm)
    exact Eventually.of_forall fun n=>hbd j hj (by omega) n x (hs (show 0≤3 by omega) hx)

end RieszChaos.ProofsB
