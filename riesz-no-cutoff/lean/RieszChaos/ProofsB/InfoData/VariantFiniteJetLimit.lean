module
public import RieszChaos.ProofsB.InfoData.PerturbJetLimit
public import Mathlib.Topology.UniformSpace.UniformApproximation

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

/-- Bounded jets through m+1 of a uniformly convergent sequence on a buffered
parameter domain yield C^m and preserve all positive first-to-m jet
bounds on the inner domain, as well as uniform derivative convergence. No dimension-dependent compactness constant
is introduced. All domains may be open parameter boxes. -/
theorem w1_finite_jet_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (f : ℕ→E→F) (g : E→F) (s : ℕ→Set E) (hs : Antitone s)
    (ho : ∀ j,IsOpen (s j)) (hc : ∀ j,Convex ℝ (s j))
    (R : ℝ) (hR : 0<R) (hbuf : ∀ j x,x∈s (j+1)→closedBall x R⊆s j)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n,ContDiffOn ℝ (m+1:ℕ) (f n) (s 0))
    (hbd : ∀ j : ℕ,1≤j→j≤m+1→∀ n x,x∈s 0→‖iteratedFDeriv ℝ j (f n) x‖≤K^j)
    (hconv : TendstoUniformlyOn f g atTop (s 0)) :
    ContDiffOn ℝ m g (s m) ∧
      (∀ j : ℕ,1≤j→j≤m→∀ x∈s m,‖iteratedFDeriv ℝ j g x‖≤K^j) ∧
      ∀ j≤m,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n)) (iteratedFDeriv ℝ j g) atTop (s m) := by
  have hconv₀ : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 0 (f n)) (iteratedFDeriv ℝ 0 g) atTop (s 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv ε hε] with n hn x hx
    have hh := hn x hx
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh
  have hconvj : ∀ j : ℕ,j≤m→TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n)) (iteratedFDeriv ℝ j g) atTop (s j) := by
    intro j
    induction j with
    | zero => intro _; exact hconv₀
    | succ j ih =>
      intro hj
      have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
        ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤m+1 by omega)))
      exact (w1_iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
        hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
        (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx)) (ih (by omega))).2
  have hDj (j : ℕ) (hj : j<m) : ∀ x∈s m,DifferentiableAt ℝ (iteratedFDeriv ℝ j g) x := by
    have hreg' (n : ℕ) : ContDiffOn ℝ ((j+2:ℕ):ℕ∞) (f n) (s j) :=
      ((hreg n).mono (hs (Nat.zero_le j))).of_le (by exact WithTop.coe_le_coe.mpr (by exact_mod_cast (show j+2≤m+1 by omega)))
    have hd := (w1_iterated_jet_limit_step j f g (s j) (s (j+1)) (ho j) (hc j) (ho (j+1))
      hR (pow_nonneg (by linarith) _) (hbuf j) hreg'
      (fun n x hx=>hbd (j+2) (by omega) (by omega) n x (hs (Nat.zero_le j) hx))
      (hconvj j (by omega))).1
    exact fun x hx=>hd x (hs (show j+1≤m by omega) hx)
  have hconvm (j : ℕ) (hj : j≤m) : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ j (f n))
      (iteratedFDeriv ℝ j g) atTop (s m) := (hconvj j hj).mono (hs hj)
  have hCj (j : ℕ) (hj : j≤m) : ContinuousOn (iteratedFDeriv ℝ j g) (s m) := by
    apply (hconvm j hj).continuousOn
    refine Frequently.of_forall fun n=>?_
    have hreg' := (hreg n).mono (hs (show 0≤m by omega))
    exact (hreg'.continuousOn_iteratedFDerivWithin (by exact_mod_cast (show j≤m+1 by omega))
      (ho m).uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen j (ho m)).symm
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn (ho m).uniqueDiffOn).2 ⟨?_,?_⟩,?_,hconvm⟩
  · intro j hj
    exact (hCj j hj).congr (iteratedFDerivWithin_of_isOpen j (ho m))
  · intro j hj
    have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ j g) (s m) := fun x hx=>(hDj j hj x hx).differentiableWithinAt
    exact hd.congr (iteratedFDerivWithin_of_isOpen j (ho m))
  · intro j hj hjm x hx
    apply le_of_tendsto (((hconvm j hjm).tendsto_at hx).norm)
    exact Eventually.of_forall fun n=>hbd j hj (by omega) n x (hs (show 0≤m by omega) hx)

end RieszChaos.ProofsB
