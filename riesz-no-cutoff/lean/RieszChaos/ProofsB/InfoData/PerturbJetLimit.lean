module
public import RieszChaos.ProofsB.InfoData.PerturbUniformDerivativeLimit
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

/-- One step in the compactness ladder for arbitrary-order phase or
parameter derivatives. The uniform next-next jet bounds are enough
to show convergence of the next derivative on the buffered subdomain. -/
theorem w1_iterated_jet_limit_step {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (f : ℕ→E→F) (g : E→F) (s u : Set E) (hs : IsOpen s) (hc : Convex ℝ s)
    (hu : IsOpen u) {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hreg : ∀ n,ContDiffOn ℝ ((k+2:ℕ):ℕ∞) (f n) s)
    (hbd : ∀ n x,x∈s→‖iteratedFDeriv ℝ (k+2) (f n) x‖≤H)
    (hconv : TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (f n))
      (iteratedFDeriv ℝ k g) atTop s) :
    (∀ x∈u,DifferentiableAt ℝ (iteratedFDeriv ℝ k g) x) ∧
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ (k+1) (f n))
        (iteratedFDeriv ℝ (k+1) g) atTop u := by
  have hD (n : ℕ) (x : E) (hx : x∈s) : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n)) x :=
    (((hreg n).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast (show k<k+2 by omega)))
  have hD' (n : ℕ) (x : E) (hx : x∈s) : DifferentiableAt ℝ (iteratedFDeriv ℝ (k+1) (f n)) x :=
    (((hreg n).contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast (show k+1<k+2 by omega)))
  have hL (n : ℕ) (x y : E) (hx : x∈s) (hy : y∈s) :
      ‖fderiv ℝ (iteratedFDeriv ℝ k (f n)) y-fderiv ℝ (iteratedFDeriv ℝ k (f n)) x‖≤H*‖y-x‖ := by
    simp only [fderiv_iteratedFDeriv,Function.comp_apply,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map]
    exact hc.norm_image_sub_le_of_norm_fderiv_le (hD' n) (fun z hz=>by rw [norm_fderiv_iteratedFDeriv]; exact hbd n z hz) hx hy
  obtain ⟨hd,hlim⟩ := w1_derivative_limit_on_buffered
    (fun n=>iteratedFDeriv ℝ k (f n)) (iteratedFDeriv ℝ k g) s u hu hR hH hbuf hD hL hconv
  refine ⟨hd,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε] with n hn x hx
  have hh := hn x hx
  simpa only [fderiv_iteratedFDeriv,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh

end RieszChaos.ProofsB
