module
public import RieszChaos.ProofsB.InfoData.PerturbDerivativeInterpolation
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology

/-- A uniform Cauchy estimate for derivatives on the smaller domain,
given a fixed positive buffer and a uniform second-derivative
(or Lipschitz first-derivative) bound. The estimate is dimension-free. -/
theorem w1_derivative_cauchy_on_buffered {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ→E→F) (g : E→F) (s u : Set E)
    {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hD : ∀ n x,x∈s→DifferentiableAt ℝ (f n) x)
    (hL : ∀ n x y,x∈s→y∈s→‖fderiv ℝ (f n) y-fderiv ℝ (f n) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformlyOn f g atTop s) :
    ∀ ε>0,∃ n₀ : ℕ,∀ n≥n₀,∀ m≥n₀,∀ x∈u,
      ‖fderiv ℝ (f n) x-fderiv ℝ (f m) x‖≤ε := by
  intro ε hε
  let r := min R (ε/(4*(1+H)))
  have hr : 0<r := lt_min hR (by positivity)
  have hrR : r≤R := min_le_left _ _
  have hrH : 2*H*r≤ε/2 := by
    have hh : r≤ε/(4*(1+H)) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0<4*(1+H) by positivity)).mp hh
    nlinarith [hr.le]
  have he : 0<ε*r/8 := by positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv (ε*r/8) he)
  refine ⟨n₀,?_⟩
  intro n hn m hm x hx
  have hs : closedBall x r⊆s := (closedBall_subset_closedBall hrR).trans (hbuf x hx)
  have hxs : x∈s := hs (mem_closedBall_self hr.le)
  let q := f n-f m
  have hd (y : E) (hy : y∈closedBall x r) : DifferentiableAt ℝ q y :=
    (hD n y (hs hy)).sub (hD m y (hs hy))
  have hval (y : E) (hy : y∈closedBall x r) : ‖q y‖≤ε*r/4 := by
    have hn' := hn₀ n hn y (hs hy)
    have hm' := hn₀ m hm y (hs hy)
    rw [dist_comm,dist_eq_norm] at hn' hm'
    have hh := norm_sub_le (f n y-g y) (f m y-g y)
    rw [sub_sub_sub_cancel_right] at hh
    change ‖f n y-f m y‖≤_
    linarith
  have hgrad (y : E) (hy : y∈closedBall x r) :
      ‖fderiv ℝ q y-fderiv ℝ q x‖≤(2*H)*‖y-x‖ := by
    dsimp [q]
    rw [fderiv_sub (hD n y (hs hy)) (hD m y (hs hy)),fderiv_sub (hD n x hxs) (hD m x hxs)]
    have heq : fderiv ℝ (f n) y-fderiv ℝ (f m) y-
      (fderiv ℝ (f n) x-fderiv ℝ (f m) x)=
      (fderiv ℝ (f n) y-fderiv ℝ (f n) x)-(fderiv ℝ (f m) y-fderiv ℝ (f m) x) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hL n x y hxs (hs hy),hL m x y hxs (hs hy)])
  have Hq := w1_derivative_interpolation hr (by positivity : 0≤ε*r/4) (by positivity : 0≤2*H)
    hd hval hgrad
  have heq : fderiv ℝ q x=fderiv ℝ (f n) x-fderiv ℝ (f m) x :=
    fderiv_sub (hD n x hxs) (hD m x hxs)
  rw [heq] at Hq
  refine Hq.trans ?_
  have he' : 2*(ε*r/4)/r=ε/2 := by field_simp [hr.ne']; ring
  rw [he']
  linarith

/-- Recover the derivative and its uniform convergence on an open
buffered set, without requiring convergence of the derivatives as a
separate hypothesis. -/
theorem w1_derivative_limit_on_buffered {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→E→F) (g : E→F) (s u : Set E) (hu : IsOpen u)
    {R H : ℝ} (hR : 0<R) (hH : 0≤H)
    (hbuf : ∀ x∈u,closedBall x R⊆s)
    (hD : ∀ n x,x∈s→DifferentiableAt ℝ (f n) x)
    (hL : ∀ n x y,x∈s→y∈s→‖fderiv ℝ (f n) y-fderiv ℝ (f n) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformlyOn f g atTop s) :
    (∀ x∈u,DifferentiableAt ℝ g x) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) (fderiv ℝ g) atTop u := by
  have hC := w1_derivative_cauchy_on_buffered f g s u hR hH hbuf hD hL hconv
  have hs : u⊆s := fun x hx=>hbuf x hx (mem_closedBall_self hR.le)
  classical
  have hc (x : E) (hx : x∈u) : CauchySeq (fun n=>fderiv ℝ (f n) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [dist_eq_norm]
    exact (hN n hn m hm x hx).trans_lt (by linarith)
  choose G hG using fun x : u=>cauchySeq_tendsto_of_complete (hc x x.property)
  let d := fun x : E=>if hx : x∈u then G ⟨x,hx⟩ else 0
  have hlim (x : E) (hx : x∈u) : Tendsto (fun n=>fderiv ℝ (f n) x) atTop (𝓝 (d x)) := by
    simpa [d,hx] using hG ⟨x,hx⟩
  have hunif : TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) d atTop u := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hh : ‖fderiv ℝ (f n) x-d x‖≤ε/2 := by
      apply le_of_tendsto ((tendsto_const_nhds.sub (hlim x hx)).norm)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hN n hn m hm x hx
    rw [dist_comm,dist_eq_norm]
    exact hh.trans_lt (by linarith)
  have hd (x : E) (hx : x∈u) : HasFDerivAt g (d x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hu hunif (fun n y hy=>(hD n y (hs hy)).hasFDerivAt)
      (fun y hy=>hconv.tendsto_at (hs hy)) hx
  refine ⟨fun x hx=>(hd x hx).differentiableAt,?_⟩
  exact hunif.congr_right (fun x hx=>(hd x hx).fderiv.symm)

end RieszChaos.ProofsB
