module

/- Parameter-indexed form of W1’s uniform derivative limit. -/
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
theorem variant_param_derivative_cauchy {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ → ι → E → F) (g : ι → E → F) (s u : Set E)
    {R H : ℝ} (hR : 0<R) (hH : 0 ≤ H)
    (hbuf : ∀ x ∈ u,closedBall x R⊆s)
    (hD : ∀ n i x,x ∈ s → DifferentiableAt ℝ (f n i) x)
    (hL : ∀ n i x y,x ∈ s → y ∈ s → ‖fderiv ℝ (f n i) y-fderiv ℝ (f n i) x‖ ≤ H*‖y-x‖)
    (hconv : TendstoUniformlyOn (fun n (p : ι×E)=>f n p.1 p.2) (fun p=>g p.1 p.2) atTop (univ×ˢ s)) :
    ∀ ε>0,∃ n₀ : ℕ,∀ n≥n₀,∀ m≥n₀,∀ i x,x ∈ u → 
      ‖fderiv ℝ (f n i) x-fderiv ℝ (f m i) x‖ ≤ ε := by
  intro ε hε
  let r := min R (ε/(4*(1+H)))
  have hr : 0<r := lt_min hR (by positivity)
  have hrR : r ≤ R := min_le_left _ _
  have hrH : 2*H*r ≤ ε/2 := by
    have hh : r ≤ ε/(4*(1+H)) := min_le_right _ _
    have hh' := (le_div_iff₀ (show 0<4*(1+H) by positivity)).mp hh
    nlinarith [hr.le]
  have he : 0<ε*r/8 := by positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv (ε*r/8) he)
  refine ⟨n₀,?_⟩
  intro n hn m hm i x hx
  have hs : closedBall x r⊆s := (closedBall_subset_closedBall hrR).trans (hbuf x hx)
  have hxs : x ∈ s := hs (mem_closedBall_self hr.le)
  let q := f n i-f m i
  have hd (y : E) (hy : y ∈ closedBall x r) : DifferentiableAt ℝ q y :=
    (hD n i y (hs hy)).sub (hD m i y (hs hy))
  have hval (y : E) (hy : y ∈ closedBall x r) : ‖q y‖ ≤ ε*r/4 := by
    have hn' := hn₀ n hn (i,y) ⟨mem_univ _,hs hy⟩
    have hm' := hn₀ m hm (i,y) ⟨mem_univ _,hs hy⟩
    rw [dist_comm,dist_eq_norm] at hn' hm'
    have hh := norm_sub_le (f n i y-g i y) (f m i y-g i y)
    rw [sub_sub_sub_cancel_right] at hh
    change ‖f n i y-f m i y‖ ≤ _
    linarith
  have hgrad (y : E) (hy : y ∈ closedBall x r) :
      ‖fderiv ℝ q y-fderiv ℝ q x‖ ≤ (2*H)*‖y-x‖ := by
    dsimp [q]
    rw [fderiv_sub (hD n i y (hs hy)) (hD m i y (hs hy)),fderiv_sub (hD n i x hxs) (hD m i x hxs)]
    have heq : fderiv ℝ (f n i) y-fderiv ℝ (f m i) y-
      (fderiv ℝ (f n i) x-fderiv ℝ (f m i) x)=
      (fderiv ℝ (f n i) y-fderiv ℝ (f n i) x)-(fderiv ℝ (f m i) y-fderiv ℝ (f m i) x) := by abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hL n i x y hxs (hs hy),hL m i x y hxs (hs hy)])
  have Hq := w1_derivative_interpolation hr (by positivity : 0 ≤ ε*r/4) (by positivity : 0 ≤ 2*H)
    hd hval hgrad
  have heq : fderiv ℝ q x=fderiv ℝ (f n i) x-fderiv ℝ (f m i) x :=
    fderiv_sub (hD n i x hxs) (hD m i x hxs)
  rw [heq] at Hq
  refine Hq.trans ?_
  have he' : 2*(ε*r/4)/r=ε/2 := by field_simp [hr.ne']; ring
  rw [he']
  linarith

/-- Recover the derivative and its uniform convergence on an open
buffered set, without requiring convergence of the derivatives as a
separate hypothesis. -/
theorem variant_param_derivative_limit {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → ι → E → F) (g : ι → E → F) (s u : Set E) (hu : IsOpen u)
    {R H : ℝ} (hR : 0<R) (hH : 0 ≤ H)
    (hbuf : ∀ x ∈ u,closedBall x R⊆s)
    (hD : ∀ n i x,x ∈ s → DifferentiableAt ℝ (f n i) x)
    (hL : ∀ n i x y,x ∈ s → y ∈ s → ‖fderiv ℝ (f n i) y-fderiv ℝ (f n i) x‖ ≤ H*‖y-x‖)
    (hconv : TendstoUniformlyOn (fun n (p : ι×E)=>f n p.1 p.2) (fun p=>g p.1 p.2) atTop (univ×ˢ s)) :
    (∀ i x,x ∈ u → DifferentiableAt ℝ (g i) x) ∧
      TendstoUniformlyOn (fun n (p : ι×E)=>fderiv ℝ (f n p.1) p.2)
        (fun p=>fderiv ℝ (g p.1) p.2) atTop (univ×ˢ u) := by
  have hC := variant_param_derivative_cauchy f g s u hR hH hbuf hD hL hconv
  have hs : u⊆s := fun x hx=>hbuf x hx (mem_closedBall_self hR.le)
  classical
  have hc (i : ι) (x : E) (hx : x ∈ u) : CauchySeq (fun n=>fderiv ℝ (f n i) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [dist_eq_norm]
    exact (hN n hn m hm i x hx).trans_lt (by linarith)
  choose G hG using fun i (x : u)=>cauchySeq_tendsto_of_complete (hc i x x.property)
  let d (i : ι) (x : E) := if hx : x ∈ u then G i ⟨x,hx⟩ else 0
  have hlim (i : ι) (x : E) (hx : x ∈ u) : Tendsto (fun n=>fderiv ℝ (f n i) x) atTop (𝓝 (d i x)) := by
    simpa [d,hx] using hG i ⟨x,hx⟩
  have hunif : TendstoUniformlyOn (fun n (p : ι×E)=>fderiv ℝ (f n p.1) p.2)
      (fun p=>d p.1 p.2) atTop (univ×ˢ u) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn p hp
    have hh : ‖fderiv ℝ (f n p.1) p.2-d p.1 p.2‖ ≤ ε/2 := by
      apply le_of_tendsto ((tendsto_const_nhds.sub (hlim p.1 p.2 hp.2)).norm)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hN n hn m hm p.1 p.2 hp.2
    rw [dist_comm,dist_eq_norm]
    exact hh.trans_lt (by linarith)
  have hd (i : ι) (x : E) (hx : x ∈ u) : HasFDerivAt (g i) (d i x) x := by
    refine hasFDerivAt_of_tendstoUniformlyOn (l:=atTop) (f:=fun n=>f n i) (f':=fun n=>fderiv ℝ (f n i)) hu ?_ (fun n y hy=>(hD n i y (hs hy)).hasFDerivAt) ?_ hx
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with N hN y hy
      exact hN (i,y) ⟨mem_univ _,hy⟩
    · intro y hy
      exact hconv.tendsto_at (show (i,y) ∈ univ×ˢ s from ⟨mem_univ _,hs hy⟩)
  refine ⟨fun i x hx=>(hd i x hx).differentiableAt,?_⟩
  exact hunif.congr_right (fun p hp=>(hd p.1 p.2 hp.2).fderiv.symm)

end RieszChaos.ProofsB
