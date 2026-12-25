module
public import RieszChaos.ProofsB.InfoData.PerturbUniformDerivativeLimit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology

/-- Uniform derivative convergence including an additional time index.
Time is not differentiated, and the Cauchy estimate is uniform in it.
This is needed for classical Vlasov regularity of the actual Picard
limit, not only C^M on individual time slices. -/
theorem w1_timed_derivative_limit {I E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ→I→E→F) (g : I→E→F) {H : ℝ} (hH : 0≤H)
    (hD : ∀ n t x,DifferentiableAt ℝ (f n t) x)
    (hL : ∀ n t x y,‖fderiv ℝ (f n t) y-fderiv ℝ (f n t) x‖≤H*‖y-x‖)
    (hconv : TendstoUniformly (fun n (q : I×E)=>f n q.1 q.2) (fun q=>g q.1 q.2) atTop) :
    (∀ t,Differentiable ℝ (g t)) ∧
    TendstoUniformly (fun n (q : I×E)=>fderiv ℝ (f n q.1) q.2)
      (fun q=>fderiv ℝ (g q.1) q.2) atTop := by
  have hC (ε : ℝ) (hε : 0<ε) : ∃ n₀ : ℕ,∀ n≥n₀,∀ m≥n₀,∀ t x,
      ‖fderiv ℝ (f n t) x-fderiv ℝ (f m t) x‖≤ε := by
    let r := ε/(4*(1+H))
    have hr : 0<r := by unfold r; positivity
    have hrH : 2*H*r≤ε/2 := by
      unfold r
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (show 0<4*(1+H) by positivity)).mpr
      nlinarith [mul_nonneg hH hε.le]
    have he : 0<ε*r/8 := by positivity
    obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hconv (ε*r/8) he)
    refine ⟨n₀,?_⟩
    intro n hn m hm t x
    let q := f n t-f m t
    have hd (y : E) (hy : y∈closedBall x r) : DifferentiableAt ℝ q y :=
      (hD n t y).sub (hD m t y)
    have hval (y : E) (hy : y∈closedBall x r) : ‖q y‖≤ε*r/4 := by
      have hn' := hn₀ n hn (t,y)
      have hm' := hn₀ m hm (t,y)
      rw [dist_comm,dist_eq_norm] at hn' hm'
      have hh := norm_sub_le (f n t y-g t y) (f m t y-g t y)
      rw [sub_sub_sub_cancel_right] at hh
      change ‖f n t y-f m t y‖≤_
      linarith
    have hgrad (y : E) (hy : y∈closedBall x r) :
        ‖fderiv ℝ q y-fderiv ℝ q x‖≤(2*H)*‖y-x‖ := by
      dsimp [q]
      rw [fderiv_sub (hD n t y) (hD m t y),fderiv_sub (hD n t x) (hD m t x)]
      have heq : fderiv ℝ (f n t) y-fderiv ℝ (f m t) y-
        (fderiv ℝ (f n t) x-fderiv ℝ (f m t) x)=
        (fderiv ℝ (f n t) y-fderiv ℝ (f n t) x)-(fderiv ℝ (f m t) y-fderiv ℝ (f m t) x) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [hL n t x y,hL m t x y])
    have Hq := w1_derivative_interpolation hr (by positivity : 0≤ε*r/4) (by positivity : 0≤2*H) hd hval hgrad
    have heq : fderiv ℝ q x=fderiv ℝ (f n t) x-fderiv ℝ (f m t) x :=
      fderiv_sub (hD n t x) (hD m t x)
    rw [heq] at Hq
    refine Hq.trans ?_
    have he' : 2*(ε*r/4)/r=ε/2 := by field_simp [hr.ne']; ring
    rw [he']
    linarith
  classical
  have hc (t : I) (x : E) : CauchySeq (fun n=>fderiv ℝ (f n t) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    rw [dist_eq_norm]
    exact (hN n hn m hm t x).trans_lt (by linarith)
  choose D hDl using fun t x=>cauchySeq_tendsto_of_complete (hc t x)
  have hunif : TendstoUniformly (fun n (q : I×E)=>fderiv ℝ (f n q.1) q.2) (fun q=>D q.1 q.2) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn q
    have hh : ‖fderiv ℝ (f n q.1) q.2-D q.1 q.2‖≤ε/2 := by
      apply le_of_tendsto ((tendsto_const_nhds.sub (hDl q.1 q.2)).norm)
      filter_upwards [eventually_ge_atTop N] with m hm
      exact hN n hn m hm q.1 q.2
    rw [dist_comm,dist_eq_norm]
    exact hh.trans_lt (by linarith)
  have hdg (t : I) (x : E) : HasFDerivAt (g t) (D t x) x := by
    have hslice : TendstoUniformlyOn (fun n=>fderiv ℝ (f n t)) (D t) atTop univ := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif ε hε] with n hn x _
      exact hn (t,x)
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_univ hslice (fun n y _=>(hD n t y).hasFDerivAt)
      (fun y _=>hconv.tendsto_at (t,y)) (mem_univ x)
  refine ⟨fun t x=>(hdg t x).differentiableAt,?_⟩
  have he : (fun q : I×E=>D q.1 q.2)=(fun q=>fderiv ℝ (g q.1) q.2) :=
    funext fun q=>(hdg q.1 q.2).fderiv.symm
  rwa [he] at hunif

end RieszChaos.ProofsB
