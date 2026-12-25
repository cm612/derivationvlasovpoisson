module
public import RieszChaos.ProofsB.InfoData.VariantTimedDerivativeLimit
public import RieszChaos.ProofsB.InfoData.VariantFiniteJetLimit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Metric
open scoped Topology ContDiff

/-- The derivative limit through arbitrary finite order on the whole
phase space is uniform also in time. All timed derivatives of the
actual limit are jointly continuous, with uniform inherited bounds. -/
theorem w1_timed_finite_jet_limit {I E F : Type*} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (f : ℕ→I→E→F) (g : I→E→F)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n t,ContDiff ℝ (m+1:ℕ) (f n t))
    (hc : ∀ n j,j≤m+1→Continuous (fun q : I×E=>iteratedFDeriv ℝ j (f n q.1) q.2))
    (hb : ∀ j : ℕ,1≤j→j≤m+1→∀ n t x,‖iteratedFDeriv ℝ j (f n t) x‖≤K^j)
    (hconv : TendstoUniformly (fun n (q : I×E)=>f n q.1 q.2) (fun q=>g q.1 q.2) atTop) :
    (∀ t,ContDiff ℝ m (g t)) ∧
    (∀ j≤m,Continuous (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2)) ∧
    (∀ j : ℕ,1≤j→j≤m→∀ t x,‖iteratedFDeriv ℝ j (g t) x‖≤K^j) ∧
    ∀ j≤m,TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ j (f n q.1) q.2)
      (fun q=>iteratedFDeriv ℝ j (g q.1) q.2) atTop := by
  have hstep (k : ℕ) (hk : k<m)
      (hconv' : TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ k (f n q.1) q.2)
        (fun q=>iteratedFDeriv ℝ k (g q.1) q.2) atTop) :
      (∀ t,Differentiable ℝ (iteratedFDeriv ℝ k (g t))) ∧
      TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ (k+1) (f n q.1) q.2)
        (fun q=>iteratedFDeriv ℝ (k+1) (g q.1) q.2) atTop := by
    have hD (n : ℕ) (t : I) (x : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f n t)) x :=
      (hreg n t).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (show k<m+1 by omega))
    have hD' (n : ℕ) (t : I) (x : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ (k+1) (f n t)) x :=
      (hreg n t).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast (show k+1<m+1 by omega))
    have hL (n : ℕ) (t : I) (x y : E) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k (f n t)) y-fderiv ℝ (iteratedFDeriv ℝ k (f n t)) x‖≤K^(k+2)*‖y-x‖ := by
      simp only [fderiv_iteratedFDeriv,Function.comp_apply,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map]
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _=>hD' n t z)
        (fun z _=>by rw [norm_fderiv_iteratedFDeriv]; exact hb (k+2) (by omega) (by omega) n t z) (mem_univ _) (mem_univ _)
    obtain ⟨hd,hlim⟩ := w1_timed_derivative_limit (fun n t=>iteratedFDeriv ℝ k (f n t))
      (fun t=>iteratedFDeriv ℝ k (g t)) (pow_nonneg (by linarith) _) hD hL hconv'
    refine ⟨hd,?_⟩
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim ε hε] with n hn q
    have hh := hn q
    simpa only [fderiv_iteratedFDeriv,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hh
  have hconvj : ∀ j≤m,TendstoUniformly (fun n (q : I×E)=>iteratedFDeriv ℝ j (f n q.1) q.2)
      (fun q=>iteratedFDeriv ℝ j (g q.1) q.2) atTop := by
    intro j
    induction j with
    | zero =>
      intro _
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with n hn q
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,←LinearIsometryEquiv.map_sub,LinearIsometryEquiv.norm_map] using hn q
    | succ j ih =>
      intro hj
      exact (hstep j (by omega) (ih (by omega))).2
  have hCj (j : ℕ) (hj : j≤m) : Continuous (fun q : I×E=>iteratedFDeriv ℝ j (g q.1) q.2) :=
    (hconvj j hj).continuous (Frequently.of_forall fun n=>hc n j (by omega))
  refine ⟨?_,hCj,?_,hconvj⟩
  · intro t
    apply contDiffOn_univ.mp
    refine (contDiffOn_nat_iff_continuousOn_differentiableOn uniqueDiffOn_univ).2 ⟨?_,?_⟩
    · intro j hj
      exact ((hCj j hj).comp (continuous_const.prodMk continuous_id)).continuousOn.congr
        (fun x _=>congrFun iteratedFDerivWithin_univ x)
    · intro j hj
      exact ((hstep j hj (hconvj j hj.le)).1 t).differentiableOn.congr
        (fun x _=>congrFun iteratedFDerivWithin_univ x)
  · intro j hj hjm t x
    apply le_of_tendsto (((hconvj j hjm).tendsto_at (t,x)).norm)
    exact Eventually.of_forall fun n=>hb j hj (by omega) n t x

end RieszChaos.ProofsB
