module
public import RieszChaos.ProofsB.InfoData.VariantPosteriorJetRestrict

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology Metric

/-- Uniform log stability transfers continuity of the total bounded
initial perturbation to joint parameter/phase continuity of any
selected genuine profile. This avoids a measurable-choice theorem. -/
theorem w1_variant_joint_log_lipschitz {Ω : Type*} [TopologicalSpace Ω] {E : Type*} [NormedAddCommGroup E]
    (u : Ω→E) (hu : Continuous u)
    (f : Ω→Phase→ℝ) (hp : ∀ ω z,0<f ω z) (hf : ∀ ω,Continuous (f ω))
    {C : ℝ} (hC : 0≤C)
    (hLip : ∀ ω ω' z,|Real.log (f ω z)-Real.log (f ω' z)|≤C*‖u ω-u ω'‖) :
    Continuous (fun p : Ω×Phase=>f p.1 p.2) := by
  have hlog : Continuous (fun p : Ω×Phase=>Real.log (f p.1 p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hU : Tendsto (fun q : Ω×Phase=>‖u q.1-u p.1‖) (𝓝 p) (𝓝 0) := by
      have H : Tendsto (fun q : Ω×Phase=>u q.1-u p.1) (𝓝 p) (𝓝 (u p.1-u p.1)) :=
        ((hu.comp continuous_fst).continuousAt (x:=p)).sub (tendsto_const_nhds : Tendsto (fun _ : Ω×Phase=>u p.1) (𝓝 p) (𝓝 (u p.1)))
      simpa using H.norm
    have hZ : ContinuousAt (fun q : Ω×Phase=>Real.log (f p.1 q.2)) p :=
      (((hf p.1).log (fun z=>(hp p.1 z).ne')).comp continuous_snd).continuousAt
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0<ε/(2*(C+1)) := by positivity
    filter_upwards [hU.eventually (gt_mem_nhds hε'),(Metric.tendsto_nhds.mp hZ (ε/2) (by positivity))] with q hq hz
    rw [dist_eq_norm,Real.norm_eq_abs] at hz ⊢
    have h1 : C*‖u q.1-u p.1‖<ε/2 := by
      have H := (lt_div_iff₀ (by positivity : 0<2*(C+1))).mp hq
      nlinarith [norm_nonneg (u q.1-u p.1)]
    exact (abs_sub_le (Real.log (f q.1 q.2)) (Real.log (f p.1 q.2)) (Real.log (f p.1 p.2))).trans_lt
      (by linarith [hLip q.1 p.1 q.2])
  exact (Real.continuous_exp.comp hlog).congr fun p=>Real.exp_log (hp p.1 p.2)


/-- The actual posterior cube density is jointly continuous from
its first parameter log-jet and the spatial slice regularity. -/
theorem w1_variant_posterior_joint_continuity {ell : ℕ} {a D : ℝ}
    (ha : 0<a) (hD : 0≤D) (g : ParameterSpace ell→Phase→ℝ)
    (hp : ∀ η∈doubledParameterBox a ell,∀ z,0<g η z)
    (hc : ∀ η∈doubledParameterBox a ell,Continuous (g η))
    (hJ : W1ParameterLogJets g a D) :
    Continuous (fun p : (doubledParameterBox a ell)×Phase=>g p.1 p.2) := by
  let S := doubledParameterBox a ell
  let F (η : S) := g η
  have hL (η ξ : S) (z : Phase) : |Real.log (F η z)-Real.log (F ξ z)|≤D*‖(η:ParameterSpace ell)-ξ‖ := by
    have H := (w1_variant_doubled_convex a ell).norm_image_sub_le_of_norm_fderivWithin_le
      ((hJ z).1.differentiableOn (by norm_num)) (fun x hx=>by
        have H' := (hJ z).2 1 le_rfl (by omega) x hx
        rw [norm_iteratedFDerivWithin_one _ (w1_doubled_uniqueDiff ha ell x hx),pow_one] at H'
        exact H') ξ.property η.property
    exact H
  exact w1_variant_joint_log_lipschitz (fun η : S=>(η:ParameterSpace ell)) continuous_subtype_val F
    (fun η=>hp η η.property) (fun η=>hc η η.property) hD hL

end RieszChaos.ProofsB
