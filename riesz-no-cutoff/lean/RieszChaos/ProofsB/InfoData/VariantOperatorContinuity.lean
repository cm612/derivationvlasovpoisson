module
public import RieszChaos.ProofsB.InfoData.VariantOperatorFamily
public import RieszChaos.Proofs.RegBackward1

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

/-- Uniform omitted-core Schur errors and bounded continuous cutoff
kernels imply norm continuity of the actual singular operator.
This uses an arbitrary kernel family, so a second cutoff can be
removed without changing the original variant kernel. -/
theorem w1_variant_operator_continuity_of_cutoffs {μ : Measure Phase} [IsProbabilityMeasure μ]
    (S : Set ℝ) (K : ℝ → Phase → Phase → ℝ)
    (A : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (hA : ∀ t∈S,RepresentsIntegralOperator (K t) (A t))
    (hK : ∀ t∈S,IsSchurKernel μ (K t))
    (happrox : ∀ ε>0,∃ (J : ℝ→Phase→Phase→ℝ) (M : ℝ),0≤M ∧
      (∀ t∈S,Measurable (Function.uncurry (J t))) ∧
      (∀ t∈S,∀ z w,|J t z w|≤M) ∧
      (∀ z w,ContinuousOn (fun t=>J t z w) S) ∧
      (∀ t∈S,∀ᵐ z ∂μ,∫⁻ w,‖K t z w-J t z w‖ₑ ∂μ≤ENNReal.ofReal ε) ∧
      ∀ t∈S,∀ᵐ z ∂μ,∫⁻ w,‖K t w z-J t w z‖ₑ ∂μ≤ENNReal.ofReal ε) :
    ContinuousOn A S := by
  classical
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨J,M,hM,hJ,hJb,hJc,hrow,hcol⟩ := happrox (ε/4) (by positivity)
  have hJrow (t : ℝ) (ht : t∈S) (z : Phase) : ∫⁻ w,‖J t z w‖ₑ ∂μ≤ENNReal.ofReal M := by
    refine (lintegral_mono (g:=fun _=>ENNReal.ofReal M) (fun w=>?_)).trans_eq ?_
    · rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hJb t ht z w)
    · simp
  have hJcol (t : ℝ) (ht : t∈S) (z : Phase) : ∫⁻ w,‖J t w z‖ₑ ∂μ≤ENNReal.ofReal M := by
    refine (lintegral_mono (g:=fun _=>ENNReal.ofReal M) (fun w=>?_)).trans_eq ?_
    · rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hJb t ht w z)
    · simp
  have hJop (t : S) := pr_schur_exists_operator (hJ t t.property)
    (Cr:=M.toNNReal) (Cc:=M.toNNReal) (ae_of_all _ (hJrow t t.property)) (ae_of_all _ (hJcol t t.property))
  choose B hB using hJop
  let B' (t : ℝ) := if ht : t∈S then B ⟨t,ht⟩ else 0
  have Hrep (t : ℝ) (ht : t∈S) : RepresentsIntegralOperator (J t) (B' t) := by
    simp only [B',dif_pos ht]
    exact hB ⟨t,ht⟩
  have Hcont := rb_norm_continuousOn_of_kernel hM Hrep hJ hJb hJc
  have hnear (s : ℝ) (hs : s∈S) : dist (A s) (B' s)≤ε/4 := by
    obtain ⟨hm,⟨Cr,hCr⟩,⟨Cc,hCc⟩⟩ := hK s hs
    have hiA := pr_schur_integrable_ae (μ:=μ) hm hCr hCc
    have hiB := pr_schur_integrable_ae (μ:=μ) (hJ s hs)
      (Cr:=M.toNNReal) (Cc:=M.toNNReal) (ae_of_all _ (hJrow s hs)) (ae_of_all _ (hJcol s hs))
    have H := pr_represent_sub (hA s hs) (Hrep s hs) hiA hiB
    have HH := pr_norm_of_rep (K:=fun x y=>K s x y-J s x y) (hm.sub (hJ s hs)) H (by positivity : 0≤ε/4) (by positivity : 0≤ε/4)
      (hrow s hs) (hcol s hs)
    rw [←pow_two,Real.sqrt_sq (by positivity : 0≤ε/4)] at HH
    simpa only [dist_eq_norm] using HH
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp (Hcont t ht) (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s hs hst
  have h₁ := dist_triangle (A s) (B' s) (A t)
  have h₂ := dist_triangle (B' s) (B' t) (A t)
  have h₃ := hnear s hs
  have h₄ := hnear t ht
  have h₅ := hclose hs hst
  rw [dist_comm (A t) (B' t)] at h₄
  linarith

end RieszChaos.ProofsB
