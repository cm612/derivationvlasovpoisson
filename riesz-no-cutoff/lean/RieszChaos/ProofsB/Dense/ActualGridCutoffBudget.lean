module

public import RieszChaos.ProofsB.Dense.ActualCutoffOperator
public import RieszChaos.ProofsB.Dense.RawCutoffCompression
public import RieszChaos.ProofsB.Dense.RawKernelEntry

/-! # The genuine omitted Coulomb core costs O(m⁻²) in squared grid norm -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric

/-- Apply the true omitted-core Schur operator to the unnormalized raw
bump grid. The matrix is of the actual time-integrated kernel
difference, not of a regularity surrogate. -/
theorem dense_actual_grid_cutoff_budget {T : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) {Φ : ℝ→ℝ→Phase→Phase} (H : IsSoftVlasovFrameOn T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {t F B R D : ℝ} {m : ℕ}
    (ht : 0≤t) (hT : 0<T) (htT : t≤T) (hm : 0<m) (hF : 0≤F) (hB : 0≤B)
    (hR : 0≤R) (hD : 0≤D)
    (hρ : ∀ s∈softTimeInterval T,∀ x, |spatialDensity f s x|≤F)
    (hψ : ∀ s∈softTimeInterval T,∀ p, ‖velocityScore f s p‖≤B)
    (hpos : ∀ a∈tbCentres R m,0<tbDen (vlasovMeasure f 0) m a)
    (hDb : ∀ a∈tbCentres R m,tbDen (vlasovMeasure f 0) m a≤D) :
    let μ := vlasovMeasure f 0
    let d := ((m:ℝ)^4)⁻¹
    let b (s : ℝ) (p q : Phase) := bKernel (pulledBackKernel 2 f Φ) s p q -
      bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p q
    let Q (p q : Phase) := ∫ s in (0:ℝ)..t,b s p q
    Measurable (fun p : ℝ×(Phase×Phase)=>
      (Ioc (0:ℝ) t).indicator (fun s=>b s p.2.1 p.2.2) p.1) →
    (∀ a∈tbCentres R m,∀ b∈tbCentres R m,
      Integrable (fun p : Phase×Phase=>bumpAt m a p.1*bumpAt m b p.2*Q p.1 p.2) (μ.prod μ)) →
    let C := 4*B*F*(∫ z in ball (0:Pos) 2, ‖rieszKernel 2 z‖)*t
    matrixHSSq (fun i j=>∫ p : Phase×Phase,
      bumpAt m (tbCen R m i) p.1*bumpAt m (tbCen R m j) p.2*Q p.1 p.2 ∂(μ.prod μ)) ≤
        D^2*((2*R+5)^6*C^2*((m:ℝ)^2)⁻¹) := by
  intro μ d b Q hMeas hInt C
  letI : IsProbabilityMeasure μ := soft_isProbabilityMeasure_zero hf hT
  have hd : 0<d := by
    have hmR : (0:ℝ)<m := by exact_mod_cast hm
    dsimp [d]
    positivity
  have hC : 0≤C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (by positivity : 0≤4*B*F)
      (integral_nonneg fun _=>norm_nonneg _)) ht
  obtain ⟨S,hS,hrep⟩ := dense_actual_cutoff_operator hf H hχ ht hT htT hd hF hB hρ hψ hMeas
  have hS' : ‖S‖≤C*((m:ℝ)^4)⁻¹ := hS.trans_eq (by dsimp only [C,d]; ring)
  have he : (fun i j=>inner ℝ (denseRawBumpLp μ m (tbCen R m i))
        (S (denseRawBumpLp μ m (tbCen R m j)))) =
      fun i j=>∫ p : Phase×Phase,
        bumpAt m (tbCen R m i) p.1*bumpAt m (tbCen R m j) p.2*Q p.1 p.2 ∂(μ.prod μ) := by
    funext i j
    exact dense_raw_kernel_entry μ m (tbCen R m i) (tbCen R m j) Q S
      (hrep _) (hInt _ (tbCen_mem R m i) _ (tbCen_mem R m j))
  rw [← he]
  exact dense_raw_cutoff_compression μ hm hR hC hD hpos hDb S hS'

end RieszChaos.ProofsB
