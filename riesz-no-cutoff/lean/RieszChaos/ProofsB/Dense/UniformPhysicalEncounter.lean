module

public import RieszChaos.ProofsB.Dense.UniformEncounterCore
public import RieszChaos.ProofsB.Dense.UniformShortFrame
public import RieszChaos.ProofsB.SoftBetaContinuity

/-! # Uniform encounter constants are selected before the final physical horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

set_option maxHeartbeats 900000 in
/-- The short physical time may be chosen after the velocity aperture.
The clamped field is used to state the intermediate uniform encounter
lemma on a fixed time window, but every final kernel entry lies inside
the original physical time strip. -/
theorem dense_uniform_physical_encounter (κ B E W V : ℝ)
    (hκ : 0 < κ) (hB : 0 ≤ B) (hE : 0 ≤ E) (hW : 1 ≤ W) (hV : 0 ≤ V) :
    ∃ θ : ℝ,0 < θ ∧ θ < 1/100 ∧ ∀ ε : ℝ,0 < ε →
      ∃ δ t₁ c u : ℝ,0 < δ ∧ δ ≤ 1/100 ∧ 0 < t₁ ∧ t₁ ≤ 1 ∧
        0 < c ∧ 0 < u ∧ u ≤ 1 ∧
      ∀ {T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase},
        0 < T → SoftProfileCoulomb T f →
        CoulombCutoff.IsTimeDepFlow (softFrameVF T f) Φ →
        Continuous (fun p : (ℝ×ℝ)×Phase=>Φ p.1.1 p.1.2 p.2) →
        ∀ (v w e : Pos),‖e‖=1 → ⟪e,v-w⟫_ℝ=0 → 1 ≤ ‖v-w‖ → ‖v-w‖ ≤ W →
        ‖v‖+‖w‖ ≤ V → κ ≤ ⟪velocityScore f 0 (0,v)-velocityScore f 0 (0,w),e⟫_ℝ →
        (∀ s∈softTimeInterval T,∀ z,‖velocityScore f s z‖ ≤ B) →
        (∀ s∈softTimeInterval T,∀ x,‖rieszField 2 f s x‖ ≤ E) →
        (∀ s∈softTimeInterval T,∀ z,|s| < ε → ‖z-(0,v)‖ < ε →
          ‖velocityScore f s z-velocityScore f 0 (0,v)‖ < θ/2) →
        (∀ s∈softTimeInterval T,∀ z,|s| < ε → ‖z-(0,w)‖ < ε →
          ‖velocityScore f s z-velocityScore f 0 (0,w)‖ < θ/2) →
        ∀ t∈Ioc 0 t₁,t ≤ T → ∀ σ∈Icc (t/4) (3*t/4),∀ r∈Ioc 0 (u*t),∀ z z' : Phase,
          (Φ σ 0 z,Φ σ 0 z')∈tbStates 0 v w e δ r →
          c/r ≤ J_kernel (pulledBackKernel 2 f Φ) t z z' ∧
          (∀ s∈Icc 0 t,(r+|s-σ|)/4 ≤ ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
          ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,hθ,hθ₁,hCore⟩ := dense_uniform_encounter_core_on 1 κ B E W V one_pos hκ hB hE hW hV
  refine ⟨θ,hθ,hθ₁,?_⟩
  intro ε hε
  obtain ⟨δ,t₁,c,u,hδ,hδ₁,ht₁,_,ht₁',hc,hu,hu₁,h⟩ := hCore ε hε
  refine ⟨δ,t₁,c,u,hδ,hδ₁,ht₁,ht₁',hc,hu,hu₁,?_⟩
  intro T f Φ hT hf hΦ hΦc v w e he hort hsep hW' hV' htrans hScore hField hmodV hmodW
  let g (s : ℝ) := f (softTimeClamp T s)
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  have hCl₀ := softTimeClamp_eq_of_mem h0
  have hPsi (z : Phase) : Continuous (fun s=>velocityScore g s (Φ s 0 z)) := by
    have hv : Continuous (fun s : ℝ=>Φ s 0 z) :=
      hΦc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact (soft_velocityScore_continuousOn hf hT).comp_continuous
      ((continuous_softTimeClamp T).prodMk hv)
      (fun s=>⟨softTimeClamp_mem hT s,mem_univ _⟩)
  have hFieldC (z : Phase) : Continuous (fun s=>rieszField 2 g s ((Φ s 0 z).1)) := by
    have hv : Continuous (fun s : ℝ=>Φ s 0 z) :=
      hΦc.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact (soft_rieszField_continuousOn hf).comp_continuous
      ((continuous_softTimeClamp T).prodMk (continuous_fst.comp hv))
      (fun s=>⟨softTimeClamp_mem hT s,mem_univ _⟩)
  have hmodBound (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (hs' : |s| < ε) : |softTimeClamp T s| < ε := by
    rw [abs_of_nonneg (softTimeClamp_mem hT s).1,abs_of_nonneg hs.1] at *
    exact (max_le hs.1 (min_le_right _ _)).trans_lt hs'
  have hAt0 : g 0=f 0 := by dsimp [g]; rw [hCl₀]
  have hScore₀ : velocityScore g 0=velocityScore f 0 := by
    unfold velocityScore
    simp only [hAt0]
  have hEnc := h g Φ
    (fun z s _=>(hΦ.deriv 0 z s).hasDerivWithinAt)
    (fun z=>(hPsi z).continuousOn)
    (fun z s _=>((hPsi z).inner (hFieldC z)).intervalIntegrable _ _)
    0 v w e he hort hsep hW' hV' (by rw [hScore₀]; exact htrans)
    (fun s _=>hScore (softTimeClamp T s) (softTimeClamp_mem hT s))
    (fun s _=>hField (softTimeClamp T s) (softTimeClamp_mem hT s))
    (fun s z hs hεs hz=>by rw [hScore₀]; exact hmodV _ (softTimeClamp_mem hT s) z (hmodBound s hs hεs) hz)
    (fun s z hs hεs hz=>by rw [hScore₀]; exact hmodW _ (softTimeClamp_mem hT s) z (hmodBound s hs hεs) hz)
  intro t ht htT σ hσ r hr z z' hbox
  obtain ⟨hl,hsep',hsep''⟩ := hEnc t ht σ hσ r hr z z' hbox
  refine ⟨hl.trans_eq ?_,hsep',hsep''⟩
  unfold J_kernel
  rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans htT⟩
  have he' : g s=f s := by dsimp [g]; rw [softTimeClamp_eq_of_mem hs']
  simp only [bKernel,symmetrisedKernel,transposedKernel,pulledBackKernel,linearisedKernel,
    linearisedForceKernel,rieszField,spatialDensity,velocityScore,he']

end RieszChaos.ProofsB
