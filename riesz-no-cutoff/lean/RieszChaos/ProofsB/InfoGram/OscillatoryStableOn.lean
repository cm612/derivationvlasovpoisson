module

public import RieszChaos.ProofsB.InfoGram.EncounterKernelOn
public import RieszChaos.ProofsB.InfoGram.OscillatoryStable

public import RieszChaos.ProofsB.InfoGram.OscillatoryBox
public import RieszChaos.ProofsB.InfoGram.EncounterKernelUniform

/-! # The oscillatory lower bound is stable on whole initial cells -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

structure OscillatoryFrameOn {T : ℝ} {f : ℝ→Phase→ℝ}
    (D : LinearisedPropagatorData 2 T f) (M : ℝ) : Prop where
  lip : ∀ t∈profileTimeInterval T,∀ z z' : Phase, dist (D.Φ t 0 z) (D.Φ t 0 z') ≤ M*dist z z'
  flow_deriv : ∀ t∈profileTimeInterval T,∀ z : Phase,∀ u∈Icc 0 t,
    HasDerivWithinAt (fun s=>D.Φ s 0 z) (vlasovField 2 f u (D.Φ u 0 z)) (Icc 0 t) u
  score_cont : ∀ t∈profileTimeInterval T,∀ z : Phase,
    ContinuousOn (fun s=>velocityScore f s (D.Φ s 0 z)) (Icc 0 t)
  field_int : ∀ t∈profileTimeInterval T,∀ z : Phase,
    IntervalIntegrable (fun s=>⟪velocityScore f s (D.Φ s 0 z),
      rieszField 2 f s ((D.Φ s 0 z).1)⟫_ℝ) volume 0 t
  density_measurable : ∀ t∈profileTimeInterval T,Measurable (f t)

/-- Perturbing both initial points by a small multiple of (r) preserves
the lower bound and geometric separation on the actual characteristics.
Only the perturbation radius uses the Lipschitz constant of this profile. -/
theorem infoGram_oscillatory_stable_on :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
    ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
      (D : LinearisedPropagatorData 2 T f) (M : ℝ) (hM : 0≤M) (hFrame : OscillatoryFrameOn D M)
      (L CE E δ ε : ℝ) (hL : 0 < L) (hCE₀ : 0 ≤ CE) (hE : 0 ≤ E)
      (hδ : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/32) (hδθ : δ ≤ θ)
      (hCE : ∀ s ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f s x‖ ≤ CE)
      (hscore : ∀ s ∈ profileTimeInterval T, ∀ q : Phase,
        ‖L⁻¹ • velocityScore f s q-Real.cos (L*q.2 0) • infoGram_axis‖ ≤ E),
    let c₂ := δ/(8*(1+M))
    0 < c₂ ∧
      ∀ t σ r : ℝ, 0 < t → t ∈ profileTimeInterval T → σ ∈ Icc (t/4) (3*t/4) →
      0 < r → r ≤ 1 → r ≤ c₁*(t/4) → 2*(δ*r)+2*CE*t ≤ θ →
      2*E+2*L*(CE*t+δ*r) ≤ θ → 2*(1+E)*CE*t*r ≤ 1/64 →
      ∀ {p : Phase × Phase}, p ∈ infoGram_oscillatoryInitial D L ε δ σ r →
      ∀ z z' : Phase, dist z p.1 ≤ c₂*r → dist z' p.2 ≤ c₂*r →
      L/(64*r) ≤ J_kernel (pulledBackKernel 2 f D.Φ) t z z' ∧
        (∀ s ∈ Icc 0 t, (r+|s-σ|)/4 ≤ ‖(D.Φ s 0 z).1-(D.Φ s 0 z').1‖) ∧
        ‖(D.Φ σ 0 z).1-(D.Φ σ 0 z').1‖ ≤ 2*r := by
  obtain ⟨θ,c₁,hθ,hθ',hc₁,hc₁',H⟩ := infoGram_encounter_kernel_on
  refine ⟨θ,c₁,hθ,hθ',hc₁,hc₁',?_⟩
  intro T f D M hM hFrame L CE E δ ε hL hCE₀ hE hδ hε hε' hδθ hCE hscore
  intro c₂
  refine ⟨by dsimp [c₂]; positivity,?_⟩
  intro t σ r ht htT hσ hr hr₁ hrt hgeom hsmall herr p hp z z' hz hz'
  have hσP : σ ∈ profileTimeInterval T := ⟨by linarith [hσ.1],by linarith [hσ.2,htT.2]⟩
  let u := D.Φ σ 0 p.1
  let u' := D.Φ σ 0 p.2
  let v := u.2
  let v' := u'.2
  let e := infoGram_transverse infoGram_axis (v-v')
  have hbox : u.1 ∈ closedBall (0:Pos) 1 ∧ v ∈ infoGram_velocitySlice false L ε ∧
      v' ∈ infoGram_velocitySlice true L ε ∧ u'.1 ∈ closedBall (u.1-r • e) (δ/2*r) := hp
  obtain ⟨hw,hw',he,hort,haxis,hv,hv'⟩ := infoGram_velocity_geometry L ε hε hε' hbox.2.1 hbox.2.2.1
  have haxis₀ : ‖infoGram_axis‖ = 1 := by simp [infoGram_axis]
  have hclose (q q' : Phase) (hq : dist q q' ≤ c₂*r) :
      ‖D.Φ σ 0 q-D.Φ σ 0 q'‖ ≤ δ*r/8 := by
    rw [← dist_eq_norm]
    apply (hFrame.lip σ hσP q q').trans
    have hm : M*c₂ ≤ δ/8 := by
      dsimp only [c₂]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hq hM).trans (by
      rw [← mul_assoc,show δ*r/8 = δ/8*r by ring]
      exact mul_le_mul_of_nonneg_right hm hr.le)
  have hu := hclose z p.1 hz
  have hu' := hclose z' p.2 hz'
  have hδr : δ*r/8 ≤ δ*r := by nlinarith
  have hx : ‖(D.Φ σ 0 z).1-u.1‖ ≤ δ*r/8 := (norm_fst_le (D.Φ σ 0 z-u)).trans hu
  have hx' : ‖(D.Φ σ 0 z').1-u'.1‖ ≤ δ*r/8 := (norm_fst_le (D.Φ σ 0 z'-u')).trans hu'
  have hY₀ : ‖u.1-u'.1-r • e‖ ≤ δ/2*r := by
    have h := hbox.2.2.2
    rw [mem_closedBall,dist_comm,dist_eq_norm,sub_right_comm] at h
    exact h
  have hY : ‖(D.Φ σ 0 z).1-(D.Φ σ 0 z').1-r • e‖ ≤ δ*r := by
    rw [show (D.Φ σ 0 z).1-(D.Φ σ 0 z').1-r • e =
      (D.Φ σ 0 z).1-u.1 + (u.1-u'.1-r • e) - ((D.Φ σ 0 z').1-u'.1) by abel]
    exact (norm_sub_le _ _).trans (by
      have hh := norm_add_le ((D.Φ σ 0 z).1-u.1) (u.1-u'.1-r • e)
      nlinarith)
  exact H L CE E (δ*r) δ t σ r hL hCE₀ hE ht (hFrame.flow_deriv t htT) (hFrame.score_cont t htT)
    (hFrame.field_int t htT) hσ hr hrt hδθ hgeom hsmall herr
    (fun s hs=>hCE s ⟨hs.1,hs.2.trans htT.2⟩)
    infoGram_axis e v v' haxis₀ he hort hw hw' haxis hv hv' (fun s hs=>hscore s ⟨hs.1,hs.2.trans htT.2⟩) z z' 
    (((norm_snd_le (D.Φ σ 0 z-u)).trans hu).trans hδr)
    (((norm_snd_le (D.Φ σ 0 z'-u')).trans hu').trans hδr) hY

end RieszChaos
