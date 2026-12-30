module

public import RieszChaos.ProofsB.Dense.ShortActualEntrySplit
public import RieszChaos.ProofsB.Dense.ShortRegularisedGroupPhysical
public import RieszChaos.ProofsB.Dense.RetainedDiagonalTransfer

/-! # The actual uncut retained diagonal has the smaller ξ⁷ coefficient -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

noncomputable def denseShortDiagonalCoeff (R F S D : ℝ) : ℝ :=
  4*D^2*(64*(5*S)^2*F^2*((8*648*224)*Real.pi^2*tbW^2*R^3))

noncomputable def denseShortDiagonalRemainder (R₀ F B E D ξ : ℝ) : ℝ :=
  8*D^2*(2*B*E+2*B*(ξ^2)⁻¹)^2+
    2*D^2*((2*R₀+5)^6*(4*B*F*(∫ z in ball (0:Pos) 2, ‖rieszKernel 2 z‖))^2)

set_option maxHeartbeats 1200000 in
theorem dense_short_retained_diagonal_explicit {T τ : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hT : 0 < T)
    {Φ : ℝ→ℝ→Phase→Phase} (H : IsSoftVlasovFrameOn T f Φ)
    (hComp : ∀ t s r z,Φ t s (Φ s r z)=Φ t r z)
    (hConv : ∀ s∈Icc 0 τ,∀ t∈Icc 0 τ,∀ (y v w : Pos) (d : ℝ),0 < d →
      (∫⁻ z : Pos,ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)))
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    {R R₀ F B E S D : ℝ} (hR : 0 ≤ R) (hR₀ : 0 ≤ R₀) (hF : 0 ≤ F)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hρ : ∀ s∈softTimeInterval T,∀ x, |spatialDensity f s x| ≤ F)
    (hbound : ∀ s∈softTimeInterval T,∀ z : Phase,f s z ≤ F)
    (hψ : ∀ s∈softTimeInterval T,∀ z : Phase,‖velocityScore f s z‖ ≤ B)
    (hscore : ∀ s∈softTimeInterval T,∀ z z' : Phase,
      ‖velocityScore f s z-velocityScore f s z'‖ ≤ S*phaseDist z z')
    (hField : ∀ d : ℝ,0 < d → ∀ s∈softTimeInterval T,∀ x : Pos,
      ‖regularisedRieszField 2 χ d f s x‖ ≤ E)
    (hΦm : Measurable (fun z : (ℝ×ℝ)×Phase=>Φ z.1.1 z.1.2 z.2))
    {Cr : ℝ≥0∞} (hCr : Cr < ⊤)
    (hrow : ∀ s∈softTimeInterval T,∀ z,
      ∫⁻ q,‖pulledBackKernel 2 f Φ s z q‖ₑ ∂(vlasovMeasure f 0) ≤ Cr) :
    let d₀ := denseShortDiagonalCoeff R F S D
    ∀ ξ : ℝ,0 < ξ → ξ ≤ 1/8 →
      let E₀ := denseShortDiagonalRemainder R₀ F B E D ξ
      ∀ (m : ℕ),2 ≤ m →
        ∀ t : ℝ,t∈softTimeInterval T → t ≤ 1 → 2*t ≤ τ →
        1/(2*(m:ℝ)) ≤ ξ/4 →
        (∀ s∈Ioc (0:ℝ) t,∀ z : Phase,‖(Φ s 0 z).2-z.2‖ ≤ ξ/4) →
        (∀ s∈Ioc (0:ℝ) t,∀ a∈tbCentres R₀ m,∀ p∈ball a (1/(2*(m:ℝ))),
          (Φ s 0 p).1∈closedBall (0:Pos) R) →
        (∀ a∈tbCentres R₀ m,0 < tbDen (vlasovMeasure f 0) m a ∧ tbDen (vlasovMeasure f 0) m a ≤ D) →
        ∀ v w : Pos,1 ≤ ‖v-w‖ →
        let V := denseVelocityGroup (tbCentres R₀ m) v ξ
        let W := denseVelocityGroup (tbCentres R₀ m) w ξ
        (∑ q ∈ ((V∪W) ×ˢ (V∪W)).filter (fun p=>denseVelocitySide v ξ p.1=denseVelocitySide v ξ p.2),
          (infoGramShortTbEntry f Φ m t q.1 q.2)^2) ≤ d₀*ξ^7*(t*Real.log m)+E₀ := by
  intro d₀ ξ hξ hξmax E₀
  let μ := vlasovMeasure f 0
  let Hf : SoftVlasovFrameFields T f Φ := ⟨H.identity,H.composition,H.contDiffOn,
    H.contDiffOn_backward,H.deriv,H.pushes_measure,H.pushes_measure_backward⟩
  let c := (8*648*224)*Real.pi^2*tbW^2*R^3
  let A := 64*(5*S)^2*F^2*c
  let J := ∫ z in ball (0:Pos) 2, ‖rieszKernel 2 z‖
  let C₁ := 4*B*F*J
  let Z := (2*R₀+5)^6*C₁^2
  have hA : 0 ≤ A := by dsimp [A,c]; positivity
  let C := 2*B*E+2*B*(ξ^2)⁻¹
  intro m hm t ht ht1 htτ hmξ hVel hX hDen v w hsep V W
  have hm₀ : 0 < m := by omega
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < ((m:ℝ)^4)⁻¹ := by positivity
  have hs {s : ℝ} (hs : s∈Ioc (0:ℝ) t) : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans ht.2⟩
  have hξ1 : ξ ≤ 1 := by linarith
  let K (a b : Phase) := ∫ p : Phase×Phase,bumpAt m a p.1*bumpAt m b p.2*
      J_kernel (regularisedPulledBackKernel 2 χ (((m:ℝ)^4)⁻¹) f Φ) t p.1 p.2 ∂(μ.prod μ)
  obtain ⟨Q,hQ,hQb⟩ := dense_short_actual_entry_split hf H hχ ht hT hm₀ hF hB hR₀ hD
    hρ hψ hCr hrow (fun a ha=>(hDen a ha).1) (fun a ha=>(hDen a ha).2)
  have hQ' : matrixHSSq (fun i j=>Q (tbCen R₀ m i) (tbCen R₀ m j)) ≤ D^2*Z := by
    refine hQb.trans ?_
    change D^2*((2*R₀+5)^6*(C₁*t)^2*((m:ℝ)^2)⁻¹) ≤ _
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht1,mul_nonneg ht.1 (sub_nonneg.mpr ht1)]
    have hm' : ((m:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    calc
      _ = D^2*Z*(t^2*((m:ℝ)^2)⁻¹) := by dsimp [Z]; ring
      _ ≤ D^2*Z*1 := by
        gcongr
        exact (mul_le_mul ht' hm' (by positivity) (by norm_num)).trans_eq (by ring)
      _ = _ := mul_one _
  have hGroup (y : Pos) :
      let G := denseVelocityGroup (tbCentres R₀ m) y ξ
      ∑ q∈G ×ˢ G,(K q.1 q.2)^2 ≤ D^2*(A*t*ξ^7*Real.log m+2*C^2*t^2) := by
    intro G
    have hsub : G⊆tbCentres R₀ m := Finset.filter_subset _ _
    obtain ⟨hU,hcell⟩ := dense_retained_cell_envelope G m Φ y hmξ
      (fun p hp=>(Finset.mem_filter.mp hp).2) hVel (fun s hs a ha=>hX s hs a (hsub ha))
    exact dense_short_regularised_group_physical hf hT Hf hComp hConv hχ hm hξ hξ1
      ht.1 ht1 ht.2 htτ hR hF hB hE hS hD y hΦm G hsub
      (fun a ha=>⟨(hDen a (hsub ha)).1.le,(hDen a (hsub ha)).2⟩) hU hcell
      (fun s hst=>hbound s (hs hst)) (fun s hst=>hψ s (hs hst))
      (fun s hst=>hscore s (hs hst)) (fun s hst=>hField _ hd s (hs hst))
  have h := dense_retained_diagonal_transfer R₀ m v w hξmax hsep (infoGramShortTbEntry f Φ m t)
    K Q (fun a _ b _=>hQ a b) hQ' (hGroup v) (hGroup w)
  refine h.trans ?_
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht1,mul_nonneg ht.1 (sub_nonneg.mpr ht1)]
  change _ ≤ 4*D^2*A*ξ^7*(t*Real.log m)+(8*D^2*C^2+2*D^2*Z)
  nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 8*D^2*C^2 by positivity)]

end RieszChaos.ProofsB
