module
public import RieszChaos.ProofsB.Mid.MidSoftOuterCenteredRows
public import RieszChaos.ProofsB.Mid.MidRetainedT
public import RieszChaos.ProofsB.Mid.MidShellIProjection
public import RieszChaos.ProofsB.Mid.MidPrimitiveDerivativeCenter
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
/-- Unshifted residual contribution from the genuine centered
soft outer force. Its first velocity derivative is zero, so the
i projection has bounded transfer without microscopic loss. -/
theorem mid_independent_outer_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ C C₂ : ℝ,0<h₀ ∧ 0≤C ∧ 0≤C₂ ∧
    ∀ r h : ℝ, 0 < r → r ≤ h → h ≤ h₀ → ∀ s∈Icc 0 T, ∀ B : ℝ, 0 < B → B ≤ 1 → ∀ N : ℕ, 1 ≤ N →
    let p := shlP T h α χ r f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let R (i k : Phase) := regularisedKernel α χ B (position i-position k)-∫ y,regularisedKernel α χ B (position i-position y) ∂(vlasovMeasure f s)
    let μ := vlasovMeasure f s
    ∀ G : ℝ,0≤G→(∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    ∫ Z : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (Z i) (Z j) (R (Z i) (Z k))))^2
      ∂(Measure.pi fun _ : Fin N=>μ)≤240*(C*Real.sqrt h*r^d+G*C₂*B^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))^2 := by
  obtain ⟨C,hC,HC⟩ := mid_velocity_transfer_row hb
  obtain ⟨M,C₂,hM,hC₂,HR⟩ := mid_soft_outer_centered_rows hα hd hdhalf hdα hb hframe hχ
  obtain ⟨h₁,hh₁,Cp,hCp,HP⟩ := mid_primitive_second_row hα.1 hα2 hd hdα hdhalf hb hframe hχ
  obtain ⟨h₂,hh₂,Cs,hCs,HS⟩ := shl_M1_sup_thm hα.1 hα2 hd hdα hdhalf hχ hb hframe
  obtain ⟨h₃,hh₃,HGc⟩ := mid_primitive_derivative_center hα hα2 hd hdhalf hdα hb hframe hχ
  refine ⟨min 1 (min h₁ (min h₂ h₃)),C*M*Cp,C₂,by positivity,by positivity,hC₂,?_⟩
  intro r h hr hrh hh0 s hs B hB hB1 N hN p g R μ G hG hg
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h≤1 := hh0.trans (min_le_left _ _)
  have hh2 : h≤h₁ := hh0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : h≤h₂ := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh4 : h≤h₃ := hh0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨Cp₀,hCp₀,HP₀⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨hpd,hpm,hgmeas,hgb⟩ := HP₀ s hs h hh hh1
  have hpb := HS r h s hr hrh hh3 hs
  have hp2 (i : Phase) : ∫ j,p i j^2 ∂μ≤(Cp*Real.sqrt h*r^d)^2 := (HP r h hr hrh hh2 s hs i).2
  obtain ⟨hRm,hRb,hRc,hR1,hR2,hRder⟩ := HR s hs' B hB hB1
  have hRdm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) := by
    have he : (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) = fun _=>0 := funext fun q=>hRder q.1 q.2
    rw [he]
    exact measurable_const
  have hRd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>R (x,v) k) := by
    intro v
    change DifferentiableAt ℝ (fun _ : Pos=>regularisedKernel α χ B (x-position k)-∫ y,regularisedKernel α χ B (x-position y) ∂μ) v
    exact differentiableAt_const _
  let Q := 2*B^(-2+d)
  let P0 := Cs*r^(-1+d)+Cp₀*h
  have hQ : 0≤Q := by unfold Q; positivity
  have hP0 : 0≤P0 := by unfold P0; positivity
  have hRdb (i k : Phase) : ‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖≤Q := by
    rw [hRder,norm_zero]
    exact hQ
  have hRdr (k : Phase) : Integrable (fun i : Phase=>‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖) μ ∧
      ∫ i,‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖ ∂μ≤0 := by
    have he : (fun i : Phase=>‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖) = fun _=>0 := funext fun i=>by rw [hRder i k,norm_zero]
    rw [he]
    simp
  have hW (k : Phase) : ∫ i,|midVelocityTransfer f s (fun z=>R z k) i| ∂μ≤C*M := by
    simpa using (HC s hs' R hRm hRdm M 0 hR1 hRdr k).2
  have hProj := mid_vector_i_projection_of_rows hb hframe hs' p R hpd hRd hpm hRm hgmeas hRdm hP0 hQ
    (by positivity : 0≤Cp*Real.sqrt h*r^d) (mul_nonneg hC hM)
    (fun i j=>(hpb i j).trans (le_add_of_nonneg_right (by positivity)))
    hRb
    (fun i j=>(hgb i j).trans (le_add_of_nonneg_left (by positivity))) hRdb hp2 hW
  have hgc (i : Phase) (a : Pos) : ∫ j,g i j a ∂μ=0 := by
    have H := HGc r h hr hrh hh4 s hs i
    -- exact commutation with evaluation, using bounded measurable g
    have hgi : Integrable (g i) μ := (integrable_const _).mono' (hgmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hgb i))
    have hh := (ContinuousLinearMap.apply ℝ ℝ a).integral_comp_comm hgi
    change (∫ j,g i j a ∂μ)=(∫ j,g i j ∂μ) a at hh
    change (∫ j,g i j ∂μ)=0 at H
    rw [hh,H]
    rfl
  have H := mid_T_norm_of_rows hN g R hgmeas hRm (by positivity : 0≤Cp₀*h) (by positivity : 0≤2*B^(-2+d)) hG
    (by positivity : 0≤C₂*B^(-(1:ℝ)/2+d)) (by positivity : 0≤C*M*(Cp*Real.sqrt h*r^d))
    hgb hRb hgc hRc hg hR2 hProj
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
