module
public import RieszChaos.ProofsB.Mid.MidN7LinearIBP
public import RieszChaos.ProofsB.Mid.MidN7ILinearRow
public import RieszChaos.ProofsB.Mid.MidActualTransferRows
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000
/-- Physical i-linear projection at fixed k, before the exact 1/N
coefficient. The force is velocity-independent, the transfer row
is C L² B^d, and the g second row supplies G. -/
theorem mid_N7_i_linear_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
    ∀ c B ν e : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→0<e→e≤1→
    ∀ sourceJ : Bool,∀ k : Phase,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F (i j : Phase) := midOuterForce α e μ (if sourceJ then j else i)
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j, Differentiable ℝ (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    ∀ Q G : ℝ,0≤Q→0≤G→(∀ i j,‖g i j‖≤Q)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤Q)→
    (∀ i : Phase,∫ j,‖g i j‖^2 ∂μ≤G^2)→
    (∫ q : Phase×Phase,(∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v) q.1) i.2 (A i k),F i q.1 q.2⟫_ℝ ∂μ)^2 ∂(μ.prod μ))≤
      (C*e^(-(1:ℝ)/2+d)*(shellJ B c+1:ℕ)*L^2*B^d*G)^2 := by
  obtain ⟨CR,hCR,HR⟩ := mid_actual_transfer_rows hα hα2 hb hframe hχ
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  obtain ⟨CS,hCS,HS⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  obtain ⟨CW,hCW,HW⟩ := mid_velocity_transfer_bound hb
  refine ⟨CR*CE,mul_nonneg hCR hCE,?_⟩
  intro s hs L hL hL1 c B ν e hc hcB hBL hB2 hν hν1 he he1 sourceJ k A μ F g hgm hgd hDgm Q G hQ hG hgb hDgb hgr
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hADm⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  change Measurable (Function.uncurry A) at hAm
  change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>A (q.1.1,v) q.2) q.1.2) at hADm
  have hAd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>A (x,v) k) :=
    fun v=>(mid_actual_impulse_velocity_derivative hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri x v k).differentiableAt
  let MA := 2*L*c^(-α)+CS*L*(c^(-(1+α))+ν⁻¹*c^(-α))
  have hMA : 0≤MA := by unfold MA; positivity
  have hAb (i : Phase) : ‖A i k‖≤MA := (HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).1.trans (le_add_of_nonneg_right (by positivity))
  have hADb (i : Phase) : ‖fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2‖≤MA :=
    (HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri i k).2.trans (le_add_of_nonneg_left (by positivity))
  let W (i : Phase) := midVelocityTransfer f s (fun z=>A z k) i
  have hWm : Measurable W := by
    have hm : Measurable (fun i : Phase=>(i,k)) := measurable_id.prodMk measurable_const
    change Measurable ((fun q : Phase×Phase=>midVelocityTransfer f s (fun z=>A z q.2) q.1) ∘ (fun i : Phase=>(i,k)))
    exact (mid_velocity_transfer_measurable hb hs' A hAm hADm).comp hm
  have hWb (i : Phase) : |W i|≤2*CW*MA :=
    (HW s hs' (fun z=>A z k) i).trans ((mul_le_mul_of_nonneg_left (add_le_add (hAb i) (hADb i)) hCW).trans_eq (by ring))
  have hWr : ∫ i,|W i| ∂μ≤CR*(shellJ B c+1:ℕ)*L^2*B^d :=
    (HR s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα k).2.2.1
  have hFm : Measurable (fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2) := by
    have hm : Measurable (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)) := by
      cases sourceJ
      · exact measurable_fst.prodMk measurable_snd.snd
      · exact measurable_snd.fst.prodMk measurable_snd.snd
    change Measurable (Function.uncurry (midOuterForce α e μ) ∘ (fun q : Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2)))
    exact (mid_force_split_measurable α e μ).2.comp hm
  have hFb (i j m : Phase) : ‖F i j m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFr (i j : Phase) : ∫ m,‖F i j m‖^2 ∂μ≤(CE*e^(-(1:ℝ)/2+d))^2 :=
    (HE s hs' e he he1 (if sourceJ then j else i)).2.2.2.2.2.2
  have hIBP (j m : Phase) : (∫ i,⟪fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2 (A i k),F i j m⟫_ℝ ∂μ)=
      ∫ i,W i*⟪g i j,F i j m⟫_ℝ ∂μ := by
    have hmapJ : Measurable (fun i : Phase=>(i,j)) := measurable_id.prodMk measurable_const
    have hmapK : Measurable (fun i : Phase=>(i,k)) := measurable_id.prodMk measurable_const
    have hmapF : Measurable (fun i : Phase=>(i,j,m)) := measurable_id.prodMk measurable_const
    have hgm' : Measurable (fun i=>g i j) := by
      change Measurable (Function.uncurry g ∘ (fun i : Phase=>(i,j)))
      exact hgm.comp hmapJ
    have hAm' : Measurable (fun i=>A i k) := by
      change Measurable (Function.uncurry A ∘ (fun i : Phase=>(i,k)))
      exact hAm.comp hmapK
    have hFm' : Measurable (fun i=>F i j m) := by
      change Measurable ((fun q : Phase×Phase×Phase=>F q.1 q.2.1 q.2.2) ∘ (fun i : Phase=>(i,j,m)))
      exact hFm.comp hmapF
    have hDgm' : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>g (z.1,v) j) z.2) := by
      change Measurable ((fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2) ∘ (fun z : Phase=>(z,j)))
      exact hDgm.comp hmapJ
    have hADm' : Measurable (fun z : Phase=>fderiv ℝ (fun v : Pos=>A (z.1,v) k) z.2) := by
      change Measurable ((fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>A (q.1.1,v) q.2) q.1.2) ∘ (fun z : Phase=>(z,k)))
      exact hADm.comp hmapK
    exact mid_N7_linear_ibp hb hframe hs' (fun z=>g z j) (fun z=>A z k) (fun z=>F z j m)
      (fun x=>hgd x j) (fun x=>hAd x k)
      (fun x v w=>by cases sourceJ <;> rfl) hgm' hAm' hFm' hDgm' hADm' hQ hMA (by positivity)
      (fun z=>hgb z j) (fun z=>hDgb z j) hAb hADb (fun z=>hFb z j m)
  simp_rw [hIBP]
  have H := mid_N7_i_linear_row (μ:=μ) W g F hWm hgm hFm (by positivity : 0≤2*CW*MA) hQ (by positivity : 0≤2*Real.sqrt (e^(-(2*α))))
    (by positivity [hc.trans_le hcB] : 0≤CR*(shellJ B c+1:ℕ)*L^2*B^d) hG (by positivity : 0≤CE*e^(-(1:ℝ)/2+d))
    hWb hgb hFb hWr hgr hFr
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
