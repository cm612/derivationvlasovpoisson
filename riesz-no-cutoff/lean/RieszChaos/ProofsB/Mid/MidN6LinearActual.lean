module
public import RieszChaos.ProofsB.Mid.MidN6GroupedLinear
public import RieszChaos.ProofsB.Mid.MidForceSplitMeas
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Physical N6 grouped linear term with actual centered inner force
and actual annular impulse. Only the M3 first row of the derivative
operator D and its measurability remain explicit. -/
theorem mid_N6_linear_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ N : ℕ,∀ i j m : Fin N,i≠j→i≠m→j≠m→∀ sourceJ : Bool,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F := midInnerForce α e μ
    ∀ D : Phase→Phase→(Pos→L[ℝ] Pos),Measurable (Function.uncurry D)→∀ H : ℝ,0≤H→
    (∀ i,∫⁻ j,ENNReal.ofReal ‖D i j‖ ∂μ≤ENNReal.ofReal H)→
    (∫⁻ Z : Config N,ENNReal.ofReal |⟪D (Z i) (Z j) (∑ k ∈ Finset.univ \ {i,j,m},A (Z i) (Z k)), F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|
      ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (C*e^(1+d)*H*Real.sqrt (N:ℝ)*Real.sqrt L*(shellJ B c:ℝ)*B^d) := by
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := mid_impulse_second_row hα hα2 hb hframe
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  obtain ⟨CS,hCS,HS⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  refine ⟨L₀,CR*CE,hL₀,hL₀1,mul_nonneg hCR hCE,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν he he1 N i j m hij him hjm sourceJ A μ F D hDm H hH hDr
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := hLL.trans hL₀1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  have hFm := (mid_force_split_measurable α e μ).1
  have hFr (z : Phase) : (∫⁻ m,ENNReal.ofReal ‖F z m‖ ∂μ)≤ENNReal.ofReal (CE*e^(1+d)) := by
    obtain ⟨hi,_,Hr,-⟩ := HE s hs' e he he1 z
    change Integrable (F z) μ at hi
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal Hr
  have H' := mid_N6_grouped_linear (μ:=μ) i j m hij him hjm sourceJ A F D hAm hFm hDm
    (by positivity : 0≤2*L*c^(-α))
    (by positivity [hc.trans_le hcB] : 0≤CR*Real.sqrt L*(shellJ B c:ℝ)*B^d)
    hH (by positivity : 0≤CE*e^(1+d))
    (fun x y=>(HS s hs L hL hL1 c B ν hc hcB hν (fun u=>1-u/L) hmtri htri x y).1)
    (fun x=>mid_impulse_center_exact hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri x)
    (fun x=>(HR s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) hmtri htri x).2.2.1)
    hDr hFr
  refine H'.trans_eq ?_
  congr 1
  ring
end RieszChaos.ProofsB
