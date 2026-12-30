module
public import RieszChaos.ProofsB.Mid.MidN6RemainderOfRows
public import RieszChaos.ProofsB.Mid.MidN6LinearActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Actual four-mark quadratic remainder with the physical A/N shift,
centered inner force and exact reference product. The only open
quantitative input is M3's first row for the vector Hessian of g. -/
theorem mid_N6_remainder_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ N : ℕ,0<N→∀ p : Fin 4→Fin N,Function.Injective p→∀ sourceJ : Bool,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F := midInnerForce α e μ
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)→
    ∀ K M : ℝ,0≤K→0≤M→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖ ∂μ≤ENNReal.ofReal M)→
    let Rem (i k j : Phase) := g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j-
      fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2 ((N:ℝ)⁻¹•A i k)
    (∫⁻ Z : Config N,ENNReal.ofReal |⟪Rem (Z (p 0)) (Z (p 1)) (Z (p 2)),F (if sourceJ then Z (p 2) else Z (p 0)) (Z (p 3))⟫_ℝ|
      ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (C*e^(1+d)*M*L*(shellJ B c:ℝ)^2*B^(2*d)/(N:ℝ)^2) := by
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := mid_impulse_second_row hα hα2 hb hframe
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  refine ⟨L₀,CR^2*CE,hL₀,hL₀1,by positivity,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν he he1 N hN p hp sourceJ A μ F g hgm hgd hDgm hD2gm K M hK hM hDb hDr Rem
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := hLL.trans hL₀1
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  change Measurable (Function.uncurry A) at hAm
  have hFm := (mid_force_split_measurable α e μ).1
  have hFr (z : Phase) : (∫⁻ m,ENNReal.ofReal ‖F z m‖ ∂μ)≤ENNReal.ofReal (CE*e^(1+d)) := by
    obtain ⟨hi,_,Hr,-⟩ := HE s hs' e he he1 z
    change Integrable (F z) μ at hi
    rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal Hr
  let R := CR*Real.sqrt L*(shellJ B c:ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hArI (i : Phase) : Integrable (fun k=>‖A i k‖^2) μ :=
    (HR s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) hmtri htri i).1
  have hAr (i : Phase) : ∫ k,‖A i k‖^2 ∂μ≤R^2 :=
    (HR s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) hmtri htri i).2.2.1
  have H := mid_N6_remainder_of_rows (μ:=μ) hN p hp sourceJ A F hAm hFm hR (by positivity : 0≤CE*e^(1+d)) hArI hAr hFr
    g hgm hgd hDgm hD2gm hK hM hDb hDr
  refine H.trans_eq ?_
  congr 1
  unfold R
  have hbpow : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
