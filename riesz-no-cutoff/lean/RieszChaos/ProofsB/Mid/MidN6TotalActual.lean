module
public import RieszChaos.ProofsB.Mid.MidN6RemainderActual
public import RieszChaos.ProofsB.Mid.MidN6TotalOfBounds
public import RieszChaos.ProofsB.Mid.MidQuadInjective
public import RieszChaos.ProofsB.Mid.MidN6LinearActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Actual full N6 inner force contribution, both physical terms and exact grouped counting. Only the M3 first rows and regularity remain explicit. -/
theorem mid_N6_total_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C₁ C₂ : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C₁ ∧ 0≤C₂ ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→
    ∀ N : ℕ,0<N→∀ sourceJ : Bool,
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let F := midInnerForce α e μ
    ∀ g : Phase→Phase→Pos,Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)→
    ∀ K H M : ℝ,0≤K→0≤H→0≤M→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal H)→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖ ∂μ≤ENNReal.ofReal M)→
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},
        ⟪g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ)|
        ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal
      (C₁*e^(1+d)*H*Real.sqrt (N:ℝ)*Real.sqrt L*(shellJ B c:ℝ)*B^d+C₂*e^(1+d)*M*L*(shellJ B c:ℝ)^2*B^(2*d)) := by
  obtain ⟨L₁,C₁,hL₁,hL₁1,hC₁,HL⟩ := mid_N6_linear_actual hα hα2 hd hdhalf hdα hb hframe hχ
  obtain ⟨L₂,C₂,hL₂,hL₂1,hC₂,HR⟩ := mid_N6_remainder_actual hα hα2 hd hdhalf hdα hb hframe hχ
  refine ⟨min L₁ L₂,C₁,C₂,lt_min hL₁ hL₂,(min_le_left _ _).trans hL₁1,hC₁,hC₂,?_⟩
  intro s hs L hL hLL c B ν e hc hcB hB4 hν he he1 N hN sourceJ A μ F g hgm hgd hDgm hD2gm K H M hK hH hM hD1 hDb hDr
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := (hLL.trans (min_le_left _ _)).trans hL₁1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  have hFm := (mid_force_split_measurable α e μ).1
  let Lb := C₁*e^(1+d)*H*Real.sqrt (N:ℝ)*Real.sqrt L*(shellJ B c:ℝ)*B^d
  let Rb := C₂*e^(1+d)*M*L*(shellJ B c:ℝ)^2*B^(2*d)/(N:ℝ)^2
  have hLb : 0≤Lb := by unfold Lb; positivity [hc.trans_le hcB]
  have hRb : 0≤Rb := by unfold Rb; positivity [hc.trans_le hcB]
  have hLin := HL s hs L hL (hLL.trans (min_le_left _ _)) c B ν e hc hcB hB4 hν he he1 N
  have hRem := HR s hs L hL (hLL.trans (min_le_right _ _)) c B ν e hc hcB hB4 hν he he1 N hN
  have H' := mid_N6_total_of_bounds (μ:=μ) hN A F g sourceJ hAm hFm hgm hDgm hLb hRb
    (fun i j m hij him hjm=>hLin i j m hij him hjm sourceJ (fun i j=>fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2) hDgm H hH hD1)
  have hRem' (i j m k : Fin N) (hij : i≠j) (him : i≠m) (hjm : j≠m) (hk : k∉({i,j,m}:Finset (Fin N))) :
      (∫⁻ Z : Config N,ENNReal.ofReal |⟪g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j)-
        fderiv ℝ (fun v : Pos=>g ((Z i).1,v) (Z j)) (Z i).2 ((N:ℝ)⁻¹•A (Z i) (Z k)),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|
        ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal Rb := by
    have hh := hRem (![i,k,j,m]) (mid_quad_injective i j m k hij him hjm hk) sourceJ g hgm hgd hDgm hD2gm K M hK hM hDb hDr
    dsimp only at hh
    exact hh
  have H'' := H' (fun i j m k hij him hjm hk=>hRem' i j m k hij him hjm hk)
  refine H''.trans_eq ?_
  congr 1
  unfold Lb Rb
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
end RieszChaos.ProofsB
