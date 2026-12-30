module
public import RieszChaos.ProofsB.Mid.MidN8MarkedDifferenceSum
public import RieszChaos.ProofsB.Mid.MidImpulseFirstRow
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- The physical N8 marked-difference sum, using the exact actual A
first row and the weighted derivative row of the primitive, with
the force/mean kernel explicitly supplied. -/
theorem mid_N8_marked_difference_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
    ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→∀ N : ℕ,0<N→
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    ∀ (U : Phase→Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ)),
    Measurable (fun q : Phase×Phase×Phase=>U q.1 q.2.1 q.2.2)→Measurable (Function.uncurry g)→
    (∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2)→
    ∀ H : ℝ,0≤H→(∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖≤H)→
    ∀ M : ℝ≥0∞,
    (∀ (i k z : Phase),∫⁻ j,ENNReal.ofReal (‖U i j k‖*‖fderiv ℝ (fun v : Pos=>g (z.1,v) j) z.2‖) ∂μ≤M)→
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      (g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j)) (U (Z i) (Z j) (Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (C*L*(shellJ B c:ℝ)*B^(1+d))*M := by
  obtain ⟨C,hC,L₀,hL₀,hL₀1,HR⟩ := mid_impulse_first_row hα hα2 hb hframe
  refine ⟨L₀,C,hL₀,hL₀1,hC,?_⟩
  intro s hs L hL hLL c B ν hc hcB hB4 hν N hN A μ U g hUm hgm hgd hDgm H hH hDb M hrow
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAm := (mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL (hLL.trans hL₀1) hc hcB hν _ hmtri htri).1
  have hR (i : Phase) : ∫⁻ k,ENNReal.ofReal ‖A i k‖ ∂μ≤ENNReal.ofReal (C*L*(shellJ B c:ℝ)*B^(1+d)) := by
    have HH := HR s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ _ hmtri htri i
    have hI : Integrable (fun k=>‖A i k‖) μ := HH.1
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun k=>norm_nonneg (A i k))]
    exact ENNReal.ofReal_le_ofReal HH.2.2.1
  exact mid_N8_marked_difference_sum hN A U g hAm hUm hgm hgd hDgm hH hDb _ M hR hrow
end RieszChaos.ProofsB
