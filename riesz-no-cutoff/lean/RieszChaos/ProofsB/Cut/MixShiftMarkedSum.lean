module
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixJetMeanRows
public import RieszChaos.ProofsB.Cut.MixJetImpulseRows
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Cut.DefectMeas
public import RieszChaos.ProofsB.Mid.MidUniformE2Marked
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 670000 in
theorem cut_mix_shift_marked_sum (Lw : CutTrial)
    (hm : CutMixture Lw.α Lw.T Lw.g Lw.flow.Φ Lw.F)
    {d : ℝ} (hα2 : Lw.α ≤ 2) (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-Lw.α) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ ∀ s∈Icc 0 Lw.T,∀ L : ℝ,0<L→L≤L₀→
    ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→∀ N : ℕ,0<N→
    let A := n2A Lw.α (Lw.F N) Lw.χ B c ν L s Lw.flow.Φ
    let μ := vlasovMeasure (Lw.F N) s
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
  obtain ⟨C,hC,L₀,hL₀,hL₀1,HR⟩ := cut_mix_impulse_norm_rows Lw hm hα2
  refine ⟨L₀,C,hL₀,hL₀1,hC,?_⟩
  intro s hs L hL hLL c B ν hc hcB hB4 hν N hN A μ U g hUm hgm hgd hDgm H hH hDb M hrow
  let _ : IsProbabilityMeasure μ := Lw.prob N hN s (profileTimeInterval_subset hs)
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hAm := cut_mix_shift_A_meas Lw hm hN hc hcB hν hL.le (hLL.trans hL₀1) hs
  have hR (i : Phase) : ∫⁻ k,ENNReal.ofReal ‖A i k‖ ∂μ≤ENNReal.ofReal (C*L*(shellJ B c:ℝ)*B^(1+d)) := by
    have HH := (HR N hN s hs L hL hLL c B ν d hc hcB hB4 hν hd hdhalf hdα _ hmtri htri).1
    have hI : Integrable (fun k=>‖A i k‖) μ := HH.1 i
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun k=>norm_nonneg (A i k))]
    exact ENNReal.ofReal_le_ofReal (HH.2.2.1 i)
  exact mid_N8_marked_difference_sum hN A U g hAm hUm hgm hgd hDgm hH hDb _ M hR hrow

end RieszChaos.ProofsB
