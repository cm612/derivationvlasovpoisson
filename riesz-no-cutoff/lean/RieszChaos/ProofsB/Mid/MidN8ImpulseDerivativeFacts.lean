module
public import RieszChaos.ProofsB.Mid.MidActualWeightedImpulseRows
public import RieszChaos.ProofsB.Mid.MidActualWeightedSecondImpulseRows
public import RieszChaos.ProofsB.Mid.MidSecondImpulseMeas
public import RieszChaos.ProofsB.Mid.MidMutualOuterFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
/-- Actual A's two velocity differential rows, in the common order
(i,k), and the corresponding mutual-force-weighted rows for D'A. -/
theorem mid_N8_impulse_derivative_facts {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) {ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C Cw : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤Cw ∧
    ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→∀ c B ν d : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→0≤d→d≤2-α→
    let A := n2A α f χ B c ν L s Φ
    let μ := vlasovMeasure f s
    let Q (srcK : Bool) (i k : Phase) :=
      if srcK then ‖fderiv ℝ (fun a : Pos=>A i (k.1,a)) k.2‖ else ‖fderiv ℝ (fun a : Pos=>A (i.1,a) k) i.2‖
    let R := C*(shellJ B c+1 : ℕ)*L^2*B^d
    let Rw := Cw*(shellJ B c+1 : ℕ)*(c^(-ε)*B^(2-α)+ν⁻¹*B^(4-2*α)+L^2*B^d)
    (∀ srcK,Measurable (Function.uncurry (Q srcK))) ∧
    (∀ srcK i,∫⁻ k,ENNReal.ofReal (Q srcK i k) ∂μ≤ENNReal.ofReal R) ∧
    (∀ srcK i,∫⁻ k,ENNReal.ofReal (Q srcK i k*‖rieszKernel α (position i-position k)‖) ∂μ≤ENNReal.ofReal Rw) := by
  obtain ⟨C₁,hC₁,H₁⟩ := mid_actual_impulse_derivative_rows hα hα2 hb hframe hχ
  obtain ⟨C₂,hC₂,H₂⟩ := mid_actual_second_impulse_derivative_rows hα hα2 hb hframe hχ
  obtain ⟨W₁,hW₁,L₁,hL₁,hL₁1,HW₁⟩ := mid_actual_weighted_impulse_rows hα hα2 hε hε1 hb hframe hχ
  obtain ⟨W₂,hW₂,L₂,hL₂,hL₂1,HW₂⟩ := mid_actual_weighted_second_impulse_rows hα hα2 hε hε1 hb hframe hχ
  refine ⟨min L₁ L₂,max C₁ C₂,max W₁ W₂,by positivity,(min_le_left _ _).trans hL₁1,
    hC₁.trans (le_max_left _ _),hW₁.trans (le_max_left _ _),?_⟩
  intro s hs L hL hLL c B ν d hc hcB hBL hB2 hν hν1 hd hdα A μ Q R Rw
  have hL₁' : L≤L₁ := hLL.trans (min_le_left _ _)
  have hL₂' : L≤L₂ := hLL.trans (min_le_right _ _)
  have hL1 := hL₁'.trans hL₁1
  have hB : 0<B := hc.trans_le hcB
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  have hQm (srcK : Bool) : Measurable (Function.uncurry (Q srcK)) := by
    cases srcK
    · exact (mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri).2.norm
    · exact (mid_second_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri).norm
  refine ⟨hQm,?_,?_⟩
  · intro srcK i
    have hQr : Integrable (Q srcK i) μ ∧ ∫ k,Q srcK i k ∂μ≤R := by
      cases srcK
      · have H := H₁ s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα _ hmtri htri i
        exact ⟨H.1,H.2.2.1.trans (by unfold R; gcongr; exact le_max_left _ _)⟩
      · have H := H₂ s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα _ hmtri htri i
        exact ⟨H.2.1,H.2.2.2.trans (by unfold R; gcongr; exact le_max_right _ _)⟩
    have hQ0 (k : Phase) : 0≤Q srcK i k := by cases srcK <;> exact norm_nonneg _
    rw [←ofReal_integral_eq_lintegral_ofReal hQr.1 (ae_of_all _ hQ0)]
    exact ENNReal.ofReal_le_ofReal hQr.2
  · intro srcK i
    let F (k : Phase) := ‖rieszKernel α (position i-position k)‖*Q srcK i k
    have hFr : Integrable F μ ∧ ∫ k,F k ∂μ≤Rw := by
      cases srcK
      · have H := HW₁ s hs L hL hL₁' c B ν d hc hcB hBL hB2 hν hν1 hd hdα _ hmtri htri (position i) i
        exact ⟨H.1,H.2.2.1.trans (by unfold Rw; gcongr; exact le_max_left _ _)⟩
      · have H := HW₂ s hs L hL hL₂' c B ν d hc hcB hBL hB2 hν hν1 hd hdα _ hmtri htri (position i) i
        exact ⟨H.2.1,H.2.2.2.trans (by unfold Rw; gcongr; exact le_max_right _ _)⟩
    have hF0 (k : Phase) : 0≤F k := by cases srcK <;> exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have he (k : Phase) : Q srcK i k*‖rieszKernel α (position i-position k)‖=F k := mul_comm _ _
    simp_rw [he]
    rw [←ofReal_integral_eq_lintegral_ofReal hFr.1 (ae_of_all _ hF0)]
    exact ENNReal.ofReal_le_ofReal hFr.2
end RieszChaos.ProofsB
