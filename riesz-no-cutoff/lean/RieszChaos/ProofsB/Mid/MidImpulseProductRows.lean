module

public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Mid.MidN2Products

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Product of any two actual weighted N2 impulses, both label
orientations, at C L J² B^(2d). In particular A·LU/L has exactly
C J²B^(2d), the shifted N4 single projection weight. -/
theorem mid_impulse_product_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ c B ν d : ℝ,0<c→c≤B→4*B≤1→0<ν→0≤d→d<1/2→d≤2-α→
      ∀ χ,SmoothCutoff χ→∀ w₁ w₂ : ℝ→ℝ,Measurable w₁→Measurable w₂→
      (∀ u∈Icc 0 L,|w₁ u|≤1)→(∀ u∈Icc 0 L,|w₂ u|≤1)→∀ p : Phase,
      let U (w : ℝ→ℝ) (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      Integrable (fun z=>‖U w₁ p z‖*‖U w₂ p z‖) μ ∧ Integrable (fun z=>‖U w₁ z p‖*‖U w₂ z p‖) μ ∧
      (∫ z,‖U w₁ p z‖*‖U w₂ p z‖ ∂μ)≤C*L*(shellJ B c : ℝ)^2*B^(2*d) ∧
      (∫ z,‖U w₁ z p‖*‖U w₂ z p‖ ∂μ)≤C*L*(shellJ B c : ℝ)^2*B^(2*d) := by
  obtain ⟨C,hC,u₀,hu₀,hu₀1,H⟩ := mid_impulse_second_row hα hα2 hbase hframe
  refine ⟨C^2,sq_nonneg _,u₀,hu₀,hu₀1,?_⟩
  intro s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w₁ w₂ hw₁ hw₂ hwb₁ hwb₂ p U μ
  let R := C*Real.sqrt L*(shellJ B c : ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have he : R*R=C^2*L*(shellJ B c : ℝ)^2*B^(2*d) := by
    have he' : (B^d)^2=B^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
    calc R*R=R^2 := by ring
      _=_ := by unfold R; rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,he']
  have h1 := H s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w₁ hw₁ hwb₁ p
  have h2 := H s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w₂ hw₂ hwb₂ p
  have hrow (F G : Phase→Pos)
      (hFI : Integrable (fun z=>‖F z‖^2) μ) (hGI : Integrable (fun z=>‖G z‖^2) μ)
      (hFb : (∫ z,‖F z‖^2 ∂μ)≤R^2) (hGb : (∫ z,‖G z‖^2 ∂μ)≤R^2) :
      Integrable (fun z=>‖F z‖*‖G z‖) μ ∧ (∫ z,‖F z‖*‖G z‖ ∂μ)≤C^2*L*(shellJ B c : ℝ)^2*B^(2*d) := by
    obtain ⟨hI,hb⟩ := mid_row_product_bound (fun z=>‖F z‖) (fun z=>‖G z‖)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _) hFI hGI hR hR
      ((Real.sqrt_le_sqrt hFb).trans_eq (Real.sqrt_sq hR)) ((Real.sqrt_le_sqrt hGb).trans_eq (Real.sqrt_sq hR))
    exact ⟨hI,hb.trans_eq he⟩
  obtain ⟨hI,hR1⟩ := hrow (U w₁ p) (U w₂ p) h1.1 h2.1 h1.2.2.1 h2.2.2.1
  obtain ⟨hI',hR'⟩ := hrow (fun z=>U w₁ z p) (fun z=>U w₂ z p) h1.2.1 h2.2.1 h1.2.2.2 h2.2.2.2
  exact ⟨hI,hI',hR1,hR'⟩

end RieszChaos.ProofsB
