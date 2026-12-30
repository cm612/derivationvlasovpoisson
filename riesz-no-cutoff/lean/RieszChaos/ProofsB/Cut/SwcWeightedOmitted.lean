module

public import RieszChaos.ProofsB.Cut.SwcWeightedOrdinary
public import RieszChaos.ProofsB.Cut.SwcGoodEdge
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set Function
open scoped ENNReal

/-- The ordinary one-row conditional first moments for either omitted mark,
including the bare force at any fixed spatial center. -/
theorem cut_swc_omitted_ordinary (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      ∀ e : Fin N × Bool, ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      let q := cut_swc_omitted i j e
      let G := {z : Phase | update Z q z ∈ cut_chart_good D s N}
      let P (z : Phase) := ENNReal.ofReal |cutEta D.χ D.row N u *
          cut_raw D n N s i j u (update Z q z)|
      let μ := vlasovMeasure (D.F N) s
      (∫⁻ z in G, P z ∂μ) ≤ ENNReal.ofReal (C₀ * signRstar D.row N ^ (1+(D.row.d : ℝ))) ∧
      ∀ ζ : Pos, (∫⁻ z in G, ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z ∂μ) ≤
        ENNReal.ofReal (C₁ * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  obtain ⟨C₀,hC₀,H₀⟩ := cut_swc_ordinary_good_fiber D hf hF ha
  obtain ⟨C₁,hC₁,H₁⟩ := cut_swc_weighted_ordinary D hf hF ha
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  filter_upwards [H₀,H₁] with N H₀ H₁
  intro s hs n hn i j hij e u hu Z q G P μ
  have hcenter (ζ : Pos) (z : Phase) :
      ‖rieszKernel D.α (ζ-position z)‖ = ‖rieszKernel D.α (position z-ζ)‖ := by
    rw [show ζ-position z = -(position z-ζ) by abel, rieszKernel_neg, norm_neg]
  have hmul (ζ : Pos) (z : Phase) : ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z =
      ENNReal.ofReal (|cutEta D.χ D.row N u * cut_raw D n N s i j u (update Z q z)| *
        ‖rieszKernel D.α (position z-ζ)‖) := by
    rw [hcenter, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_comm _ _
  rcases e with ⟨k,edge⟩
  cases edge
  · have hq : q = j := rfl
    subst q
    refine ⟨H₀ s hs n hn i j hij u ⟨hu.1.le,hu.2⟩ Z,?_⟩
    intro ζ
    simp_rw [hmul]
    exact H₁ s hs n hn i j hij u hu Z ζ
  · have hq : q = i := rfl
    subst q
    dsimp only [P]
    simp_rw [cut_triple_raw_symm D n N s i j u]
    refine ⟨H₀ s hs n hn j i hij.symm u ⟨hu.1.le,hu.2⟩ Z,?_⟩
    intro ζ
    simp_rw [hcenter, mul_comm (ENNReal.ofReal ‖rieszKernel D.α (position _ - ζ)‖),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact H₁ s hs n hn j i hij.symm u hu Z ζ

end RieszChaos.ProofsB
