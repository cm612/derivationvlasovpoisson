module

public import RieszChaos.ProofsB.Cut.SwcRestrictedFiber
public import RieszChaos.ProofsB.Cut.ForestSymbolLocal
public import RieszChaos.ProofsB.S11DetForce02
public import RieszChaos.ProofsB.Cut.SwcGoodEdge
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set Function
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The polynomial-symbol conditional moments on the truncated good event, for both omitted marks. -/
theorem cut_swc_omitted_polynomial (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds D.T a) (heq : ∀ N, D.a N = a)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n → ∀ i j : Fin N, i ≠ j →
      ∀ e : Fin N × Bool, ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      let q := cut_swc_omitted i j e
      let G := {z : Phase | update Z q z ∈ cut_tri_good_marks D s N δ}
      let P (z : Phase) := ENNReal.ofReal |cutEta D.χ D.row N u *
          cut_raw D n N s i j u (update Z q z)|
      let μ := vlasovMeasure (D.F N) s
      (∫⁻ z in G, P z ∂μ) ≤ ENNReal.ofReal (C₀ * (N : ℝ)^η * signRstar D.row N ^ (1+(D.row.d : ℝ))) ∧
      ∀ ζ : Pos, (∫⁻ z in G, ENNReal.ofReal ‖rieszKernel D.α (ζ-position z)‖ * P z ∂μ) ≤
        ENNReal.ofReal (C₁ * (N : ℝ)^η * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  obtain ⟨δ,hδ,hδη,B,hB,HB⟩ := cut_visit_symbol_local D hf ha heq hη
  obtain ⟨C₀,hC₀,H₀⟩ := cut_swc_restricted_fiber D hf hF
  obtain ⟨C₁,hC₁,H₁⟩ := cut_swc_restricted_weighted_fiber D hf hF
  refine ⟨δ,hδ,hδη,C₀*B,C₁*B,by positivity,by positivity,?_⟩
  filter_upwards [H₀,H₁,HB,S11.eventually_scale_small D.row D.hrow] with N H₀ H₁ HB hsmall
  intro s hs n hn i j hij e u hu Z q G P μ
  have hG : MeasurableSet G :=
    (cut_tri_good_marks_measurable D hf s hs N δ).preimage (measurable_update Z)
  have hsub : G ⊆ {z : Phase | update Z q z ∈ cut_chart_good D s N} :=
    fun _ hz => hz.1
  let b := B*(N : ℝ)^η
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsym (i' j' : Fin N) (hhij : i' ≠ j') (z : Phase) (hz : z ∈ G) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i' j' i' u (update Z q z)
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i' j' j' u (update Z q z)
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ b :=
    HB s hs n hn i' j' (update Z q z) hhij hz u ⟨hu.1.le,hu.2⟩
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
    refine ⟨(H₀ s hs n hn i j hij u ⟨hu.1.le,hu.2⟩ Z G hG hsub b hb (hsym i j hij)).trans_eq ?_,?_⟩
    · congr 1
      unfold b
      ring
    intro ζ
    simp_rw [hmul]
    exact (H₁ s hs n hn i j hij u hu Z ζ G hG hsub b hb (hsym i j hij)).trans_eq
      (by congr 1; unfold b; ring)
  · have hq : q = i := rfl
    subst q
    dsimp only [P]
    simp_rw [cut_triple_raw_symm D n N s i j u]
    refine ⟨(H₀ s hs n hn j i hij.symm u ⟨hu.1.le,hu.2⟩ Z G hG hsub b hb (hsym j i hij.symm)).trans_eq ?_,?_⟩
    · congr 1
      unfold b
      ring
    intro ζ
    simp_rw [hcenter, mul_comm (ENNReal.ofReal ‖rieszKernel D.α (position _ - ζ)‖),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact (H₁ s hs n hn j i hij.symm u hu Z ζ G hG hsub b hb (hsym j i hij.symm)).trans_eq
      (by congr 1; unfold b; ring)

end RieszChaos.ProofsB
