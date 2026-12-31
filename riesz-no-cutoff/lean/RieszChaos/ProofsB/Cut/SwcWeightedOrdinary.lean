module

public import RieszChaos.ProofsB.Cut.SwcWeightedActual
public import RieszChaos.ProofsB.Cut.SwcOrdinary

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter Function
open scoped ENNReal

/-- Bare force against the ordinary-score prediction on the actual one-row
good fibre, uniform in the spatial center and all positive offsets. -/
theorem cut_swc_weighted_ordinary (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) (ha : ∀ N, D.a N = velocityScore D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N, ∀ ζ : Pos,
      let G := {z : Phase | update Z j z ∈ cut_chart_good D s N}
      (∫⁻ z in G, ENNReal.ofReal (|cutEta D.χ D.row N u *
          cut_raw D n N s i j u (update Z j z)| * ‖rieszKernel D.α (position z-ζ)‖)
        ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  obtain ⟨C,hC,H⟩ := cut_swc_weighted_actual D hf
  obtain ⟨A,hA,hdec⟩ := s2_f_velocity_bound hf
  obtain ⟨L,hL,hLb⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨C*A*(2*L), by positivity, ?_⟩
  filter_upwards [H] with N HN
  intro s hs n hn i j hij u hu Z ζ G
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1, by linarith [hs.2]⟩
  have hρ : Measurable (D.g s) := (hf.toC2.contDiff_two s hs').continuous.measurable
  have hdec' (z : Phase) : D.g s z ≤ A * (1+‖velocity z‖^2)^(-2:ℝ) := by
    calc
      _ ≤ ‖D.g s z‖ := le_abs_self _
      _ ≤ A * (1+‖velocity z‖^2)^(-4:ℝ) := hdec s hs' z.1 z.2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by have h := sq_nonneg ‖velocity z‖; linarith : 1 ≤ 1+‖velocity z‖^2) (by norm_num)) hA
  have hsym (z : Phase) (_hz : z ∈ G) :
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u (update Z j z)
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u (update Z j z)
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ 2*L := by
    intro zi zj
    rw [ha N]
    refine (norm_sub_le _ _).trans ?_
    have ht := flowClamp_mem D.hT (s+u)
    linarith only [hLb _ ht zi, hLb _ ht zj]
  rw [hF N]
  exact HN s hs n hn i j hij u hu Z (D.g s) hρ A hA hdec' (2*L) (by positivity) ζ hsym

end RieszChaos.ProofsB
