module

public import RieszChaos.ProofsB.Cut.SwcCrude
public import RieszChaos.ProofsB.S10.R1.R1Bad

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option maxHeartbeats 500000 in
/-- First moment of the actual switch edge on a rare event, from the
Newton-force moment under the sampling law and a symbol bound there. -/
theorem cut_swc_rare_edge (D : CutTrial) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n N : ℕ), 1 ≤ N →
    signA D.row N + 2 * signRstar D.row N ≤ 1 →
    ∀ s ∈ profileTimeInterval D.T, ∀ (i j : Fin N) (e : Fin N × Bool) {u : ℝ}, 0 ≤ u →
    ∀ U : Set (Config N), MeasurableSet U → ∀ B E M P : ℝ,
    0 ≤ B → 0 ≤ E → 0 ≤ M → 0 ≤ P →
    (∀ x : Pos, ‖rieszField D.α D.g s x‖ ≤ E) →
    (∀ Z ∈ U,
      let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z
      let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z
      ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
    let μ := productLaw (D.F N) s N
    let H (Z : Config N) :=
      1 + ∑ p : Fin N, (‖velocity (Z p)‖ + ‖S10.newtonAccel D.α N Z p‖)
    Measurable H → μ.real U ≤ P →
    (∫⁻ Z, ENNReal.ofReal (H Z ^ (4 / 3 : ℝ)) ∂μ) ≤ ENNReal.ofReal M →
    (∫⁻ Z in U, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂μ) ≤
      ENNReal.ofReal (C * B * (1 + E) * (signm D.row N / signB D.row N) *
        (signA D.row N) ^ (-2 + (D.row.d : ℝ)) *
        M ^ (3/4 : ℝ) * P ^ (1/4 : ℝ)) := by
  obtain ⟨C,hC,hcrude⟩ := cut_swc_edge_crude D
  refine ⟨C,hC,?_⟩
  intro n N hN hsmall s hs i j e u hu U hU B E M P hB hE hM hP hf hsym μ H hH hp hm
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  let Q := C * B * (1 + E) * (signm D.row N / signB D.row N) *
    (signA D.row N) ^ (-2 + (D.row.d : ℝ))
  have hQ : 0 ≤ Q := by
    have ha := signA_pos D.row hN
    have hb := signB_pos D.row hN
    have hh := signm_pos D.row hN
    dsimp [Q]
    positivity
  have hH₀ (Z : Config N) : 0 ≤ H Z :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
  have htail := S10.R1.holder_bad_lintegral_le (μ := μ) hU hH hH₀ hM hm hp hP
  calc
    _ ≤ ∫⁻ Z in U, ENNReal.ofReal Q * ENNReal.ofReal (H Z) ∂μ := by
      apply setLIntegral_mono' hU
      intro Z hZ
      rw [← ENNReal.ofReal_mul hQ]
      exact ENNReal.ofReal_le_ofReal (hcrude n N hN hsmall s i j e hu Z hB hE hf (hsym Z hZ))
    _ = ENNReal.ofReal Q * (∫⁻ Z in U, ENNReal.ofReal (H Z) ∂μ) :=
      lintegral_const_mul _ hH.ennreal_ofReal
    _ ≤ ENNReal.ofReal Q * ENNReal.ofReal (M ^ (3/4 : ℝ) * P ^ (1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left htail bot_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hQ]
      congr 1
      dsimp [Q]
      ring

end RieszChaos.ProofsB
