module

public import RieszChaos.ProofsB.Cut.AsmNorm

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped BigOperators

/-- The signed tapered switch discrepancy has first norm controlled by
the positive E3 cost. Its Newton–Vlasov direction is evaluated at the
same initial configuration as the switch. -/
theorem cut_asm_switchcost_l1 (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) {B : ℝ} :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let Δ (Z : Config N) (i : Fin N) :=
      ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
    let Q (i j : Fin N) (u : ℝ) (Z : Config N) :=
      cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
        fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)
    (∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc 0 h)).prod μ)) →
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (0 : ℝ)..h, ∫ Z : Config N, |Q i j u Z| ∂μ) ≤ B →
    configL1Norm (D.F N) s (fun Z => (N : ℝ)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..h, (1-u/h) * Q i j u Z) ≤ B := by
  intro h μ Δ Q hQ hE3
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  exact (cut_asm_taper_l1 (signH_pos D.row hN) Q hQ).trans hE3

end RieszChaos.ProofsB
