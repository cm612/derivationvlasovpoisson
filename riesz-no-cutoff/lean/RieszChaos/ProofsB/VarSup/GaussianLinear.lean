module

public import RieszChaos.Infra.SecondChaos

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

/-- An isonormal process is almost surely linear on each fixed pair of inputs. -/
theorem varSup_gaussian_linear {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) (x y : H) (r s : ℝ) :
    ∀ᵐ z ∂μ, W (r • x + s • y) z = r * W x z + s * W y z := by
  let a := coordLp hW (r • x + s • y)
  let b := r • coordLp hW x + s • coordLp hW y
  have horth (v : H) : ⟪a - b, coordLp hW v⟫_ℝ = 0 := by
    simp only [a, b, inner_sub_left, inner_add_left, real_inner_smul_left,
      coordLp_inner, sub_self]
  have hab : a = b := by
    have ha : ⟪a - b, a⟫_ℝ = 0 := horth (r • x + s • y)
    have hb : ⟪a - b, b⟫_ℝ = 0 := by
      simp only [b, inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
    have hself : ⟪a - b, a - b⟫_ℝ = 0 := by rw [inner_sub_right, ha, hb, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  have hcoe : (a : Ω → ℝ) =ᵐ[μ] (b : Ω → ℝ) :=
    Eventually.of_forall fun z => congrArg (fun v : Lp ℝ 2 μ => v z) hab
  filter_upwards [hcoe, coeFn_coordLp hW (r • x + s • y), coeFn_coordLp hW x,
    coeFn_coordLp hW y, Lp.coeFn_add (r • coordLp hW x) (s • coordLp hW y),
    Lp.coeFn_smul r (coordLp hW x), Lp.coeFn_smul s (coordLp hW y)]
    with z habz ha hx hy hadd hr hs
  change (coordLp hW (r • x + s • y) : Ω → ℝ) z = (b : Ω → ℝ) z at habz
  rw [ha] at habz
  change (b : Ω → ℝ) z = ((r • coordLp hW x : Lp ℝ 2 μ) : Ω → ℝ) z +
    ((s • coordLp hW y : Lp ℝ 2 μ) : Ω → ℝ) z at hadd
  rw [habz, hadd, hr, hs]
  change r * (coordLp hW x : Ω → ℝ) z + s * (coordLp hW y : Ω → ℝ) z = _
  rw [hx, hy]

/-- An isonormal process sends each fixed finite linear combination to the
corresponding linear combination of its coordinates almost surely. -/
theorem varSup_gaussian_sum {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : H → Ω → ℝ}
    (hW : IsonormalProcess μ W) {ι : Type*} (x : ι → H) (r : ι → ℝ) (F : Finset ι) :
    ∀ᵐ z ∂μ, W (∑ i ∈ F, r i • x i) z = ∑ i ∈ F, r i * W (x i) z :=
  coord_eq_finset_sum_ae hW F r x

end RieszChaos.ProofsB
