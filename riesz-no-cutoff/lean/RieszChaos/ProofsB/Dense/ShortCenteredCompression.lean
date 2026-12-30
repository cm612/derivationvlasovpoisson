module

public import RieszChaos.ProofsB.Dense.RawHSCompression
public import RieszChaos.ProofsB.InfoGram.CenteredEntry

/-! # The centered Fisher matrix shares the same raw HS compression bound -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

/-- The actual centered bump equals the raw bump less its exact
mean, as elements of the initial L² space. -/
theorem dense_centered_bump_sub_const (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ) (a : Phase) :
    infoGram_bumpLp μ m a = denseRawBumpLp μ m a - Lp.const 2 μ (bumpMass μ m a) := by
  have h1 : (infoGram_bumpLp μ m a : Phase→ℝ)=ᵐ[μ] centredBump μ m a :=
    ((centredBump_isSmoothBounded m a).memLp (μ:=μ)).coeFn_toLp
  have h2 : (denseRawBumpLp μ m a : Phase→ℝ)=ᵐ[μ] bumpAt m a :=
    ((bumpAt_isSmoothBounded m a).memLp (μ:=μ)).coeFn_toLp
  apply Lp.ext
  filter_upwards [h1,h2,Lp.coeFn_const (p:=2) (μ:=μ) (bumpMass μ m a),
    Lp.coeFn_sub (denseRawBumpLp μ m a) (Lp.const 2 μ (bumpMass μ m a))] with p h1 h2 hc hs
  rw [h1,hs,Pi.sub_apply,h2,hc]
  rfl

/-- A two-sided centered operator gives the same entries in the
centered and uncentered bump grid. -/
theorem dense_centered_short_entry (μ : Measure Phase) [IsFiniteMeasure μ]
    (X : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ) (hX : KillsConstants X)
    (hX' : KillsConstants (ContinuousLinearMap.adjoint X)) (m : ℕ) (a b : Phase) :
    inner ℝ (infoGram_bumpLp μ m a) (X (infoGram_bumpLp μ m b)) =
      inner ℝ (denseRawBumpLp μ m a) (X (denseRawBumpLp μ m b)) := by
  rw [dense_centered_bump_sub_const,dense_centered_bump_sub_const,map_sub,hX,sub_zero,inner_sub_left]
  have h : inner ℝ (Lp.const 2 μ (bumpMass μ m a)) (X (denseRawBumpLp μ m b)) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,hX',inner_zero_left]
  rw [h,sub_zero]

/-- A centered Hilbert--Schmidt error has a dimension-free squared
grid bound, without any positive long-horizon profile. -/
theorem dense_short_centered_hs_compression (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0<m) (R : ℝ) {D : ℝ} (hD : 0≤D)
    (hpos : ∀ a∈tbCentres R m,0<tbDen μ m a) (hD' : ∀ a∈tbCentres R m,tbDen μ m a≤D)
    (X : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ) (hX : IsHilbertSchmidt X)
    (hX₀ : KillsConstants X) (hX₀' : KillsConstants (ContinuousLinearMap.adjoint X)) :
    matrixHSSq (fun i j=>inner ℝ (infoGram_bumpLp μ m (tbCen R m i))
      (X (infoGram_bumpLp μ m (tbCen R m j)))) ≤ D^2*hsNormSq X hX := by
  simp_rw [dense_centered_short_entry μ X hX₀ hX₀']
  exact dense_raw_hilbert_schmidt_compression μ hm R hD hpos hD' X hX

end RieszChaos.ProofsB
