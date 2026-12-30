module

public import RieszChaos.ProofsB.InfoGram.ShortJActualGrid
public import RieszChaos.ProofsB.InfoGram.ShortObservationFactor
public import RieszChaos.ProofsB.InfoGram.CenteredGap

/-! # The only errors in the observed Fisher matrix are bounded grid errors -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Matrix
open scoped InnerProduct InnerProductSpace RealInnerProductSpace

private theorem infoGram_sq_triangle {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    matrixHSSq (X+Y) ≤ 2*(matrixHSSq X+matrixHSSq Y) := by
  unfold matrixHSSq
  simp only [Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.add_apply]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_le_sum fun j _=>by nlinarith only [sq_nonneg (X i j-Y i j)]

/-- The genuine posterior Fisher matrix is the negative first-order
kernel matrix, with a dimension-free Schatten remainder and the
separate observed-population factor. -/
theorem infoGram_short_fisher_comparison {T t : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 (T-1) f) (ht : t∈softTimeInterval T)
    (R : ℝ) {m : ℕ} (hm : 0<m) {B M W : ℝ} (hB : 0≤B) (hM : 0≤M) (hW : 0≤W)
    (hpos : ∀ a∈tbCentres R m, 0<tbDen (vlasovMeasure f 0) m a)
    (hB' : ∀ a∈tbCentres R m, tbDen (vlasovMeasure f 0) m a≤B)
    (hW' : ∀ a∈tbCentres R m, ‖infoGram_bumpLp (vlasovMeasure f 0) m a‖≤W)
    (hU : ‖D.Ufam t 0‖≤M)
    (hJ : ∀ a b,inner ℝ (infoGram_bumpLp (vlasovMeasure f 0) m a)
      (J_t D.Tfam t (infoGram_bumpLp (vlasovMeasure f 0) m b))=tbEntry D m t a b)
    (hR : IsHilbertSchmidt (schattenAdjointRemainder D t))
    (N k : ℕ) (hk : k≤N)
    (P : ParameterizedLaw (Fintype.card {z // z∈tbCentres R m})) (a : ℝ)
    (η : ParameterSpace (Fintype.card {z // z∈tbCentres R m}))
    (h0 : fisherInitial P a η =
      infoGram_bumpMatrix (vlasovMeasure f 0) R m 1)
    (h1 : fisherTime P a N t η = fun i j=>inner ℝ
      (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m i)))
      (D.Ufam t 0 (infoGram_bumpLp (vlasovMeasure f 0) m (tbCen R m j)))) :
    let n : ℝ := Fintype.card {z // z∈tbCentres R m}
    let Y : Matrix (Fin (Fintype.card {z // z∈tbCentres R m}))
        (Fin (Fintype.card {z // z∈tbCentres R m})) ℝ :=
      fun i j=>-tbEntry D m t (tbCen R m i) (tbCen R m j)
    matrixHSSq (posteriorMatrixDifference P a N k t η-Y) ≤
      2*(B^2*hsNormSq (schattenAdjointRemainder D t) hR+
        (n*(1-posteriorP N k)*(M*W)^2)^2) := by
  intro n Y
  let μ := vlasovMeasure f 0
  let b (i : Fin (Fintype.card {z // z∈tbCentres R m})) := infoGram_bumpLp μ m (tbCen R m i)
  let Q := infoGram_bumpMatrix μ R m (schattenAdjointRemainder D t)
  let Z : Matrix (Fin (Fintype.card {z // z∈tbCentres R m}))
      (Fin (Fintype.card {z // z∈tbCentres R m})) ℝ := fun i j=>(posteriorP N k-1)*inner ℝ (D.Ufam t 0 (b i)) (D.Ufam t 0 (b j))
  have ht' : t∈profileTimeInterval (T-1) := by
    simpa only [profileTimeInterval,softTimeInterval,sub_add_cancel] using ht
  obtain ⟨_,_,hR₀,hR₀'⟩ := infoGram_short_remainder_centring D ht'
  have hQ : matrixHSSq Q≤B^2*hsNormSq (schattenAdjointRemainder D t) hR :=
    dense_short_centered_hs_compression μ hm R hB hpos hB' _ hR hR₀ hR₀'
  have hp : posteriorP N k≤1 := by
    unfold posteriorP
    by_cases hN : N=0
    · simp [hN]
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)).2 (by rw [one_mul]; exact_mod_cast hk)
  have hZ := infoGram_observation_factor_bound b (D.Ufam t 0) hp hW hM
    (fun i=>hW' _ (tbCen_mem R m i)) hU
  have he : posteriorMatrixDifference P a N k t η-Y=Q+Z := by
    ext i j
    have hQij : Q i j =
        inner ℝ (b i) (A_t D.Ufam t (b j)) + tbEntry D m t (tbCen R m i) (tbCen R m j) := by
      change inner ℝ (b i) (A_t D.Ufam t (b j)+J_t D.Tfam t (b j)) = _
      rw [inner_add_right,hJ]
    have hh : inner ℝ (b i) (A_t D.Ufam t (b j)) =
        inner ℝ (D.Ufam t 0 (b i)) (D.Ufam t 0 (b j)) - inner ℝ (b i) (b j) := by
      change inner ℝ (b i) (((D.Ufam t 0)†) (D.Ufam t 0 (b j))-b j) = _
      rw [inner_sub_right,← ContinuousLinearMap.adjoint_inner_left]
      simp
    change posteriorP N k * fisherTime P a N t η i j - fisherInitial P a η i j - Y i j =
      Q i j + Z i j
    rw [h0,h1,hQij,hh]
    change posteriorP N k*inner ℝ (D.Ufam t 0 (b i)) (D.Ufam t 0 (b j)) -
      inner ℝ (b i) (b j) - -tbEntry D m t (tbCen R m i) (tbCen R m j) = _
    dsimp only [Z]
    ring
  rw [he]
  exact (infoGram_sq_triangle Q Z).trans (mul_le_mul_of_nonneg_left (add_le_add hQ hZ) (by norm_num))

end RieszChaos.ProofsB
