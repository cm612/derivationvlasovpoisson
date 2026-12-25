module

public import RieszChaos.ProofsB.I1Compare.Diagonal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
/-- Any two finite orthonormal families lie in a finite-dimensional subspace
with an orthonormal basis in which both expand finitely. -/
lemma exists_orthonormal_envelope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : ι → H) (c : κ → H) :
    ∃ (d : ℕ) (v : Fin d → H), Orthonormal ℝ v ∧
      (∀ k : ι, b k = ∑ i : Fin d, ⟪v i, b k⟫_ℝ • v i) ∧
      (∀ k : κ, c k = ∑ i : Fin d, ⟪v i, c k⟫_ℝ • v i) := by
  classical
  let U : Submodule ℝ H := Submodule.span ℝ (Set.range b ∪ Set.range c)
  have hfin : (Set.range b ∪ Set.range c).Finite :=
    (Set.finite_range b).union (Set.finite_range c)
  have hfd : FiniteDimensional ℝ U := by
    change FiniteDimensional ℝ (Submodule.span ℝ (Set.range b ∪ Set.range c))
    exact FiniteDimensional.span_of_finite ℝ hfin
  let vU : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U := stdOrthonormalBasis ℝ U
  let d := Module.finrank ℝ U
  let v : Fin d → H := fun i => (vU i : H)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp vU.orthonormal i j
  have hrepr : ∀ x : H, x ∈ U → x = ∑ i : Fin d, ⟪v i, x⟫_ℝ • v i := by
    intro x hx
    have h := vU.sum_repr ⟨x, hx⟩
    have h2 : ∀ i : Fin d, (vU.repr ⟨x, hx⟩).ofLp i = ⟪v i, x⟫_ℝ := by
      intro i
      rw [OrthonormalBasis.repr_apply_apply]
      rfl
    have h3 : ∑ i : Fin d, ⟪v i, x⟫_ℝ • v i = x := by
      have h' := congrArg (fun y : U => (y : H)) h
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h'
      conv_rhs => rw [← h']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2 i]
    exact h3.symm
  refine ⟨d, v, hv, ?_, ?_⟩
  · intro k
    exact hrepr (b k) (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
  · intro k
    exact hrepr (c k) (Submodule.subset_span (Or.inr ⟨k, rfl⟩))

/-! ### Weighted basis change for finite second-chaos sums -/

/-- Pure finite-sum algebra behind the weighted basis-change identity. -/
lemma weighted_matrix_algebra {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (O : κ → ι → ℝ) (X : ι → ℝ) (lam : κ → ℝ)
    (hrow : ∀ k, ∑ i : ι, O k i * O k i = 1) :
    (∑ k : κ, lam k * ((∑ i : ι, O k i * X i) ^ 2 - 1)) =
      ∑ i : ι, ∑ j : ι,
        (∑ k : κ, lam k * O k i * O k j) *
          (X i * X j - if i = j then (1 : ℝ) else 0) := by
  classical
  have hsq : ∑ i : ι, ∑ j : ι,
        (∑ k : κ, lam k * O k i * O k j) * (X i * X j) =
      ∑ k : κ, lam k * (∑ i : ι, O k i * X i) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι,
          (∑ k : κ, lam k * O k i * O k j) * (X i * X j)
        = ∑ i : ι, ∑ j : ι, ∑ k : κ,
            lam k * (O k i * O k j) * (X i * X j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : κ, ∑ i : ι, ∑ j : ι,
            lam k * (O k i * O k j) * (X i * X j) := by
          calc ∑ i : ι, ∑ j : ι, ∑ k : κ,
                lam k * (O k i * O k j) * (X i * X j)
              = ∑ i : ι, ∑ k : κ, ∑ j : ι,
                  lam k * (O k i * O k j) * (X i * X j) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact Finset.sum_comm
            _ = ∑ k : κ, ∑ i : ι, ∑ j : ι,
                  lam k * (O k i * O k j) * (X i * X j) := Finset.sum_comm
      _ = ∑ k : κ, lam k * (∑ i : ι, O k i * X i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hconst : ∑ i : ι, ∑ j : ι,
        (∑ k : κ, lam k * O k i * O k j) *
          (if i = j then (1 : ℝ) else 0) = ∑ k : κ, lam k := by
    have hinner : ∀ i : ι,
        (∑ j : ι, (∑ k : κ, lam k * O k i * O k j) *
          (if i = j then (1 : ℝ) else 0)) =
        ∑ k : κ, lam k * O k i * O k i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [if_neg (Ne.symm hji)]
        ring
      · intro hi
        exfalso
        exact hi (Finset.mem_univ i)
    calc ∑ i : ι, ∑ j : ι,
          (∑ k : κ, lam k * O k i * O k j) *
            (if i = j then (1 : ℝ) else 0)
        = ∑ i : ι, ∑ k : κ, lam k * O k i * O k i := by
          refine Finset.sum_congr rfl fun i _ => hinner i
      _ = ∑ k : κ, ∑ i : ι, lam k * O k i * O k i := Finset.sum_comm
      _ = ∑ k : κ, lam k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc ∑ i : ι, lam k * O k i * O k i
              = lam k * ∑ i : ι, O k i * O k i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = lam k := by rw [hrow k, mul_one]
  calc ∑ k : κ, lam k * ((∑ i : ι, O k i * X i) ^ 2 - 1)
      = (∑ k : κ, lam k * (∑ i : ι, O k i * X i) ^ 2) - ∑ k : κ, lam k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = (∑ i : ι, ∑ j : ι,
          (∑ k : κ, lam k * O k i * O k j) * (X i * X j)) -
        (∑ i : ι, ∑ j : ι,
          (∑ k : κ, lam k * O k i * O k j) *
            (if i = j then (1 : ℝ) else 0)) := by
        rw [hsq, hconst]
    _ = ∑ i : ι, ∑ j : ι,
          (∑ k : κ, lam k * O k i * O k j) *
            (X i * X j - if i = j then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring

/-- Weighted basis-change identity for a finite second-chaos sum: expanding a
finite orthonormal family `b` in an orthonormal family `v` gives the same
almost-everywhere value with the operator matrix in the `v` basis. -/
lemma weighted_chaos_eq_matrix (hW : IsonormalProcess μ W)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι → H) (hv : Orthonormal ℝ v)
    (b : κ → H) (hb : Orthonormal ℝ b)
    (hexp : ∀ k : κ, b k = ∑ i : ι, ⟪v i, b k⟫_ℝ • v i)
    (lam : κ → ℝ) :
    (fun ω => ∑ k : κ, lam k * ((W (b k) ω) ^ 2 - 1)) =ᵐ[μ]
      fun ω => ∑ i : ι, ∑ j : ι,
        (∑ k : κ, lam k * ⟪v i, b k⟫_ℝ * ⟪v j, b k⟫_ℝ) *
          (W (v i) ω * W (v j) ω - if i = j then (1 : ℝ) else 0) := by
  classical
  let O : κ → ι → ℝ := fun k i => ⟪v i, b k⟫_ℝ
  have hlin : ∀ᵐ ω ∂μ, (∀ k : κ, W (b k) ω = ∑ i : ι, O k i * W (v i) ω) := by
    have hall : ∀ᵐ ω ∂μ, (∀ k ∈ (Finset.univ : Finset κ),
        W (b k) ω = ∑ i ∈ (Finset.univ : Finset ι), O k i * W (v i) ω) := by
      rw [Finset.eventually_all]
      intro k _
      have h := coord_eq_finset_sum_ae hW (Finset.univ : Finset ι) (fun i => O k i) v
      have hexp' : (∑ i ∈ Finset.univ, O k i • v i) = b k := by
        simpa [O] using (hexp k).symm
      rw [hexp'] at h
      filter_upwards [h] with ω hω
      simpa using hω
    simpa using hall
  have hOrow : ∀ k : κ, ∑ i : ι, O k i * O k i = 1 := by
    intro k
    have hnorm : ‖∑ i : ι, O k i • v i‖ ^ 2 = ∑ i : ι, ‖O k i • v i‖ ^ 2 :=
      norm_sum_sq_eq_sum_norm_sq_of_orthogonal
        (v := fun i : ι => O k i • v i)
        (fun i j hij => by
          rw [inner_smul_left, inner_smul_right, hv.inner_eq_zero hij]
          simp) Finset.univ
    have hb_eq : b k = ∑ i : ι, O k i • v i := by simpa [O] using hexp k
    rw [← hb_eq] at hnorm
    rw [hb.norm_eq_one k, one_pow] at hnorm
    have hrhs : ∑ i : ι, ‖O k i • v i‖ ^ 2 = ∑ i : ι, O k i * O k i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, hv.norm_eq_one i, mul_one, sq_abs]
      ring
    rw [hrhs] at hnorm
    exact hnorm.symm
  filter_upwards [hlin] with ω hω
  have halg := weighted_matrix_algebra (O := O) (X := fun i => W (v i) ω) (lam := lam) hOrow
  have hLHS : (∑ k : κ, lam k * ((W (b k) ω) ^ 2 - 1)) =
      ∑ k : κ, lam k * ((∑ i : ι, O k i * W (v i) ω) ^ 2 - 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hω k]
  rw [hLHS]
  simpa [O] using halg



end RieszChaos.I1
