module

public import RieszChaos.ProofsB.SigmaReduction

/-!
# Closure of the Hilbert--Schmidt class under operator-norm limits

These lemmas are the closing step used when the time-integrated generator
`∫_u^v T_s ds` is obtained as the operator-norm limit of finite dyadic-shell
sums (TeX 383--455): each shell contribution is Hilbert--Schmidt with a
summable norm bound, and the limit in operator norm is Hilbert--Schmidt.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section LimitClosure

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If `A n → A` in operator norm and the squared Hilbert--Schmidt sums of
`A n` along one fixed Hilbert basis `b` are uniformly bounded, then the squared
Hilbert--Schmidt sum of `A` along `b` is finite. -/
theorem summable_sq_of_tendsto_opNorm_fixed_basis {ι : Type*}
    (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) (An : ℕ → E →L[ℝ] E) (C : ℝ)
    (hsum : ∀ n, Summable fun i => ‖An n (b i)‖ ^ 2)
    (hbound : ∀ n, (∑' i, ‖An n (b i)‖ ^ 2) ≤ C)
    (htend : Tendsto An atTop (𝓝 A)) :
    Summable fun i => ‖A (b i)‖ ^ 2 := by
  classical
  refine summable_of_sum_le (c := C) (fun i => sq_nonneg _) ?_
  intro s
  have hcont : Continuous (fun B : E →L[ℝ] E => ∑ i ∈ s, ‖B (b i)‖ ^ 2) := by
    have heval : ∀ i : ι, Continuous (fun B : E →L[ℝ] E => B (b i)) := by
      intro i
      exact (ContinuousLinearMap.apply ℝ E (b i)).continuous
    exact continuous_finsetSum s (fun i _ => (continuous_norm.comp (heval i)).pow 2)
  have hlim : Tendsto (fun n => ∑ i ∈ s, ‖An n (b i)‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s, ‖A (b i)‖ ^ 2)) :=
    (hcont.tendsto A).comp htend
  have hb : ∀ n, ∑ i ∈ s, ‖An n (b i)‖ ^ 2 ≤ C := fun n =>
    (Summable.sum_le_tsum s (fun i _ => sq_nonneg _) (hsum n)).trans (hbound n)
  exact le_of_tendsto hlim (Eventually.of_forall hb)

omit [CompleteSpace E] in
/-- The Hilbert--Schmidt norm along any Hilbert basis is the square root of
the corresponding squared sum. -/
theorem hsNorm_eq_sqrt_tsum_along {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    hsNorm A hA = Real.sqrt (∑' i, ‖A (b i)‖ ^ 2) := by
  rw [hsNorm, hsNormSq]
  congr 1
  exact hsNormSqAlong_eq_of_basis (hsBasis A hA) b A (hsBasis_summable A hA) hb

/-- Operator-norm limits of uniformly Hilbert--Schmidt-bounded operators are
Hilbert--Schmidt. -/
theorem isHilbertSchmidt_of_tendsto_opNorm
    (A : E →L[ℝ] E) (An : ℕ → E →L[ℝ] E)
    (hAn : ∀ n, IsHilbertSchmidt (An n)) (C : ℝ)
    (hC : ∀ n, hsNorm (An n) (hAn n) ≤ C)
    (htend : Tendsto An atTop (𝓝 A)) :
    IsHilbertSchmidt A := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsum : ∀ n, Summable fun i : w => ‖An n (b i)‖ ^ 2 :=
    fun n => ps_IsHilbertSchmidt_summable_along (hAn n) b
  have hbound : ∀ n, (∑' i : w, ‖An n (b i)‖ ^ 2) ≤ C ^ 2 := by
    intro n
    have hnorm := hsNorm_eq_sqrt_tsum_along b (An n) (hAn n) (hsum n)
    have hle := hC n
    have hCnn : 0 ≤ C := (hsNorm_nonneg (An n) (hAn n)).trans hle
    have hsq : (Real.sqrt (∑' i : w, ‖An n (b i)‖ ^ 2)) ^ 2
        = ∑' i : w, ‖An n (b i)‖ ^ 2 :=
      Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _)
    calc ∑' i : w, ‖An n (b i)‖ ^ 2
        = (Real.sqrt (∑' i : w, ‖An n (b i)‖ ^ 2)) ^ 2 := hsq.symm
      _ = hsNorm (An n) (hAn n) ^ 2 := by rw [hnorm]
      _ ≤ C ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg (An n) (hAn n)) hle 2
  exact ⟨w, b, summable_sq_of_tendsto_opNorm_fixed_basis b A An (C ^ 2) hsum hbound htend⟩

/-- Operator-norm limits of Hilbert--Schmidt operators with a uniformly
bounded Hilbert--Schmidt norm (with arbitrary basis witnesses) are
Hilbert--Schmidt. -/
theorem isHilbertSchmidt_of_tendsto_opNorm_exists_bound
    (A : E →L[ℝ] E) (An : ℕ → E →L[ℝ] E)
    (hAn : ∀ n, IsHilbertSchmidt (An n))
    (hbd : ∃ C : ℝ, ∀ n, ∃ h : IsHilbertSchmidt (An n), hsNorm (An n) h ≤ C)
    (htend : Tendsto An atTop (𝓝 A)) :
    IsHilbertSchmidt A := by
  classical
  obtain ⟨C, hC⟩ := hbd
  choose h' hle using hC
  have hle' : ∀ n, hsNorm (An n) (hAn n) ≤ C := by
    intro n
    have heq : h' n = hAn n := Subsingleton.elim _ _
    simpa only [heq] using hle n
  exact isHilbertSchmidt_of_tendsto_opNorm A An hAn C hle' htend


omit [CompleteSpace E] in
/-- If every finite orthonormal family has squared image norm sum bounded by
`C`, then the squared Hilbert--Schmidt sum along any Hilbert basis is
summable. This is the closing step after testing an operator on an
increasing finite orthonormal family (the finite-rank argument of
`HSVolterra`). -/
theorem summable_sq_of_orthonormal_bound {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (C : ℝ)
    (h : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℝ e →
      ∑ i : Fin N, ‖A (e i)‖ ^ 2 ≤ C) :
    Summable fun i => ‖A (b i)‖ ^ 2 := by
  classical
  refine summable_of_sum_le (c := C) (fun i => sq_nonneg _) ?_
  intro s
  let g : Fin s.card → ι := fun j => ((s.equivFin.symm j : s) : ι)
  have hg : Function.Injective g := by
    intro j k hjk
    apply s.equivFin.symm.injective
    exact Subtype.ext hjk
  let e : Fin s.card → E := fun j => b (g j)
  have he : Orthonormal ℝ e := b.orthonormal.comp g hg
  have hbound := h s.card e he
  have hsum : ∑ j : Fin s.card, ‖A (e j)‖ ^ 2 = ∑ i ∈ s, ‖A (b i)‖ ^ 2 := by
    calc ∑ j : Fin s.card, ‖A (e j)‖ ^ 2
        = ∑ i : s, ‖A (b (i : ι))‖ ^ 2 := by
          refine Fintype.sum_equiv s.equivFin.symm (fun j => ‖A (e j)‖ ^ 2)
            (fun i : s => ‖A (b (i : ι))‖ ^ 2) ?_
          intro j
          rfl
      _ = ∑ i ∈ s, ‖A (b i)‖ ^ 2 := by
          simpa [Finset.univ_eq_attach] using Finset.sum_attach s (fun i => ‖A (b i)‖ ^ 2)
  rwa [hsum] at hbound

/-- Hilbert--Schmidt criterion from a uniform bound on all finite orthonormal
families. -/
theorem isHilbertSchmidt_of_orthonormal_bound
    (A : E →L[ℝ] E) (C : ℝ)
    (h : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℝ e →
      ∑ i : Fin N, ‖A (e i)‖ ^ 2 ≤ C) :
    IsHilbertSchmidt A := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  exact ⟨w, b, summable_sq_of_orthonormal_bound b A C h⟩

/-- Hilbert--Schmidt criterion from a bound over finite orthonormal families
indexed by arbitrary finite types. -/
theorem isHilbertSchmidt_of_orthonormal_bound_fintype
    (A : E →L[ℝ] E) (C : ℝ)
    (h : ∀ (κ : Type) [Fintype κ] (e : κ → E), Orthonormal ℝ e →
      ∑ i, ‖A (e i)‖ ^ 2 ≤ C) :
    IsHilbertSchmidt A := by
  refine isHilbertSchmidt_of_orthonormal_bound A C (fun N e he => ?_)
  exact h (Fin N) e he

end LimitClosure

end RieszChaos.ProofsB
