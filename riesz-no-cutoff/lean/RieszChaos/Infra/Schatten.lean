module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert–Schmidt and Schatten `S_4` operators and kernels

Foundation layer for the operator and integral-kernel notions used in
`Coulomb-subcritical-rev1.tex` (TeX 172–194 and 475–494): the Hilbert–Schmidt
class and norm for bounded operators on real Hilbert spaces, the Schatten
`S_4` class via the adjoint composite, Hilbert–Schmidt integral kernels on
`μ.prod μ`, their Hilbert–Schmidt norm, symmetric/self-adjoint kernels, and
the kernel–operator bridge.

Open proof nodes (`sorry`): the Hilbert–Schmidt kernel-to-operator bridge
(`isHilbertSchmidt_of_representsIntegralOperator`) and the symmetry-to-self-adjoint
kernel bridge (`isSelfAdjoint_of_representsIntegralOperator`). Basis independence
(`hsNormSqAlong_eq_of_basis`) is proved.

Not defined here (design blockers): general Schatten `S_q` norms for `q > 2`
(TeX 3111–3128) are deferred to the B19 module. The trace-log functional
`m(A) = 1/2 tr(A − log(I + A))` (TeX 189–192) is deliberately left to
`RieszChaos/Infra/Gaussian.lean` rather than represented by a scalar
placeholder: Mathlib v4.37.0 has no packaged trace-class/trace theory on
infinite-dimensional Hilbert spaces, its continuous functional calculus
logarithm is set up for complex Hilbert-space operators rather than directly
for real `E →L[ℝ] E`, and a faithful spectral series
`1/2 ∑_j (λ_j − log(1 + λ_j))` requires an eigenbasis/spectral decomposition
of self-adjoint Hilbert–Schmidt operators that Mathlib does not package as a
usable Hilbert-basis API.
-/

@[expose] public section

namespace RieszChaos

open MeasureTheory
open scoped InnerProduct InnerProductSpace

universe u

/-! ### Hilbert–Schmidt bounded operators and Schatten `S_4` (TeX 184–192, 475–494) -/

section OperatorLayer

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded real operator `A : E →L[ℝ] E` on a real Hilbert space `E` is
Hilbert–Schmidt if there exists a Hilbert basis `b` (indexed by a subtype
`w : Set E`) for which the squared norms `‖A (b i)‖²` are summable.
This is the existential-basis characterisation; basis independence is recorded
as the open lemma `hsNormSqAlong_eq_of_basis`. (TeX 184–186, 476–481.) -/
def IsHilbertSchmidt (A : E →L[ℝ] E) : Prop :=
  ∃ w : Set E, ∃ b : HilbertBasis w ℝ E, Summable fun i : w => ‖A (b i)‖ ^ 2

/-- Squared Hilbert–Schmidt norm along a fixed Hilbert basis `b`:
`∑' i, ‖A (b i)‖²`. This total definition uses Mathlib's `tsum` convention
(value `0` if the family is not summable); it is used only with `Summable`
hypotheses. (TeX 184–186, 476–481.) -/
noncomputable def hsNormSqAlong {ι : Type*} (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E) : ℝ :=
  ∑' i, ‖A (b i)‖ ^ 2

/-- The Hilbert-basis datum (index subtype and basis) selected from a proof of
`IsHilbertSchmidt A` by classical choice. (TeX 184–186, 476–481.) -/
noncomputable def hsBasisData (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    Σ w : Set E, HilbertBasis w ℝ E :=
  let h : ∃ w : Set E, ∃ b : HilbertBasis w ℝ E,
      Summable fun i : w => ‖A (b i)‖ ^ 2 := hA
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

/-- The Hilbert basis selected from a proof of `IsHilbertSchmidt A` by classical
choice. (TeX 184–186, 476–481.) -/
noncomputable def hsBasis (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    HilbertBasis (hsBasisData A hA).1 ℝ E :=
  (hsBasisData A hA).2

/-- The selected basis `hsBasis A hA` witnesses summability of the squared image
norms. (TeX 184–186, 476–481.) -/
theorem hsBasis_summable (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    Summable fun i : (hsBasisData A hA).1 => ‖A (hsBasis A hA i)‖ ^ 2 := by
  classical
  unfold hsBasisData hsBasis
  exact Classical.choose_spec (Classical.choose_spec (show ∃ w : Set E, ∃ b : HilbertBasis w ℝ E,
    Summable fun i : w => ‖A (b i)‖ ^ 2 from hA))

/-- Squared Hilbert–Schmidt norm of a Hilbert–Schmidt operator `A`, computed in
the basis `hsBasis A hA` chosen from the proof of `IsHilbertSchmidt A`.
(TeX 184–186, 476–481.) -/
noncomputable def hsNormSq (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) : ℝ :=
  hsNormSqAlong (hsBasis A hA) A

/-- The Hilbert–Schmidt norm `‖A‖_HS = (∑' i, ‖A (b i)‖²)^{1/2}` of a
Hilbert–Schmidt operator `A`. (TeX 184–186, 476–481.) -/
noncomputable def hsNorm (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) : ℝ :=
  Real.sqrt (hsNormSq A hA)

/-- The squared Hilbert–Schmidt norm equals the basis sum selected in `hsBasis`.
(TeX 184–186, 476–481.) -/
theorem hsNormSq_eq_tsum (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    hsNormSq A hA = ∑' i : (hsBasisData A hA).1, ‖A (hsBasis A hA i)‖ ^ 2 := rfl

/-- The squared Hilbert–Schmidt norm is nonnegative. (TeX 184–186, 476–481.) -/
theorem hsNormSq_nonneg (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    0 ≤ hsNormSq A hA := by
  rw [hsNormSq_eq_tsum]
  exact tsum_nonneg fun _ => sq_nonneg _

/-- The Hilbert–Schmidt norm is nonnegative. (TeX 184–186, 476–481.) -/
theorem hsNorm_nonneg (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    0 ≤ hsNorm A hA :=
  Real.sqrt_nonneg _

/-- The square of the Hilbert–Schmidt norm is the squared Hilbert–Schmidt sum.
(TeX 184–186, 476–481.) -/
theorem hsNorm_sq (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    hsNorm A hA ^ 2 = hsNormSq A hA :=
  Real.sq_sqrt (hsNormSq_nonneg A hA)

variable {ι ι' : Type*}

private lemma summable_double_inner_sq
    (b : HilbertBasis ι ℝ E) (b' : HilbertBasis ι' ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable (fun p : ι × ι' => ‖⟪b' p.2, A (b p.1)⟫_ℝ‖ ^ 2) := by
  refine (summable_prod_of_nonneg (f := fun p : ι × ι' => ‖⟪b' p.2, A (b p.1)⟫_ℝ‖ ^ 2)
    (fun p => sq_nonneg _)).2 ⟨?_, ?_⟩
  · intro i
    exact b'.summable_norm_inner_sq (A (b i))
  · simpa only [b'.tsum_norm_inner_sq] using hb

private lemma summable_norm_adjoint_sq [CompleteSpace E]
    (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖(A†) (b i)‖ ^ 2 := by
  let f : ι × ι → ℝ := fun p => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    simpa only [f] using b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
      _ = ‖(A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b j)‖ ^ 2 := funext h_eq
  rwa [hfun] at hf_swap

private lemma tsum_norm_adjoint_sq_eq [CompleteSpace E]
    (b : HilbertBasis ι ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2) :
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  let f : ι → ι → ℝ := fun i j => ‖⟪b j, A (b i)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable (f i) := by
    intro i
    exact b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f i j := by
    simpa only [f, b.tsum_norm_inner_sq] using hb
  have hf_prod : Summable (fun p : ι × ι => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_uncurry : Summable (Function.uncurry f) := hf_prod
  calc
    ∑' i, ‖(A†) (b i)‖ ^ 2 = ∑' j, ∑' i, f i j := by
      apply tsum_congr
      intro j
      calc
        ‖(A†) (b j)‖ ^ 2 = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 :=
          (b.tsum_norm_inner_sq ((A†) (b j))).symm
        _ = ∑' i, f i j := by
          apply tsum_congr
          intro i
          simp only [f]
          rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b j), real_inner_comm]
    _ = ∑' i, ∑' j, f i j := Summable.tsum_comm hf_uncurry
    _ = ∑' i, ‖A (b i)‖ ^ 2 := by
      apply tsum_congr
      intro i
      exact b.tsum_norm_inner_sq (A (b i))

/-- Basis independence of the squared Hilbert–Schmidt sum, proved by
double Parseval expansion and nonnegative `tsum` interchange. -/
theorem hsNormSqAlong_eq_of_basis
    (b : HilbertBasis ι ℝ E) (b' : HilbertBasis ι' ℝ E) (A : E →L[ℝ] E)
    (hb : Summable fun i => ‖A (b i)‖ ^ 2)
    (hb' : Summable fun i' => ‖A (b' i')‖ ^ 2) :
    hsNormSqAlong b A = hsNormSqAlong b' A := by
  have : CompleteSpace E :=
    (completeSpace_congr (e := b.repr.toEquiv) b.repr.isometry.isUniformEmbedding).mpr inferInstance
  let f : ι → ι' → ℝ := fun i j => ‖⟪b' j, A (b i)⟫_ℝ‖ ^ 2
  have hf_i : ∀ i, Summable (f i) := by
    intro i
    exact b'.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f i j := by
    simpa only [f, b'.tsum_norm_inner_sq] using hb
  have hf_prod : Summable (fun p : ι × ι' => f p.1 p.2) :=
    (summable_prod_of_nonneg (f := fun p : ι × ι' => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hf_i, hf_outer⟩
  have hf_uncurry : Summable (Function.uncurry f) := hf_prod
  calc
    hsNormSqAlong b A = ∑' i, ‖A (b i)‖ ^ 2 := rfl
    _ = ∑' i, ∑' j, f i j := by
      apply tsum_congr
      intro i
      exact (b'.tsum_norm_inner_sq (A (b i))).symm
    _ = ∑' j, ∑' i, f i j := (Summable.tsum_comm hf_uncurry).symm
    _ = ∑' j, ‖(A†) (b' j)‖ ^ 2 := by
      apply tsum_congr
      intro j
      calc
        ∑' i, f i j = ∑' i, ‖⟪b i, (A†) (b' j)⟫_ℝ‖ ^ 2 := by
          apply tsum_congr
          intro i
          simp only [f]
          rw [← ContinuousLinearMap.adjoint_inner_left A (b i) (b' j), real_inner_comm]
        _ = ‖(A†) (b' j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b' j))
    _ = ∑' j, ‖A (b' j)‖ ^ 2 := tsum_norm_adjoint_sq_eq b' A hb'
    _ = hsNormSqAlong b' A := rfl


/-- The zero operator is Hilbert–Schmidt (non-vacuity example).
(TeX 184–186, 476–481.) -/
theorem isHilbertSchmidt_zero [CompleteSpace E] : IsHilbertSchmidt (0 : E →L[ℝ] E) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨w, b, ?_⟩
  simp

/-- Scalar multiples of Hilbert–Schmidt operators are Hilbert–Schmidt.
(TeX 184–186, 476–481.) -/
theorem isHilbertSchmidt_smul (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) (c : ℝ) :
    IsHilbertSchmidt (c • A) := by
  rcases hA with ⟨w, b, hb⟩
  refine ⟨w, b, ?_⟩
  have hfun : (fun i : w => ‖(c • A) (b i)‖ ^ 2) =
      fun i : w => c ^ 2 * ‖A (b i)‖ ^ 2 := by
    funext i
    simp [norm_smul, mul_pow]
  rw [hfun]
  exact hb.mul_left (c ^ 2)

/-- Nonzero rank-one operators are Hilbert–Schmidt: by Parseval,
`∑' i, ‖rankOne ℝ x y (b i)‖² = ‖x‖² ‖y‖²`. (TeX 184–186, 476–481.) -/
theorem isHilbertSchmidt_rankOne [CompleteSpace E] (x y : E) :
    IsHilbertSchmidt (InnerProductSpace.rankOne ℝ x y) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  refine ⟨w, b, ?_⟩
  have hfun : (fun i : w => ‖(InnerProductSpace.rankOne ℝ x y) (b i)‖ ^ 2) =
      fun i : w => ‖x‖ ^ 2 * ‖⟪b i, y⟫_ℝ‖ ^ 2 := by
    funext i
    rw [InnerProductSpace.rankOne_apply, real_inner_comm y (b i)]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfun]
  exact (b.summable_norm_inner_sq y).mul_left (‖x‖ ^ 2)

/-- The squared Hilbert–Schmidt norm of the zero operator is zero for any
selected basis. (TeX 184–186, 476–481.) -/
theorem hsNormSq_zero (h : IsHilbertSchmidt (0 : E →L[ℝ] E)) :
    hsNormSq (0 : E →L[ℝ] E) h = 0 := by
  rw [hsNormSq_eq_tsum]
  simp

/-- The Hilbert–Schmidt norm of the zero operator is zero. (TeX 184–186,
476–481.) -/
theorem hsNorm_zero (h : IsHilbertSchmidt (0 : E →L[ℝ] E)) :
    hsNorm (0 : E →L[ℝ] E) h = 0 := by
  rw [hsNorm, hsNormSq_zero h, Real.sqrt_zero]

/-- The Hilbert–Schmidt norm vanishes on any operator equal to zero.
(TeX 184–186, 476–481.) -/
theorem hsNorm_eq_zero_of_eq_zero (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    (hA0 : A = 0) : hsNorm A hA = 0 := by
  cases hA0
  exact hsNorm_zero hA

/-- A bounded real operator is self-adjoint if and only if it equals its
adjoint. (TeX 184–188.) -/
theorem isSelfAdjoint_iff_adjoint_eq [CompleteSpace E] (A : E →L[ℝ] E) :
    IsSelfAdjoint A ↔ A† = A :=
  ContinuousLinearMap.isSelfAdjoint_iff'

/-- A bounded real operator `A` belongs to the Schatten class `S_4` if and only
if its adjoint composite `A† ∘L A` is Hilbert–Schmidt. Equivalently
`tr((A†A)²) < ∞`, and `‖A‖_{S_4} = ‖A†A‖_HS^{1/2}`. For integral operators on
`L²(μ)` this is the Schatten `S_4` notion of TeX 475–494. (TeX 475–482,
489–493.) -/
def IsSchatten4 [CompleteSpace E] (A : E →L[ℝ] E) : Prop :=
  IsHilbertSchmidt (A† ∘L A)

/-- The Schatten `S_4` norm `‖A‖_{S_4} = ‖A† ∘L A‖_HS^{1/2}` of an `S_4`
operator. (TeX 476–481, 492–493.) -/
noncomputable def schatten4Norm [CompleteSpace E] (A : E →L[ℝ] E) (hA : IsSchatten4 A) : ℝ :=
  Real.sqrt (hsNorm (A† ∘L A) hA)

/-- The Schatten `S_4` norm is nonnegative. (TeX 476–481, 492–493.) -/
theorem schatten4Norm_nonneg [CompleteSpace E] (A : E →L[ℝ] E) (hA : IsSchatten4 A) :
    0 ≤ schatten4Norm A hA :=
  Real.sqrt_nonneg _

/-- The zero operator lies in `S_4` (non-vacuity example). (TeX 475–482.) -/
theorem isSchatten4_zero [CompleteSpace E] : IsSchatten4 (0 : E →L[ℝ] E) := by
  simpa [IsSchatten4] using isHilbertSchmidt_zero (E := E)

/-- Nonzero rank-one operators lie in `S_4` (non-vacuity example).
(TeX 475–482.) -/
theorem isSchatten4_rankOne [CompleteSpace E] (x y : E) :
    IsSchatten4 (InnerProductSpace.rankOne ℝ x y) := by
  unfold IsSchatten4
  have hcomp : (InnerProductSpace.rankOne ℝ x y)† ∘L InnerProductSpace.rankOne ℝ x y
      = (‖x‖ ^ 2) • InnerProductSpace.rankOne ℝ y y := by
    rw [InnerProductSpace.adjoint_rankOne]
    have h := InnerProductSpace.rankOne_comp_rankOne (𝕜 := ℝ) (E := E) (F := E) (G := E)
      y x x y
    simpa [inner_self_eq_norm_sq_to_K] using h
  rw [hcomp]
  exact isHilbertSchmidt_smul _ (isHilbertSchmidt_rankOne y y) (‖x‖ ^ 2)

/-- The Schatten `S_4` norm of the zero operator is zero. (TeX 475–482,
492–493.) -/
theorem schatten4Norm_zero [CompleteSpace E] (h : IsSchatten4 (0 : E →L[ℝ] E)) :
    schatten4Norm (0 : E →L[ℝ] E) h = 0 := by
  unfold schatten4Norm
  have hzero' : (0 : E →L[ℝ] E)† ∘L (0 : E →L[ℝ] E) = (0 : E →L[ℝ] E) := by simp
  have h' : IsHilbertSchmidt ((0 : E →L[ℝ] E)† ∘L (0 : E →L[ℝ] E)) := h
  have hnorm : hsNorm ((0 : E →L[ℝ] E)† ∘L (0 : E →L[ℝ] E)) h' = 0 :=
    hsNorm_eq_zero_of_eq_zero _ h' hzero'
  rw [show h = h' from Subsingleton.elim _ _, hnorm, Real.sqrt_zero]

/-- The zero operator witnesses non-vacuity of `IsHilbertSchmidt`
(TeX 184–188). -/
theorem exists_isHilbertSchmidt [CompleteSpace E] :
    ∃ A : E →L[ℝ] E, IsHilbertSchmidt A :=
  ⟨0, isHilbertSchmidt_zero⟩

/-- The zero operator witnesses non-vacuity of `IsSchatten4`
(TeX 475–482). -/
theorem exists_isSchatten4 [CompleteSpace E] :
    ∃ A : E →L[ℝ] E, IsSchatten4 A :=
  ⟨0, isSchatten4_zero⟩

end OperatorLayer

/-! ### Hilbert–Schmidt integral kernels on `μ.prod μ` (TeX 172–180, 475–493) -/

section KernelLayer

variable {X : Type*} [MeasurableSpace X]

/-- A kernel `K : X → X → ℝ` is Hilbert–Schmidt for `μ` if its uncurried form
lies in `L²(μ × μ)`, i.e. `∫∫ |K(x,y)|² dμ(x)dμ(y) < ∞`. This is the
integral-kernel Hilbert–Schmidt condition of TeX 176–180 and 485–493. -/
def IsHilbertSchmidtKernel (μ : Measure X) (K : X → X → ℝ) : Prop :=
  MemLp (Function.uncurry K) 2 (μ.prod μ)

/-- Squared Hilbert–Schmidt norm of a kernel: `∫ (K p.1 p.2)² d(μ × μ)`.
For an HS kernel the integrand is integrable by `IsHilbertSchmidtKernel`;
outside that hypothesis the Bochner integral takes its total convention value
`0`. (TeX 176–180, 485–493.) -/
noncomputable def kernelHSNormSq (μ : Measure X) (K : X → X → ℝ) : ℝ :=
  ∫ p : X × X, (K p.1 p.2) ^ 2 ∂(μ.prod μ)

/-- Hilbert–Schmidt norm of a kernel:
`(∫ (K p.1 p.2)² d(μ × μ))^{1/2}`, with the same total convention as
`kernelHSNormSq` outside `IsHilbertSchmidtKernel`. (TeX 176–180, 485–493.) -/
noncomputable def kernelHSNorm (μ : Measure X) (K : X → X → ℝ) : ℝ :=
  Real.sqrt (kernelHSNormSq μ K)

/-- The zero kernel is Hilbert–Schmidt (non-vacuity example). (TeX 176–180,
485–493.) -/
theorem isHilbertSchmidtKernel_zero (μ : Measure X) :
    IsHilbertSchmidtKernel μ (fun _ _ => (0 : ℝ)) := by
  have h : Function.uncurry (fun _ _ : X => (0 : ℝ)) = (0 : X × X → ℝ) := by
    funext p
    rfl
  rw [IsHilbertSchmidtKernel, h]
  exact MemLp.zero

/-- The squared Hilbert–Schmidt norm of the zero kernel is zero.
(TeX 176–180, 485–493.) -/
theorem kernelHSNormSq_zero (μ : Measure X) :
    kernelHSNormSq μ (fun _ _ => (0 : ℝ)) = 0 := by
  unfold kernelHSNormSq
  simp

/-- The squared Hilbert–Schmidt norm of a kernel is nonnegative.
(TeX 176–180, 485–493.) -/
theorem kernelHSNormSq_nonneg (μ : Measure X) (K : X → X → ℝ) :
    0 ≤ kernelHSNormSq μ K :=
  integral_nonneg fun _ => sq_nonneg _

/-- The Hilbert–Schmidt norm of a kernel is nonnegative. (TeX 176–180,
485–493.) -/
theorem kernelHSNorm_nonneg (μ : Measure X) (K : X → X → ℝ) :
    0 ≤ kernelHSNorm μ K :=
  Real.sqrt_nonneg _

/-- The square of the Hilbert–Schmidt kernel norm is the squared norm.
(TeX 176–180, 485–493.) -/
theorem kernelHSNorm_sq (μ : Measure X) (K : X → X → ℝ) :
    kernelHSNorm μ K ^ 2 = kernelHSNormSq μ K :=
  Real.sq_sqrt (kernelHSNormSq_nonneg μ K)

/-- The Hilbert–Schmidt norm of the zero kernel is zero. (TeX 176–180,
485–493.) -/
theorem kernelHSNorm_zero (μ : Measure X) :
    kernelHSNorm μ (fun _ _ => (0 : ℝ)) = 0 := by
  rw [kernelHSNorm, kernelHSNormSq_zero, Real.sqrt_zero]

/-- Fubini: the product-measure squared Hilbert–Schmidt norm of an HS kernel
equals the iterated integral `∫ x, ∫ y, K(x,y)² dμ(y)dμ(x)`.
(TeX 176–180, 485–493.) -/
theorem kernelHSNormSq_eq_iterated {μ : Measure X} [SFinite μ] (K : X → X → ℝ)
    (hK : IsHilbertSchmidtKernel μ K) :
    kernelHSNormSq μ K = ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ := by
  unfold kernelHSNormSq
  exact integral_prod (fun p : X × X => (K p.1 p.2) ^ 2)
    (by simpa [Function.uncurry] using hK.integrable_sq)

/-- A kernel is symmetric (the kernel form of self-adjointness) if
`K(x,y) = K(y,x)` for `μ × μ`-almost every pair `(x,y)`. (TeX 172–186.) -/
def IsSymmetricKernel (μ : Measure X) (K : X → X → ℝ) : Prop :=
  ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = K p.2 p.1

omit [MeasurableSpace X] in
/-- Pointwise symmetry of a kernel: `K(x,y) = K(y,x)` for all `x, y`.
(TeX 172–186.) -/
def IsPointwiseSymmetricKernel {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ x y, K x y = K y x

omit [MeasurableSpace X] in
/-- The rank-one kernel `(x,y) ↦ f(x) f(y)`. (TeX 176–180, 485–493.) -/
def rankOneKernel {X : Type*} (f : X → ℝ) : X → X → ℝ :=
  fun x y => f x * f y

/-- Pointwise symmetric kernels are symmetric for the product measure.
(TeX 172–186.) -/
theorem IsPointwiseSymmetricKernel.isSymmetricKernel {μ : Measure X} {K : X → X → ℝ}
    (hK : IsPointwiseSymmetricKernel K) : IsSymmetricKernel μ K := by
  filter_upwards with p
  exact hK p.1 p.2

/-- The zero kernel is symmetric. (TeX 172–186.) -/
theorem isSymmetricKernel_zero (μ : Measure X) :
    IsSymmetricKernel μ (fun _ _ => (0 : ℝ)) := by
  simp [IsSymmetricKernel]

omit [MeasurableSpace X] in
/-- Rank-one kernels are pointwise symmetric. (TeX 172–186.) -/
theorem isPointwiseSymmetricKernel_rankOneKernel {X : Type*} (f : X → ℝ) :
    IsPointwiseSymmetricKernel (rankOneKernel f) := by
  intro x y
  simp [rankOneKernel, mul_comm]

/-- Rank-one kernels are symmetric for the product measure. (TeX 172–186.) -/
theorem isSymmetricKernel_rankOneKernel (μ : Measure X) (f : X → ℝ) :
    IsSymmetricKernel μ (rankOneKernel f) :=
  (isPointwiseSymmetricKernel_rankOneKernel f).isSymmetricKernel

/-- A rank-one kernel with `f ∈ L²(μ)` is Hilbert–Schmidt. (TeX 176–180,
485–493.) -/
theorem isHilbertSchmidtKernel_rankOneKernel {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    IsHilbertSchmidtKernel μ (rankOneKernel f) := by
  unfold IsHilbertSchmidtKernel
  have hf_ae : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (Function.uncurry (rankOneKernel f)) (μ.prod μ) :=
    (hf_ae.comp_fst (ν := μ)).mul (hf_ae.comp_snd (μ := μ))
  rw [memLp_two_iff_integrable_sq hmeas]
  have hprod : Integrable (fun p : X × X => f p.1 ^ 2 * f p.2 ^ 2) (μ.prod μ) :=
    hf.integrable_sq.mul_prod hf.integrable_sq
  simpa [Function.uncurry, rankOneKernel, mul_pow] using hprod

/-- The zero kernel is a symmetric Hilbert–Schmidt kernel (non-vacuity
example). (TeX 172–180, 485–493.) -/
theorem isSymmetricHilbertSchmidtKernel_zero (μ : Measure X) :
    IsHilbertSchmidtKernel μ (fun _ _ => (0 : ℝ)) ∧
      IsSymmetricKernel μ (fun _ _ => (0 : ℝ)) :=
  ⟨isHilbertSchmidtKernel_zero μ, isSymmetricKernel_zero μ⟩

/-- A rank-one kernel with `f ∈ L²(μ)` is a symmetric Hilbert–Schmidt kernel
(non-vacuity example). (TeX 172–180, 485–493.) -/
theorem isSymmetricHilbertSchmidtKernel_rankOneKernel {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    IsHilbertSchmidtKernel μ (rankOneKernel f) ∧
      IsSymmetricKernel μ (rankOneKernel f) :=
  ⟨isHilbertSchmidtKernel_rankOneKernel hf, isSymmetricKernel_rankOneKernel μ f⟩

/-- The zero kernel witnesses non-vacuity of `IsHilbertSchmidtKernel`
(TeX 176–180). -/
theorem exists_isHilbertSchmidtKernel (μ : Measure X) :
    ∃ K : X → X → ℝ, IsHilbertSchmidtKernel μ K :=
  ⟨fun _ _ => 0, isHilbertSchmidtKernel_zero μ⟩

/-- The zero kernel witnesses non-vacuity of `IsSymmetricKernel`
(TeX 172–186). -/
theorem exists_isSymmetricKernel (μ : Measure X) :
    ∃ K : X → X → ℝ, IsSymmetricKernel μ K :=
  ⟨fun _ _ => 0, isSymmetricKernel_zero μ⟩

/-- The zero kernel witnesses non-vacuity of `IsPointwiseSymmetricKernel`
(TeX 172–186). -/
theorem exists_isPointwiseSymmetricKernel {X : Type*} :
    ∃ K : X → X → ℝ, IsPointwiseSymmetricKernel K :=
  ⟨fun _ _ => 0, fun _ _ => rfl⟩

/-- A bounded operator on `L²(μ)` represented by an integral kernel with
measure `μ`: for every `f ∈ L²(μ)`, `(T f)(x) = ∫ y, K(x,y) f(y) dμ(y)` for
`μ`-almost every `x`. In the intended applications, the Hilbert–Schmidt
hypothesis on `K` makes the displayed Bochner integral absolutely convergent
for `μ`-almost every `x`. (TeX 172–180.) -/
def RepresentsIntegralOperator {μ : Measure X} (K : X → X → ℝ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
    (T f : X → ℝ) x = ∫ y, K x y * (f : X → ℝ) y ∂μ

/-- The zero operator and zero kernel give a non-vacuous integral-operator
representation (TeX 172–180). -/
theorem exists_representsIntegralOperator {μ : Measure X} :
    ∃ (K : X → X → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      RepresentsIntegralOperator K T := by
  refine ⟨fun _ _ => 0, 0, ?_⟩
  intro f
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  change (0 : Lp ℝ 2 μ) x = ∫ y : X, (0 : ℝ) * (f : X → ℝ) y ∂μ
  rw [hx]
  simp

/-- **Open node (kernel–operator Hilbert–Schmidt bridge).** If `K` is a
Hilbert–Schmidt kernel on `μ.prod μ` and `T` is a bounded operator on `L²(μ)`
represented by `K`, then `T` is Hilbert–Schmidt. (TeX 176–180, 485–493;
proof deferred to Phase 3.) -/
theorem isHilbertSchmidt_of_representsIntegralOperator {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsHilbertSchmidt T := by
  sorry

/-- **Open node (symmetric kernel to self-adjoint operator bridge).** If `K` is
a symmetric Hilbert–Schmidt kernel on `μ.prod μ` and `T` is a bounded operator
on `L²(μ)` represented by `K`, then `T` is self-adjoint. (TeX 176–188;
proof deferred to Phase 3.) -/
theorem isSelfAdjoint_of_representsIntegralOperator {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) (hKsym : IsSymmetricKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsSelfAdjoint T := by
  sorry

end KernelLayer

end RieszChaos
