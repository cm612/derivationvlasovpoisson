module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.Estimates.SchattenDefs
public import RieszChaos.ProofsB.LimitHS
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.Proofs.HSell
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Duhamel / Schatten-4 derivation of the propagator defect bounds

This file develops the Schatten-4 ideal calculus needed to deduce the
`S₄` bounds for `U_{t,0} - 1` and its adjoint from a uniform `S₄` bound on
the generator `T_s` (`hT4`), by the Duhamel integral equation
`U_{t,0} - 1 = - ∫_0^t T_s U_{s,0} ds`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs (hl_isHilbertSchmidt_smul hl_smul hl_add hl_inner_eq_tsum hl_norm_sq
  hl_inner_adjoint hl_norm_sq_adjoint hl_norm_sq_basis hl_norm_comp_left hl_norm_comp_right
  hl_summable hl_isHilbertSchmidt_adjoint hl_isHilbertSchmidt_add hl_isHilbertSchmidt_comp_left
  hl_isHilbertSchmidt_comp_right hl_coe hl_inner_hasSum hl_inner_formula
  hl_tsum_adjoint_eq hl_summable_adjoint_sq)

universe u

section SDHSCalculus

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Squared Hilbert–Schmidt norm along an arbitrary Hilbert basis. -/
lemma sd_hsNorm_sq_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := by
  have hsum : Summable fun i => ‖A (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hA b
  rw [hsNorm_eq_sqrt_tsum_along b A hA hsum]
  exact Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

/-- The Hilbert–Schmidt norm does not depend on the proof. -/
lemma sd_hsNorm_congr_proof {A : E →L[ℝ] E} (h1 h2 : IsHilbertSchmidt A) :
    hsNorm A h1 = hsNorm A h2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsq1 := sd_hsNorm_sq_eq_tsum_basis b h1
  have hsq2 := sd_hsNorm_sq_eq_tsum_basis b h2
  have hsq : hsNorm A h1 ^ 2 = hsNorm A h2 ^ 2 := hsq1.trans hsq2.symm
  nlinarith [hsNorm_nonneg A h1, hsNorm_nonneg A h2]

/-- The Hilbert–Schmidt norm is invariant under equality of operators. -/
lemma sd_hsNorm_congr_op {A B : E →L[ℝ] E} (h : A = B)
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    hsNorm A hA = hsNorm B hB := by
  subst h
  exact sd_hsNorm_congr_proof hA hB

/-- The `hlJ` vector norm is the Hilbert–Schmidt norm. -/
lemma sd_norm_hlJ_eq_hsNorm {ι : Type*} (b : HilbertBasis ι ℝ E)
    {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    ‖Proofs.hlJ b A‖ = hsNorm A hA := by
  have hsum : Summable fun i => ‖A (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hA b
  have h1 : ‖Proofs.hlJ b A‖ ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := Proofs.hl_norm_sq hA b
  have h2 : hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := sd_hsNorm_sq_eq_tsum_basis b hA
  have hsq : ‖Proofs.hlJ b A‖ ^ 2 = hsNorm A hA ^ 2 := h1.trans h2.symm
  nlinarith [norm_nonneg (Proofs.hlJ b A), hsNorm_nonneg A hA]

/-- Adjoint invariance of the Hilbert–Schmidt norm. -/
lemma sd_hsNorm_adjoint_eq {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A) :
    hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) = hsNorm A hA := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 := sd_hsNorm_sq_eq_tsum_basis b (ps_isHilbertSchmidt_adjoint A hA)
  have h2 := sd_hsNorm_sq_eq_tsum_basis b hA
  have h3 := Proofs.hl_tsum_adjoint_eq hA b
  have hsq : hsNorm (A†) (ps_isHilbertSchmidt_adjoint A hA) ^ 2 = hsNorm A hA ^ 2 := by
    rw [h1, h2, h3]
  nlinarith [hsNorm_nonneg (A†) (ps_isHilbertSchmidt_adjoint A hA), hsNorm_nonneg A hA]

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
lemma sd_hsNorm_add_le {A B : E →L[ℝ] E} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) (hAB : IsHilbertSchmidt (A + B)) :
    hsNorm (A + B) hAB ≤ hsNorm A hA + hsNorm B hB := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hAB' := ps_isHilbertSchmidt_add A B hA hB
  have h1 : ‖Proofs.hlJ b (A + B)‖ = hsNorm (A + B) hAB :=
    sd_norm_hlJ_eq_hsNorm b hAB
  have h2 : ‖Proofs.hlJ b A‖ = hsNorm A hA := sd_norm_hlJ_eq_hsNorm b hA
  have h3 : ‖Proofs.hlJ b B‖ = hsNorm B hB := sd_norm_hlJ_eq_hsNorm b hB
  have heq : Proofs.hlJ b (A + B) = Proofs.hlJ b A + Proofs.hlJ b B :=
    Proofs.hl_add hA hB b
  calc hsNorm (A + B) hAB = ‖Proofs.hlJ b (A + B)‖ := h1.symm
    _ = ‖Proofs.hlJ b A + Proofs.hlJ b B‖ := by rw [heq]
    _ ≤ ‖Proofs.hlJ b A‖ + ‖Proofs.hlJ b B‖ := norm_add_le _ _
    _ = hsNorm A hA + hsNorm B hB := by rw [h2, h3]

/-- Finite sums of Hilbert–Schmidt operators are Hilbert–Schmidt. -/
lemma sd_isHilbertSchmidt_finset_sum {κ : Type*} (s : Finset κ)
    (f : κ → E →L[ℝ] E) (hf : ∀ i, IsHilbertSchmidt (f i)) :
    IsHilbertSchmidt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHilbertSchmidt_zero (E := E)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ps_isHilbertSchmidt_add _ _ (hf a) ih

/-- Triangle inequality for finite sums in Hilbert–Schmidt norm. -/
lemma sd_hsNorm_finset_sum_le {κ : Type*} (s : Finset κ)
    (f : κ → E →L[ℝ] E) (hf : ∀ i, IsHilbertSchmidt (f i))
    (hsum : IsHilbertSchmidt (∑ i ∈ s, f i)) :
    hsNorm (∑ i ∈ s, f i) hsum ≤ ∑ i ∈ s, hsNorm (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (∑ i ∈ (∅ : Finset κ), f i) = 0 := by simp
      have h1 : hsNorm (∑ i ∈ (∅ : Finset κ), f i) hsum =
          hsNorm (0 : E →L[ℝ] E) (isHilbertSchmidt_zero (E := E)) :=
        sd_hsNorm_congr_op hzero hsum (isHilbertSchmidt_zero (E := E))
      rw [h1, hsNorm_zero]
      simp
  | insert a s ha ih =>
      have hsums : IsHilbertSchmidt (∑ i ∈ s, f i) :=
        sd_isHilbertSchmidt_finset_sum s f hf
      have hsplit : IsHilbertSchmidt (f a + ∑ i ∈ s, f i) :=
        ps_isHilbertSchmidt_add _ _ (hf a) hsums
      have hsum_eq : (∑ i ∈ insert a s, f i) = f a + ∑ i ∈ s, f i :=
        Finset.sum_insert ha
      have hcongr : hsNorm (∑ i ∈ insert a s, f i) hsum =
          hsNorm (f a + ∑ i ∈ s, f i) hsplit :=
        sd_hsNorm_congr_op hsum_eq hsum hsplit
      rw [hcongr]
      have hstep1 : hsNorm (f a + ∑ i ∈ s, f i) hsplit ≤
          hsNorm (f a) (hf a) + hsNorm (∑ i ∈ s, f i) hsums :=
        sd_hsNorm_add_le (hf a) hsums hsplit
      have hstep2 : hsNorm (∑ i ∈ s, f i) hsums ≤
          ∑ i ∈ s, hsNorm (f i) (hf i) := ih hsums
      have hrhs : (∑ i ∈ insert a s, hsNorm (f i) (hf i)) =
          hsNorm (f a) (hf a) + ∑ i ∈ s, hsNorm (f i) (hf i) :=
        Finset.sum_insert ha
      rw [hrhs]
      linarith


/-- Composition of a Hilbert–Schmidt operator on the right by a bounded
operator: norm bound. -/
lemma sd_hsNorm_comp_right_le {A B : E →L[ℝ] E} (hA : IsHilbertSchmidt A)
    (hAB : IsHilbertSchmidt (A ∘L B)) :
    hsNorm (A ∘L B) hAB ≤ ‖B‖ * hsNorm A hA := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : ‖Proofs.hlJ b (A ∘L B)‖ = hsNorm (A ∘L B) hAB :=
    sd_norm_hlJ_eq_hsNorm b hAB
  have h2 : ‖Proofs.hlJ b A‖ = hsNorm A hA := sd_norm_hlJ_eq_hsNorm b hA
  have h3 := Proofs.hl_norm_comp_right hA B b
  rw [h2] at h3
  calc hsNorm (A ∘L B) hAB = ‖Proofs.hlJ b (A ∘L B)‖ := h1.symm
    _ ≤ hsNorm A hA * ‖B‖ := h3
    _ = ‖B‖ * hsNorm A hA := by ring

/-- Composition of a Hilbert–Schmidt operator on the left by a bounded
operator: norm bound. -/
lemma sd_hsNorm_comp_left_le {A B : E →L[ℝ] E} (hB : IsHilbertSchmidt B)
    (hAB : IsHilbertSchmidt (A ∘L B)) :
    hsNorm (A ∘L B) hAB ≤ ‖A‖ * hsNorm B hB := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : ‖Proofs.hlJ b (A ∘L B)‖ = hsNorm (A ∘L B) hAB :=
    sd_norm_hlJ_eq_hsNorm b hAB
  have h2 : ‖Proofs.hlJ b B‖ = hsNorm B hB := sd_norm_hlJ_eq_hsNorm b hB
  have h3 := Proofs.hl_norm_comp_left A hB b
  rw [h2] at h3
  calc hsNorm (A ∘L B) hAB = ‖Proofs.hlJ b (A ∘L B)‖ := h1.symm
    _ ≤ ‖A‖ * hsNorm B hB := h3

/-- Hilbert–Schmidt norm of a scalar multiple. -/
lemma sd_hsNorm_smul (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) (c : ℝ) :
    hsNorm (c • A) (isHilbertSchmidt_smul A hA c) = |c| * hsNorm A hA := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have h1 : hsNorm (c • A) (isHilbertSchmidt_smul A hA c) ^ 2 =
      ∑' i, ‖(c • A) (b i)‖ ^ 2 := sd_hsNorm_sq_eq_tsum_basis b _
  have h2 : hsNorm A hA ^ 2 = ∑' i, ‖A (b i)‖ ^ 2 := sd_hsNorm_sq_eq_tsum_basis b hA
  have hsum : Summable fun i => ‖A (b i)‖ ^ 2 := ps_IsHilbertSchmidt_summable_along hA b
  have h3 : ∑' i, ‖(c • A) (b i)‖ ^ 2 = c ^ 2 * ∑' i, ‖A (b i)‖ ^ 2 := by
    have hfun : (fun i => ‖(c • A) (b i)‖ ^ 2) = fun i => c ^ 2 * ‖A (b i)‖ ^ 2 := by
      funext i
      change ‖c • A (b i)‖ ^ 2 = c ^ 2 * ‖A (b i)‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hfun, tsum_mul_left]
  have hsq : hsNorm (c • A) (isHilbertSchmidt_smul A hA c) ^ 2 =
      (|c| * hsNorm A hA) ^ 2 := by
    rw [h1, h3, ← h2, mul_pow, sq_abs]
  have hnonneg1 : 0 ≤ hsNorm (c • A) (isHilbertSchmidt_smul A hA c) :=
    hsNorm_nonneg _ _
  have hnonneg2 : 0 ≤ |c| * hsNorm A hA :=
    mul_nonneg (abs_nonneg c) (hsNorm_nonneg A hA)
  nlinarith [hsq, hnonneg1, hnonneg2]

/-- Squared Schatten-4 norm. -/
lemma sd_schatten4Norm_sq {A : E →L[ℝ] E} (hA : IsSchatten4 A) :
    schatten4Norm A hA ^ 2 = hsNorm (A† ∘L A) hA := by
  unfold schatten4Norm
  exact Real.sq_sqrt (hsNorm_nonneg _ _)

/-- Scalar multiples preserve the Schatten-4 class, with norm `|c| ‖A‖`. -/
lemma sd_isSchatten4_smul (A : E →L[ℝ] E) (hA : IsSchatten4 A) (c : ℝ) :
    IsSchatten4 (c • A) := by
  unfold IsSchatten4 at hA ⊢
  have hadj : (c • A)† = c • A† := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
    exact star_smul c A
  have hcomp : (c • A)† ∘L (c • A) = (c ^ 2) • (A† ∘L A) := by
    rw [hadj]
    ext x
    simp [ContinuousLinearMap.comp_apply, smul_smul, sq]
  rw [hcomp]
  exact isHilbertSchmidt_smul (A† ∘L A) hA (c ^ 2)

lemma sd_schatten4Norm_smul (A : E →L[ℝ] E) (hA : IsSchatten4 A) (c : ℝ) :
    schatten4Norm (c • A) (sd_isSchatten4_smul A hA c) = |c| * schatten4Norm A hA := by
  have hadj : (c • A)† = c • A† := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
    exact star_smul c A
  have hcomp : ((c • A)† ∘L (c • A)) = (c ^ 2) • (A† ∘L A) := by
    rw [hadj]
    ext x
    simp [ContinuousLinearMap.comp_apply, smul_smul, sq]
  have h1 : schatten4Norm (c • A) (sd_isSchatten4_smul A hA c) ^ 2 =
      hsNorm ((c • A)† ∘L (c • A)) (sd_isSchatten4_smul A hA c) :=
    sd_schatten4Norm_sq (sd_isSchatten4_smul A hA c)
  have h2 : schatten4Norm A hA ^ 2 = hsNorm (A† ∘L A) hA := sd_schatten4Norm_sq hA
  have h3 : hsNorm ((c • A)† ∘L (c • A)) (sd_isSchatten4_smul A hA c) =
      hsNorm ((c ^ 2) • (A† ∘L A)) (isHilbertSchmidt_smul (A† ∘L A) hA (c ^ 2)) := by
    exact sd_hsNorm_congr_op hcomp _ _
  have h4 := sd_hsNorm_smul (A† ∘L A) hA (c ^ 2)
  have hsq : schatten4Norm (c • A) (sd_isSchatten4_smul A hA c) ^ 2 =
      (|c| * schatten4Norm A hA) ^ 2 := by
    rw [h1, h3, h4, ← h2]
    have hc2 : |c ^ 2| = |c| ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg c), sq_abs]
    rw [hc2, mul_pow]
  -- hmm check goal shape
  have hnonneg1 : 0 ≤ schatten4Norm (c • A) (sd_isSchatten4_smul A hA c) :=
    schatten4Norm_nonneg _ _
  have hnonneg2 : 0 ≤ |c| * schatten4Norm A hA :=
    mul_nonneg (abs_nonneg c) (schatten4Norm_nonneg A hA)
  nlinarith [hsq, hnonneg1, hnonneg2]

/-- Composition of a Schatten-4 operator on the right by a bounded operator. -/
lemma sd_isSchatten4_comp_right_bounded (A B : E →L[ℝ] E) (hA : IsSchatten4 A) :
    IsSchatten4 (A ∘L B) := by
  unfold IsSchatten4 at hA ⊢
  let C : E →L[ℝ] E := A† ∘L A
  let D : E →L[ℝ] E := B† ∘L C
  have hD : IsHilbertSchmidt D :=
    ps_isHilbertSchmidt_comp_left (B†) (A† ∘L A) hA
  have hDB : IsHilbertSchmidt (D ∘L B) := ps_isHilbertSchmidt_comp_right D B hD
  have heq : (A ∘L B)† ∘L (A ∘L B) = D ∘L B := by
    simp only [D, C, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [heq]
  exact hDB

lemma sd_schatten4Norm_comp_right_bounded (A B : E →L[ℝ] E) (hA : IsSchatten4 A) :
    schatten4Norm (A ∘L B) (sd_isSchatten4_comp_right_bounded A B hA) ≤
      schatten4Norm A hA * ‖B‖ := by
  let C : E →L[ℝ] E := A† ∘L A
  let D : E →L[ℝ] E := B† ∘L C
  have hD : IsHilbertSchmidt D :=
    ps_isHilbertSchmidt_comp_left (B†) (A† ∘L A) hA
  have hDB : IsHilbertSchmidt (D ∘L B) := ps_isHilbertSchmidt_comp_right D B hD
  have heq : (A ∘L B)† ∘L (A ∘L B) = D ∘L B := by
    simp only [D, C, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  have hHS1 : schatten4Norm (A ∘L B) (sd_isSchatten4_comp_right_bounded A B hA) ^ 2 =
      hsNorm (D ∘L B) hDB := by
    have hAB := sd_isSchatten4_comp_right_bounded A B hA
    have h0 : schatten4Norm (A ∘L B) hAB ^ 2 =
        hsNorm ((A ∘L B)† ∘L (A ∘L B)) hAB := sd_schatten4Norm_sq hAB
    exact h0.trans (sd_hsNorm_congr_op heq hAB hDB)
  have hHS2 : hsNorm (D ∘L B) hDB ≤ ‖B‖ * hsNorm D hD :=
    sd_hsNorm_comp_right_le hD hDB
  have hHS3 : hsNorm D hD ≤ ‖B†‖ * hsNorm C hA :=
    sd_hsNorm_comp_left_le hA hD
  have hnormB : ‖B†‖ = ‖B‖ := by simp
  have hHs : schatten4Norm (A ∘L B) (sd_isSchatten4_comp_right_bounded A B hA) ^ 2 ≤
      (schatten4Norm A hA * ‖B‖) ^ 2 := by
    have hC : hsNorm C hA = schatten4Norm A hA ^ 2 := (sd_schatten4Norm_sq hA).symm
    have hstep : hsNorm (D ∘L B) hDB ≤ ‖B‖ * (‖B†‖ * hsNorm C hA) :=
      hHS2.trans (mul_le_mul_of_nonneg_left hHS3 (norm_nonneg B))
    rw [hnormB, hC] at hstep
    calc schatten4Norm (A ∘L B) (sd_isSchatten4_comp_right_bounded A B hA) ^ 2
        = hsNorm (D ∘L B) hDB := hHS1
      _ ≤ ‖B‖ * (‖B‖ * schatten4Norm A hA ^ 2) := hstep
      _ = (schatten4Norm A hA * ‖B‖) ^ 2 := by ring
  have hnonneg1 : 0 ≤ schatten4Norm (A ∘L B) (sd_isSchatten4_comp_right_bounded A B hA) :=
    schatten4Norm_nonneg _ _
  have hnonneg2 : 0 ≤ schatten4Norm A hA * ‖B‖ :=
    mul_nonneg (schatten4Norm_nonneg A hA) (norm_nonneg B)
  nlinarith [hHs, hnonneg1, hnonneg2]


/-! ### Closure of Hilbert–Schmidt under strong convergence, and Bessel bounds -/

/-- Bessel-type bound: the squared norms of the images of any finite
orthonormal family under a Hilbert–Schmidt operator are bounded by its
squared Hilbert–Schmidt norm. -/
lemma sd_orthonormal_sum_sq_le_hsNorm {N : ℕ} (e : Fin N → E) (he : Orthonormal ℝ e)
    {B : E →L[ℝ] E} (hB : IsHilbertSchmidt B) :
    ∑ i, ‖B (e i)‖ ^ 2 ≤ hsNorm B hB ^ 2 := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let f : Fin N → ι → ℝ := fun i k => ‖⟪(B†) (b k), e i⟫_ℝ‖ ^ 2
  have hf_nonneg : ∀ i k, 0 ≤ f i k := fun i k => sq_nonneg _
  have hinner_eq : ∀ i k, ⟪b k, B (e i)⟫_ℝ = ⟪(B†) (b k), e i⟫_ℝ := by
    intro i k
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hrow : ∀ i, ∑' k, f i k = ‖B (e i)‖ ^ 2 := by
    intro i
    rw [← b.tsum_norm_inner_sq (B (e i))]
    apply tsum_congr
    intro k
    simp only [f]
    rw [hinner_eq i k]
  have hrow_summable : ∀ i, Summable (f i) := by
    intro i
    have h := b.summable_norm_inner_sq (B (e i))
    refine h.congr (fun k => ?_)
    simp only [f]
    rw [hinner_eq i k]
  have hcol_le : ∀ k, ∑' i, f i k ≤ ‖(B†) (b k)‖ ^ 2 := by
    intro k
    have hbessel := he.sum_inner_products_le ((B†) (b k)) (s := Finset.univ)
    have hsum : ∑' i, f i k = ∑ i, ‖⟪(B†) (b k), e i⟫_ℝ‖ ^ 2 := by
      rw [tsum_fintype]
    rw [hsum]
    simpa [real_inner_comm] using hbessel
  have hnormadj_summable : Summable fun k => ‖(B†) (b k)‖ ^ 2 := by
    simpa using ps_IsHilbertSchmidt_summable_along (ps_isHilbertSchmidt_adjoint B hB) b
  have houter : Summable fun i => ∑' k, f i k := by
    have hfun : (fun i => ∑' k, f i k) = fun i => ‖B (e i)‖ ^ 2 := funext hrow
    rw [hfun]
    exact Summable.of_finite
  have hprod : Summable fun p : Fin N × ι => f p.1 p.2 :=
    (summable_prod_of_nonneg (f := fun p : Fin N × ι => f p.1 p.2)
      (fun _ => sq_nonneg _)).2 ⟨hrow_summable, houter⟩
  have hk_outer_summable : Summable fun k => ∑' i, f i k := by
    refine Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun i => hf_nonneg i k))
      (fun k => hcol_le k) hnormadj_summable
  calc ∑ i, ‖B (e i)‖ ^ 2 = ∑ i, ∑' k, f i k := by
        refine Finset.sum_congr rfl (fun i _ => (hrow i).symm)
    _ = ∑' i, ∑' k, f i k := by rw [tsum_fintype]
    _ = ∑' k, ∑' i, f i k := (Summable.tsum_comm hprod).symm
    _ ≤ ∑' k, ‖(B†) (b k)‖ ^ 2 :=
        Summable.tsum_le_tsum (fun k => hcol_le k) hk_outer_summable hnormadj_summable
    _ = hsNorm (B†) (ps_isHilbertSchmidt_adjoint B hB) ^ 2 :=
        (sd_hsNorm_sq_eq_tsum_basis b (ps_isHilbertSchmidt_adjoint B hB)).symm
    _ = hsNorm B hB ^ 2 := by rw [sd_hsNorm_adjoint_eq hB]

/-- Closure of the Hilbert--Schmidt class under pointwise strong convergence,
with a uniform Hilbert--Schmidt norm bound (general filter). -/
lemma sd_isHilbertSchmidt_of_tendsto_strong {κ : Type*} {l : Filter κ} [l.NeBot]
    {Z : κ → E →L[ℝ] E} {Zlim : E →L[ℝ] E} {C : ℝ}
    (hZ : ∀ a, IsHilbertSchmidt (Z a))
    (hZb : ∀ a, hsNorm (Z a) (hZ a) ≤ C) (hC : 0 ≤ C)
    (hconv : ∀ x : E, Tendsto (fun a => Z a x) l (𝓝 (Zlim x))) :
    ∃ hZlim : IsHilbertSchmidt Zlim, hsNorm Zlim hZlim ≤ C := by
  -- uniform bound on finite orthonormal families
  have hON : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℝ e →
      ∑ i, ‖Zlim (e i)‖ ^ 2 ≤ C ^ 2 := by
    intro N e he
    have hterm : ∀ i : Fin N, Tendsto (fun a => ‖Z a (e i)‖ ^ 2) l
        (𝓝 (‖Zlim (e i)‖ ^ 2)) := fun i => ((hconv (e i)).norm).pow 2
    have hlim : Tendsto (fun a => ∑ i, ‖Z a (e i)‖ ^ 2) l
        (𝓝 (∑ i, ‖Zlim (e i)‖ ^ 2)) := by
      classical
      have hfin : ∀ s : Finset (Fin N), Tendsto (fun a => ∑ i ∈ s, ‖Z a (e i)‖ ^ 2) l
          (𝓝 (∑ i ∈ s, ‖Zlim (e i)‖ ^ 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
            simpa only [Finset.sum_insert hi] using (hterm i).add ih
      simpa using hfin Finset.univ
    have hbound : ∀ a, ∑ i, ‖Z a (e i)‖ ^ 2 ≤ C ^ 2 := by
      intro a
      calc ∑ i, ‖Z a (e i)‖ ^ 2 ≤ hsNorm (Z a) (hZ a) ^ 2 :=
            sd_orthonormal_sum_sq_le_hsNorm e he (hZ a)
        _ ≤ C ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg _ _) (hZb a) 2
    exact le_of_tendsto hlim (Eventually.of_forall hbound)
  have hZlim : IsHilbertSchmidt Zlim := isHilbertSchmidt_of_orthonormal_bound Zlim (C ^ 2) hON
  refine ⟨hZlim, ?_⟩
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsqeq := sd_hsNorm_sq_eq_tsum_basis b hZlim
  have hsum : Summable fun i => ‖Zlim (b i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hZlim b
  have hle : ∀ F : Finset ι, ∑ i ∈ F, ‖Zlim (b i)‖ ^ 2 ≤ C ^ 2 := by
    intro F
    let N := F.card
    let g : Fin N → ι := fun j => ((F.equivFin.symm j : F) : ι)
    have hg : Function.Injective g := by
      intro j k hjk
      exact F.equivFin.symm.injective (Subtype.ext hjk)
    let e : Fin N → E := fun j => b (g j)
    have he : Orthonormal ℝ e := b.orthonormal.comp g hg
    have hONF := hON N e he
    have hsum_eq : ∑ j : Fin N, ‖Zlim (e j)‖ ^ 2 = ∑ i ∈ F, ‖Zlim (b i)‖ ^ 2 := by
      calc ∑ j : Fin N, ‖Zlim (e j)‖ ^ 2
          = ∑ i : F, ‖Zlim (b (i : ι))‖ ^ 2 := by
            refine Fintype.sum_equiv F.equivFin.symm (fun j => ‖Zlim (e j)‖ ^ 2)
              (fun i : F => ‖Zlim (b (i : ι))‖ ^ 2) ?_
            intro j
            rfl
        _ = ∑ i ∈ F, ‖Zlim (b i)‖ ^ 2 := by
            simpa [Finset.univ_eq_attach] using Finset.sum_attach F (fun i => ‖Zlim (b i)‖ ^ 2)
    rw [← hsum_eq]
    exact hONF
  have htsum_le : ∑' i, ‖Zlim (b i)‖ ^ 2 ≤ C ^ 2 :=
    Real.tsum_le_of_sum_le (f := fun i => ‖Zlim (b i)‖ ^ 2)
      (fun i => sq_nonneg _) hle
  have hsq : hsNorm Zlim hZlim ^ 2 ≤ C ^ 2 := by
    rw [hsqeq]
    exact htsum_le
  have h0 := hsNorm_nonneg Zlim hZlim
  nlinarith [hsq, h0, hC]


/-! ### Finite rank-one sums and the Hilbert–Schmidt Gram inequality -/

/-- Zero is represented by the zero vector under `hlJ`. -/
lemma sd_hlJ_zero {ι : Type*} (b : HilbertBasis ι ℝ E) :
    Proofs.hlJ b (0 : E →L[ℝ] E) = 0 := by
  apply lp.ext
  funext i
  rw [Proofs.hl_coe_of_summable b (by simp)]
  rfl

/-- `hlJ` turns finite sums of Hilbert–Schmidt operators into finite sums. -/
lemma sd_hlJ_finset_sum {κ ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (f : κ → E →L[ℝ] E) (hf : ∀ i, IsHilbertSchmidt (f i)) :
    Proofs.hlJ b (∑ i ∈ s, f i) = ∑ i ∈ s, Proofs.hlJ b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact sd_hlJ_zero b
  | insert a s ha ih =>
      have hsum : IsHilbertSchmidt (∑ i ∈ s, f i) :=
        sd_isHilbertSchmidt_finset_sum s f hf
      have hstep : Proofs.hlJ b (f a + ∑ i ∈ s, f i) =
          Proofs.hlJ b (f a) + Proofs.hlJ b (∑ i ∈ s, f i) :=
        Proofs.hl_add (hf a) hsum b
      rw [Finset.sum_insert ha, hstep, ih, Finset.sum_insert ha]

/-- Inner product of two self-adjoint rank-one Hilbert–Schmidt operators. -/
lemma sd_inner_hlJ_rankOne_self {ι : Type*} (b : HilbertBasis ι ℝ E) (x y : E) :
    ⟪Proofs.hlJ b (InnerProductSpace.rankOne ℝ x x),
      Proofs.hlJ b (InnerProductSpace.rankOne ℝ y y)⟫_ℝ = ⟪x, y⟫_ℝ ^ 2 := by
  have hx : IsHilbertSchmidt (InnerProductSpace.rankOne ℝ x x) :=
    isHilbertSchmidt_rankOne x x
  have hy : IsHilbertSchmidt (InnerProductSpace.rankOne ℝ y y) :=
    isHilbertSchmidt_rankOne y y
  rw [Proofs.hl_inner_eq_tsum hx hy b]
  have hterm : ∀ k : ι,
      ⟪(InnerProductSpace.rankOne ℝ x x) (b k),
        (InnerProductSpace.rankOne ℝ y y) (b k)⟫_ℝ =
      ⟪x, y⟫_ℝ * (⟪x, b k⟫_ℝ * ⟪b k, y⟫_ℝ) := by
    intro k
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, one_mul]
    rw [real_inner_comm (b k) y]
    ring
  rw [tsum_congr hterm, tsum_mul_left, b.tsum_inner_mul_inner x y, sq]

/-- Inner product of finite self-sum rank-one operators. -/
lemma sd_inner_hlJ_finset_self {κ ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (v : κ → E) (w : κ → E) :
    ⟪Proofs.hlJ b (∑ i ∈ s, InnerProductSpace.rankOne ℝ (v i) (v i)),
      Proofs.hlJ b (∑ j ∈ s, InnerProductSpace.rankOne ℝ (w j) (w j))⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ s, ⟪v i, w j⟫_ℝ ^ 2 := by
  classical
  let f : κ → E →L[ℝ] E := fun i => InnerProductSpace.rankOne ℝ (v i) (v i)
  let g : κ → E →L[ℝ] E := fun j => InnerProductSpace.rankOne ℝ (w j) (w j)
  have hf : ∀ i, IsHilbertSchmidt (f i) := fun i => isHilbertSchmidt_rankOne (v i) (v i)
  have hg : ∀ j, IsHilbertSchmidt (g j) := fun j => isHilbertSchmidt_rankOne (w j) (w j)
  rw [sd_hlJ_finset_sum b s f hf, sd_hlJ_finset_sum b s g hg]
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  exact sd_inner_hlJ_rankOne_self b (v i) (w j)

/-- Squared Hilbert–Schmidt norm of a finite self-sum rank-one operator. -/
lemma sd_hsNorm_sq_finset_self {κ ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (v : κ → E) :
    hsNorm (∑ i ∈ s, InnerProductSpace.rankOne ℝ (v i) (v i))
        (sd_isHilbertSchmidt_finset_sum s
          (fun i => InnerProductSpace.rankOne ℝ (v i) (v i))
          (fun i => isHilbertSchmidt_rankOne (v i) (v i))) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫_ℝ ^ 2 := by
  classical
  let f : κ → E →L[ℝ] E := fun i => InnerProductSpace.rankOne ℝ (v i) (v i)
  have hf : ∀ i, IsHilbertSchmidt (f i) := fun i => isHilbertSchmidt_rankOne (v i) (v i)
  let hsum := sd_isHilbertSchmidt_finset_sum s f hf
  rw [← sd_norm_hlJ_eq_hsNorm b hsum]
  rw [← real_inner_self_eq_norm_sq]
  exact sd_inner_hlJ_finset_self b s v v

/-- Norm squared of a finite linear combination of a basis. -/
lemma sd_norm_sq_sum_smul_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • b i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  have hinner : ∀ i ∈ s, ⟪a i • b i, ∑ j ∈ s, a j • b j⟫_ℝ = a i ^ 2 := by
    intro i hi
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i]
      ring
    · intro j hj hji
      rw [inner_smul_left, inner_smul_right]
      have hji' : ⟪b i, b j⟫_ℝ = 0 := by
        have h := orthonormal_iff_ite.mp b.orthonormal i j
        have hne : i ≠ j := fun h' => hji h'.symm
        simpa [hne] using h
      simp [hji']
    · intro hi'
      exact absurd hi hi'
  rw [Finset.sum_congr rfl hinner]

/-- Hilbert–Schmidt norm squared of a finite rank-one matrix operator in the
basis `b`: `‖∑_{i∈F}∑_{j∈G} c i j |b i⟩⟨b j|‖_HS² = ∑ c i j²`. -/
lemma sd_hsNorm_sq_finset_rankOne_basis {ι : Type*} (b : HilbertBasis ι ℝ E)
    (F G : Finset ι) (c : ι → ι → ℝ)
    (h : IsHilbertSchmidt
      (∑ i ∈ F, ∑ j ∈ G, c i j • InnerProductSpace.rankOne ℝ (b i) (b j))) :
    hsNorm (∑ i ∈ F, ∑ j ∈ G, c i j • InnerProductSpace.rankOne ℝ (b i) (b j)) h ^ 2 =
      ∑ i ∈ F, ∑ j ∈ G, c i j ^ 2 := by
  classical
  let Z : E →L[ℝ] E :=
    ∑ i ∈ F, ∑ j ∈ G, c i j • InnerProductSpace.rankOne ℝ (b i) (b j)
  have hZ : IsHilbertSchmidt Z := h
  rw [sd_hsNorm_sq_eq_tsum_basis b hZ]
  -- compute Z (b k)
  have hZapply : ∀ k : ι, Z (b k) =
      ∑ i ∈ F, (if k ∈ G then c i k else 0) • b i := by
    intro k
    simp only [Z]
    simp [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
  have hnorm : ∀ k : ι, ‖Z (b k)‖ ^ 2 = if k ∈ G then ∑ i ∈ F, c i k ^ 2 else 0 := by
    intro k
    rw [hZapply k]
    by_cases hk : k ∈ G
    · simp only [hk, if_true]
      exact sd_norm_sq_sum_smul_basis b F (fun i => c i k)
    · simp [hk]
  have htsum : ∑' k, ‖Z (b k)‖ ^ 2 = ∑ k ∈ G, ∑ i ∈ F, c i k ^ 2 := by
    rw [tsum_eq_sum (s := G)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hnorm k, if_pos hk]
    · intro k hk
      rw [hnorm k, if_neg hk]
  rw [htsum, Finset.sum_comm]

/-- Finite-dimensional Hilbert–Schmidt Gram inequality: for two finite
families of vectors, the squared Frobenius norm of their cross-Gram matrix is
bounded by the geometric mean of the squared Frobenius norms of the two
Gram matrices. -/
lemma sd_gram_cross_le {κ ν ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset κ) (t : Finset ν) (a : κ → E) (c : ν → E) :
    ∑ i ∈ s, ∑ j ∈ t, ⟪a i, c j⟫_ℝ ^ 2 ≤
      Real.sqrt (∑ i ∈ s, ∑ i' ∈ s, ⟪a i, a i'⟫_ℝ ^ 2) *
      Real.sqrt (∑ j ∈ t, ∑ j' ∈ t, ⟪c j, c j'⟫_ℝ ^ 2) := by
  classical
  let X : E →L[ℝ] E := ∑ i ∈ s, InnerProductSpace.rankOne ℝ (a i) (a i)
  let Y : E →L[ℝ] E := ∑ j ∈ t, InnerProductSpace.rankOne ℝ (c j) (c j)
  have hX : IsHilbertSchmidt X :=
    sd_isHilbertSchmidt_finset_sum s _ (fun i => isHilbertSchmidt_rankOne (a i) (a i))
  have hY : IsHilbertSchmidt Y :=
    sd_isHilbertSchmidt_finset_sum t _ (fun j => isHilbertSchmidt_rankOne (c j) (c j))
  have hinner : ⟪Proofs.hlJ b X, Proofs.hlJ b Y⟫_ℝ =
      ∑ i ∈ s, ∑ j ∈ t, ⟪a i, c j⟫_ℝ ^ 2 := by
    -- adapt sd_inner_hlJ_finset_self to two different finsets
    let f : κ → E →L[ℝ] E := fun i => InnerProductSpace.rankOne ℝ (a i) (a i)
    let g : ν → E →L[ℝ] E := fun j => InnerProductSpace.rankOne ℝ (c j) (c j)
    have hf : ∀ i, IsHilbertSchmidt (f i) := fun i => isHilbertSchmidt_rankOne (a i) (a i)
    have hg : ∀ j, IsHilbertSchmidt (g j) := fun j => isHilbertSchmidt_rankOne (c j) (c j)
    change ⟪Proofs.hlJ b (∑ i ∈ s, f i), Proofs.hlJ b (∑ j ∈ t, g j)⟫_ℝ = _
    rw [sd_hlJ_finset_sum b s f hf, sd_hlJ_finset_sum b t g hg]
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    exact sd_inner_hlJ_rankOne_self b (a i) (c j)
  have hnormX : ‖Proofs.hlJ b X‖ ^ 2 = ∑ i ∈ s, ∑ i' ∈ s, ⟪a i, a i'⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sd_inner_hlJ_finset_self b s a a
  have hnormY : ‖Proofs.hlJ b Y‖ ^ 2 = ∑ j ∈ t, ∑ j' ∈ t, ⟪c j, c j'⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sd_inner_hlJ_finset_self b t c c
  have hcs : |⟪Proofs.hlJ b X, Proofs.hlJ b Y⟫_ℝ| ≤
      ‖Proofs.hlJ b X‖ * ‖Proofs.hlJ b Y‖ := abs_real_inner_le_norm _ _
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ t, ⟪a i, c j⟫_ℝ ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have h1 : ∑ i ∈ s, ∑ j ∈ t, ⟪a i, c j⟫_ℝ ^ 2 ≤
      ‖Proofs.hlJ b X‖ * ‖Proofs.hlJ b Y‖ := by
    rw [← hinner]; exact (abs_le.mp hcs).2
  have hXeq : ‖Proofs.hlJ b X‖ = Real.sqrt (∑ i ∈ s, ∑ i' ∈ s, ⟪a i, a i'⟫_ℝ ^ 2) := by
    rw [← hnormX, Real.sqrt_sq (norm_nonneg (Proofs.hlJ b X))]
  have hYeq : ‖Proofs.hlJ b Y‖ = Real.sqrt (∑ j ∈ t, ∑ j' ∈ t, ⟪c j, c j'⟫_ℝ ^ 2) := by
    rw [← hnormY, Real.sqrt_sq (norm_nonneg (Proofs.hlJ b Y))]
  rwa [hXeq, hYeq] at h1

/-- Partial Gram sum bound for a Schatten-4 operator in a Hilbert basis. -/
lemma sd_gram_partial_le {ι : Type*} (b : HilbertBasis ι ℝ E)
    (s : Finset ι) {A : E →L[ℝ] E} (hA : IsSchatten4 A) :
    ∑ i ∈ s, ∑ j ∈ s, ⟪A (b i), A (b j)⟫_ℝ ^ 2 ≤ hsNorm (A† ∘L A) hA ^ 2 := by
  classical
  let C : E →L[ℝ] E := A† ∘L A
  have hC : IsHilbertSchmidt C := hA
  let f : ι → ι → ℝ := fun i j => ⟪A (b i), A (b j)⟫_ℝ ^ 2
  have hrow_eq : ∀ i, ∑' j, f i j = ‖C (b i)‖ ^ 2 := by
    intro i
    rw [← b.tsum_norm_inner_sq (C (b i))]
    refine tsum_congr (fun j => ?_)
    have h : ⟪b j, C (b i)⟫_ℝ = ⟪A (b i), A (b j)⟫_ℝ := by
      change ⟪b j, (A†) (A (b i))⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_comm _ _
    simp only [f, Real.norm_eq_abs, sq_abs]
    rw [← h]
  have hrow_summable : ∀ i, Summable (f i) := by
    intro i
    have hsum := b.summable_norm_inner_sq (C (b i))
    refine hsum.congr (fun j => ?_)
    have h : ⟪b j, C (b i)⟫_ℝ = ⟪A (b i), A (b j)⟫_ℝ := by
      change ⟪b j, (A†) (A (b i))⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_comm _ _
    simp only [f, Real.norm_eq_abs, sq_abs]
    rw [← h]
  have hstep1 : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ ∑ i ∈ s, ∑' j, f i j := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    exact Summable.sum_le_tsum s (fun j _ => sq_nonneg _) (hrow_summable i)
  have hstep2 : ∑ i ∈ s, ∑' j, f i j ≤ ∑' i, ∑' j, f i j := by
    have houter : Summable fun i => ∑' j, f i j := by
      have hfun : (fun i => ∑' j, f i j) = fun i => ‖C (b i)‖ ^ 2 := funext hrow_eq
      rw [hfun]
      exact ps_IsHilbertSchmidt_summable_along hC b
    exact Summable.sum_le_tsum s (fun i _ => tsum_nonneg (fun j => sq_nonneg _)) houter
  have hstep3 : ∑' i, ∑' j, f i j = ∑' i, ‖C (b i)‖ ^ 2 :=
    tsum_congr hrow_eq
  have hstep4 : ∑' i, ‖C (b i)‖ ^ 2 = hsNorm C hC ^ 2 :=
    (sd_hsNorm_sq_eq_tsum_basis b hC).symm
  calc ∑ i ∈ s, ∑ j ∈ s, f i j ≤ ∑ i ∈ s, ∑' j, f i j := hstep1
    _ ≤ ∑' i, ∑' j, f i j := hstep2
    _ = ∑' i, ‖C (b i)‖ ^ 2 := hstep3
    _ = hsNorm C hC ^ 2 := hstep4


/-! ### Truncations adapted to a Hilbert basis and the Schatten-4 Hölder inequality -/

/-- The orthogonal projection onto the span of a finite subset of a Hilbert
basis. -/
noncomputable def sd_proj {ι : Type*} (b : HilbertBasis ι ℝ E) (F : Finset ι) :
    E →L[ℝ] E :=
  ∑ i ∈ F, InnerProductSpace.rankOne ℝ (b i) (b i)

lemma sd_proj_selfAdjoint {ι : Type*} (b : HilbertBasis ι ℝ E) (F : Finset ι) :
    (sd_proj b F)† = sd_proj b F := by
  simp [sd_proj, InnerProductSpace.adjoint_rankOne]

lemma sd_tendsto_proj {ι : Type*} (b : HilbertBasis ι ℝ E) (x : E) :
    Tendsto (fun F : Finset ι => (sd_proj b F) x) atTop (𝓝 x) := by
  have hfun : (fun F : Finset ι => (sd_proj b F) x) =
      fun F => ∑ i ∈ F, b.repr x i • b i := by
    funext F
    simp [sd_proj, InnerProductSpace.rankOne_apply, HilbertBasis.repr_apply_apply]
  rw [hfun]
  exact b.hasSum_repr x

/-- Left truncation `∑_{i ∈ F} |b i⟩⟨A b i| = P_F ∘ A†`. -/
noncomputable def sd_truncLeft {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (F : Finset ι) : E →L[ℝ] E :=
  ∑ i ∈ F, InnerProductSpace.rankOne ℝ (b i) (A (b i))

/-- Right truncation `∑_{j ∈ G} |B b j⟩⟨b j| = B ∘ P_G`. -/
noncomputable def sd_truncRight {ι : Type*} (b : HilbertBasis ι ℝ E)
    (B : E →L[ℝ] E) (G : Finset ι) : E →L[ℝ] E :=
  ∑ j ∈ G, InnerProductSpace.rankOne ℝ (B (b j)) (b j)

lemma sd_tendsto_truncLeft {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (x : E) :
    Tendsto (fun F : Finset ι => (sd_truncLeft b A F) x) atTop (𝓝 ((A†) x)) := by
  have h := sd_tendsto_proj b ((A†) x)
  have hfun : (fun F : Finset ι => (sd_truncLeft b A F) x) =
      fun F => (sd_proj b F) ((A†) x) := by
    funext F
    simp [sd_truncLeft, sd_proj, Finset.sum_apply, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hfun]
  exact h

lemma sd_tendsto_truncRight {ι : Type*} (b : HilbertBasis ι ℝ E)
    (B : E →L[ℝ] E) (x : E) :
    Tendsto (fun G : Finset ι => (sd_truncRight b B G) x) atTop (𝓝 (B x)) := by
  have h := (B.continuous.tendsto x).comp (sd_tendsto_proj b x)
  have hfun : (fun G : Finset ι => (sd_truncRight b B G) x) =
      fun G => B ((sd_proj b G) x) := by
    funext G
    simp [sd_truncRight, sd_proj, Finset.sum_apply, InnerProductSpace.rankOne_apply,
      map_sum]
  rw [hfun]
  exact h

/-- Composition of two finite sums of continuous linear maps. -/
lemma sd_sum_comp_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → E →L[ℝ] E) (g : β → E →L[ℝ] E) :
    (∑ i ∈ s, f i) ∘L (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, f i ∘L g j := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  simp [map_sum]
  rw [Finset.sum_comm]

lemma sd_rankOne_smul_isHS {ι : Type*} (b : HilbertBasis ι ℝ E)
    (i j : ι) (c : ℝ) :
    IsHilbertSchmidt (c • InnerProductSpace.rankOne ℝ (b i) (b j)) :=
  isHilbertSchmidt_smul _ (isHilbertSchmidt_rankOne (b i) (b j)) c

lemma sd_trunc_comp_eq {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A B : E →L[ℝ] E) (F G : Finset ι) :
    sd_truncLeft b A F ∘L sd_truncRight b B G =
      ∑ i ∈ F, ∑ j ∈ G, (⟪A (b i), B (b j)⟫_ℝ) •
        InnerProductSpace.rankOne ℝ (b i) (b j) := by
  unfold sd_truncLeft sd_truncRight
  rw [sd_sum_comp_sum]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  exact InnerProductSpace.rankOne_comp_rankOne (b i) (A (b i)) (B (b j)) (b j)

lemma sd_trunc_comp_isHS {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A B : E →L[ℝ] E) (F G : Finset ι) :
    IsHilbertSchmidt (sd_truncLeft b A F ∘L sd_truncRight b B G) := by
  rw [sd_trunc_comp_eq]
  refine sd_isHilbertSchmidt_finset_sum F _ (fun i => ?_)
  refine sd_isHilbertSchmidt_finset_sum G _ (fun j => ?_)
  exact sd_rankOne_smul_isHS b i j _


/-- **Schatten-4 Hölder inequality**: for two `S₄` operators `A` and `B`,
`A† B` is Hilbert–Schmidt with `‖A† B‖_HS ≤ ‖A‖_{S₄} ‖B‖_{S₄}`. -/
lemma sd_holder_hs {A B : E →L[ℝ] E} (hA : IsSchatten4 A) (hB : IsSchatten4 B) :
    IsHilbertSchmidt (A† ∘L B) ∧
      ∀ h, hsNorm (A† ∘L B) h ≤ schatten4Norm A hA * schatten4Norm B hB := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let C : ℝ := schatten4Norm A hA * schatten4Norm B hB
  have hC0 : 0 ≤ C :=
    mul_nonneg (schatten4Norm_nonneg A hA) (schatten4Norm_nonneg B hB)
  -- Step 1: for each finite `G`, `A† ∘ sd_truncRight b B G` is HS with bound `C`.
  have hstep1 : ∀ G : Finset ι,
      ∃ h : IsHilbertSchmidt (A† ∘L sd_truncRight b B G),
        hsNorm (A† ∘L sd_truncRight b B G) h ≤ C := by
    intro G
    have hbase : ∀ F : Finset ι,
        IsHilbertSchmidt (sd_truncLeft b A F ∘L sd_truncRight b B G) :=
      fun F => sd_trunc_comp_isHS b A B F G
    have hbound : ∀ F : Finset ι,
        hsNorm (sd_truncLeft b A F ∘L sd_truncRight b B G) (hbase F) ≤ C := by
      intro F
      let coeff : ι → ι → ℝ := fun i j => ⟪A (b i), B (b j)⟫_ℝ
      let Zsum : E →L[ℝ] E :=
        ∑ i ∈ F, ∑ j ∈ G, coeff i j • InnerProductSpace.rankOne ℝ (b i) (b j)
      have hZsum : IsHilbertSchmidt Zsum := by
        refine sd_isHilbertSchmidt_finset_sum F _ (fun i => ?_)
        refine sd_isHilbertSchmidt_finset_sum G _ (fun j => ?_)
        exact sd_rankOne_smul_isHS b i j (coeff i j)
      have hsqZ := sd_hsNorm_sq_finset_rankOne_basis b F G coeff hZsum
      have hcongr : hsNorm (sd_truncLeft b A F ∘L sd_truncRight b B G) (hbase F) =
          hsNorm Zsum hZsum :=
        sd_hsNorm_congr_op (sd_trunc_comp_eq b A B F G) (hbase F) hZsum
      have hsq : hsNorm (sd_truncLeft b A F ∘L sd_truncRight b B G) (hbase F) ^ 2 =
          ∑ i ∈ F, ∑ j ∈ G, coeff i j ^ 2 := by
        rw [hcongr]
        exact hsqZ
      have hcross := sd_gram_cross_le b F G (fun i => A (b i)) (fun j => B (b j))
      have hGA := sd_gram_partial_le b F hA
      have hGB := sd_gram_partial_le b G hB
      have hA2 : hsNorm (A† ∘L A) hA = schatten4Norm A hA ^ 2 :=
        (sd_schatten4Norm_sq hA).symm
      have hB2 : hsNorm (B† ∘L B) hB = schatten4Norm B hB ^ 2 :=
        (sd_schatten4Norm_sq hB).symm
      have hGA' : ∑ i ∈ F, ∑ j ∈ F, ⟪A (b i), A (b j)⟫_ℝ ^ 2 ≤
          (schatten4Norm A hA ^ 2) ^ 2 := by
        have h := hGA
        rw [hA2] at h
        exact h
      have hGB' : ∑ i ∈ G, ∑ j ∈ G, ⟪B (b i), B (b j)⟫_ℝ ^ 2 ≤
          (schatten4Norm B hB ^ 2) ^ 2 := by
        have h := hGB
        rw [hB2] at h
        exact h
      have hA_nn : 0 ≤ schatten4Norm A hA ^ 2 := sq_nonneg _
      have hB_nn : 0 ≤ schatten4Norm B hB ^ 2 := sq_nonneg _
      have hsqrtA : Real.sqrt (∑ i ∈ F, ∑ j ∈ F, ⟪A (b i), A (b j)⟫_ℝ ^ 2) ≤
          schatten4Norm A hA ^ 2 := by
        have hle := Real.sqrt_le_sqrt hGA'
        rwa [Real.sqrt_sq hA_nn] at hle
      have hsqrtB : Real.sqrt (∑ i ∈ G, ∑ j ∈ G, ⟪B (b i), B (b j)⟫_ℝ ^ 2) ≤
          schatten4Norm B hB ^ 2 := by
        have hle := Real.sqrt_le_sqrt hGB'
        rwa [Real.sqrt_sq hB_nn] at hle
      have hslack : ∑ i ∈ F, ∑ j ∈ G, coeff i j ^ 2 ≤ C ^ 2 := by
        have hmul := mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) hA_nn
        have h1 : ∑ i ∈ F, ∑ j ∈ G, coeff i j ^ 2 ≤
            Real.sqrt (∑ i ∈ F, ∑ j ∈ F, ⟪A (b i), A (b j)⟫_ℝ ^ 2) *
            Real.sqrt (∑ i ∈ G, ∑ j ∈ G, ⟪B (b i), B (b j)⟫_ℝ ^ 2) := hcross
        have h2 : schatten4Norm A hA ^ 2 * schatten4Norm B hB ^ 2 = C ^ 2 := by
          simp only [C, mul_pow]
        calc ∑ i ∈ F, ∑ j ∈ G, coeff i j ^ 2
            ≤ Real.sqrt (∑ i ∈ F, ∑ j ∈ F, ⟪A (b i), A (b j)⟫_ℝ ^ 2) *
              Real.sqrt (∑ i ∈ G, ∑ j ∈ G, ⟪B (b i), B (b j)⟫_ℝ ^ 2) := h1
          _ ≤ schatten4Norm A hA ^ 2 * schatten4Norm B hB ^ 2 := hmul
          _ = C ^ 2 := h2
      have hsqC : hsNorm (sd_truncLeft b A F ∘L sd_truncRight b B G) (hbase F) ^ 2 ≤
          C ^ 2 := by
        rw [hsq]
        exact hslack
      have hnonneg := hsNorm_nonneg (sd_truncLeft b A F ∘L sd_truncRight b B G) (hbase F)
      nlinarith [hsqC, hnonneg, hC0]
    have hconv : ∀ x : E,
        Tendsto (fun F : Finset ι =>
            (sd_truncLeft b A F ∘L sd_truncRight b B G) x) atTop
          (𝓝 ((A† ∘L sd_truncRight b B G) x)) := by
      intro x
      have h := sd_tendsto_truncLeft b A ((sd_truncRight b B G) x)
      simpa [ContinuousLinearMap.comp_apply] using h
    exact sd_isHilbertSchmidt_of_tendsto_strong
      (κ := Finset ι) (l := atTop)
      (Z := fun F => sd_truncLeft b A F ∘L sd_truncRight b B G)
      (Zlim := A† ∘L sd_truncRight b B G) (C := C)
      hbase hbound hC0 hconv
  -- Step 2: let `G → atTop`; `A† ∘ B` is HS with bound `C`.
  have hZ2 : ∀ G : Finset ι, IsHilbertSchmidt (A† ∘L sd_truncRight b B G) :=
    fun G => (hstep1 G).choose
  have hZ2b : ∀ G : Finset ι,
      hsNorm (A† ∘L sd_truncRight b B G) (hZ2 G) ≤ C :=
    fun G => (hstep1 G).choose_spec
  have hconv2 : ∀ x : E,
      Tendsto (fun G : Finset ι => (A† ∘L sd_truncRight b B G) x) atTop
        (𝓝 ((A† ∘L B) x)) := by
    intro x
    have h1 := sd_tendsto_truncRight b B x
    have h2 := ((A†).continuous.tendsto (B x)).comp h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using h2
  obtain ⟨hfinal, hboundFinal⟩ := sd_isHilbertSchmidt_of_tendsto_strong
    (κ := Finset ι) (l := atTop)
    (Z := fun G => A† ∘L sd_truncRight b B G) (Zlim := A† ∘L B) (C := C)
    hZ2 hZ2b hC0 hconv2
  refine ⟨hfinal, fun h => ?_⟩
  rw [sd_hsNorm_congr_proof h hfinal]
  exact hboundFinal

/-- Adjoint invariance of the Schatten-4 class, via strong approximations
`∑_{i∈F} |A b i⟩⟨A b i|` of `A A†`. -/
lemma sd_hsNorm_adjoint_comp_le (A : E →L[ℝ] E) (hA : IsSchatten4 A) :
    IsHilbertSchmidt (A ∘L A†) ∧
      ∀ h, hsNorm (A ∘L A†) h ≤ hsNorm (A† ∘L A) hA := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let C : ℝ := hsNorm (A† ∘L A) hA
  have hC0 : 0 ≤ C := hsNorm_nonneg _ _
  let Op : Finset ι → E →L[ℝ] E := fun F =>
    ∑ i ∈ F, InnerProductSpace.rankOne ℝ (A (b i)) (A (b i))
  have hOp : ∀ F, IsHilbertSchmidt (Op F) := by
    intro F
    refine sd_isHilbertSchmidt_finset_sum F _ (fun i => ?_)
    exact isHilbertSchmidt_rankOne (A (b i)) (A (b i))
  have hOpb : ∀ F, hsNorm (Op F) (hOp F) ≤ C := by
    intro F
    let hsum := sd_isHilbertSchmidt_finset_sum F
      (fun i => InnerProductSpace.rankOne ℝ (A (b i)) (A (b i)))
      (fun i => isHilbertSchmidt_rankOne (A (b i)) (A (b i)))
    have hsq : hsNorm (Op F) (hOp F) ^ 2 =
        ∑ i ∈ F, ∑ j ∈ F, ⟪A (b i), A (b j)⟫_ℝ ^ 2 := by
      have hcongr : hsNorm (Op F) (hOp F) = hsNorm (Op F) hsum :=
        sd_hsNorm_congr_proof (hOp F) hsum
      rw [hcongr]
      exact sd_hsNorm_sq_finset_self b F (fun i => A (b i))
    have hle := sd_gram_partial_le b F hA
    have hsqle : hsNorm (Op F) (hOp F) ^ 2 ≤ C ^ 2 := by
      rw [hsq]
      exact hle
    have h0 := hsNorm_nonneg (Op F) (hOp F)
    nlinarith [hsqle, h0, hC0]
  have hconv : ∀ x : E,
      Tendsto (fun F : Finset ι => (Op F) x) atTop (𝓝 ((A ∘L A†) x)) := by
    intro x
    have h1 := sd_tendsto_proj b ((A†) x)
    have h2 := (A.continuous.tendsto ((A†) x)).comp h1
    have hfun : (fun F : Finset ι => (Op F) x) =
        fun F => A ((sd_proj b F) ((A†) x)) := by
      funext F
      simp [Op, sd_proj, Finset.sum_apply, InnerProductSpace.rankOne_apply, map_sum,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hfun]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using h2
  obtain ⟨hfinal, hboundFinal⟩ := sd_isHilbertSchmidt_of_tendsto_strong
    (κ := Finset ι) (l := atTop) (Z := Op) (Zlim := A ∘L A†) (C := C)
    hOp hOpb hC0 hconv
  refine ⟨hfinal, fun h => ?_⟩
  rw [sd_hsNorm_congr_proof h hfinal]
  exact hboundFinal

/-- Adjoint invariance of the Schatten-4 class. -/
lemma sd_isSchatten4_adjoint (A : E →L[ℝ] E) (hA : IsSchatten4 A) :
    IsSchatten4 (A†) := by
  have h := (sd_hsNorm_adjoint_comp_le A hA).1
  unfold IsSchatten4
  simpa [ContinuousLinearMap.adjoint_adjoint] using h


/-- Adjoint invariance of the Schatten-4 norm. -/
lemma sd_schatten4Norm_adjoint_eq (A : E →L[ℝ] E) (hA : IsSchatten4 A) :
    schatten4Norm (A†) (sd_isSchatten4_adjoint A hA) = schatten4Norm A hA := by
  have h1 := sd_hsNorm_adjoint_comp_le A hA
  have hAadj : IsSchatten4 (A†) := sd_isSchatten4_adjoint A hA
  obtain ⟨hC2', hbound2⟩ := sd_hsNorm_adjoint_comp_le (A†) hAadj
  have heq1 : (A† ∘L (A†)†) = (A† ∘L A) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have heq2 : ((A†)† ∘L A†) = (A ∘L A†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hL : hsNorm (A† ∘L (A†)†) hC2' = hsNorm (A† ∘L A) hA :=
    sd_hsNorm_congr_op heq1 hC2' hA
  have hR : hsNorm ((A†)† ∘L A†) hAadj = hsNorm (A ∘L A†) h1.1 :=
    sd_hsNorm_congr_op heq2 hAadj h1.1
  have h1le : hsNorm (A ∘L A†) h1.1 ≤ hsNorm (A† ∘L A) hA := h1.2 h1.1
  have h2le : hsNorm (A† ∘L A) hA ≤ hsNorm (A ∘L A†) h1.1 := by
    have hb := hbound2 hC2'
    rwa [hL, hR] at hb
  have hEq : hsNorm (A† ∘L A) hA = hsNorm (A ∘L A†) h1.1 :=
    le_antisymm h2le h1le
  have hsq1 : schatten4Norm (A†) hAadj ^ 2 =
      hsNorm ((A†)† ∘L A†) hAadj := sd_schatten4Norm_sq hAadj
  have hsq2 : schatten4Norm A hA ^ 2 = hsNorm (A† ∘L A) hA := sd_schatten4Norm_sq hA
  have hsqeq : schatten4Norm (A†) hAadj ^ 2 = schatten4Norm A hA ^ 2 := by
    rw [hsq1, hsq2, hR, ← hEq]
  have hnn1 := schatten4Norm_nonneg (A†) hAadj
  have hnn2 := schatten4Norm_nonneg A hA
  nlinarith [hsqeq, hnn1, hnn2]

/-- **Schatten-4 Hölder for products**: the product of two `S₄` operators is
Hilbert–Schmidt with norm bounded by the product of the `S₄` norms. -/
lemma sd_schatten4_comp_hs {A B : E →L[ℝ] E} (hA : IsSchatten4 A) (hB : IsSchatten4 B) :
    IsHilbertSchmidt (A ∘L B) ∧
      ∀ h, hsNorm (A ∘L B) h ≤ schatten4Norm A hA * schatten4Norm B hB := by
  have hAadj : IsSchatten4 (A†) := sd_isSchatten4_adjoint A hA
  have h := sd_holder_hs hAadj hB
  have heq : ((A†)† ∘L B) = (A ∘L B) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hHS : IsHilbertSchmidt (A ∘L B) := by
    have := h.1
    rwa [ContinuousLinearMap.adjoint_adjoint] at this
  refine ⟨hHS, fun hfinal => ?_⟩
  have hb := h.2 h.1
  have hnormeq : hsNorm (A ∘L B) hfinal = hsNorm ((A†)† ∘L B) h.1 :=
    (sd_hsNorm_congr_op heq h.1 hfinal).symm
  calc hsNorm (A ∘L B) hfinal
      = hsNorm ((A†)† ∘L B) h.1 := hnormeq
    _ ≤ schatten4Norm (A†) hAadj * schatten4Norm B hB := hb
    _ = schatten4Norm A hA * schatten4Norm B hB := by
        rw [sd_schatten4Norm_adjoint_eq A hA]

/-- `S₄` Hölder in the other order: `A B†` is Hilbert–Schmidt. -/
lemma sd_schatten4_comp_adjoint_hs {A B : E →L[ℝ] E}
    (hA : IsSchatten4 A) (hB : IsSchatten4 B) :
    IsHilbertSchmidt (A ∘L B†) ∧
      ∀ h, hsNorm (A ∘L B†) h ≤ schatten4Norm A hA * schatten4Norm B hB := by
  have hBadj : IsSchatten4 (B†) := sd_isSchatten4_adjoint B hB
  have h := sd_schatten4_comp_hs hA hBadj
  have hnorm := sd_schatten4Norm_adjoint_eq B hB
  refine ⟨h.1, fun hh => ?_⟩
  have hb := h.2 hh
  rwa [hnorm] at hb


/-- Adjoint of a finite sum of bounded operators. -/
lemma sd_adjoint_finset_sum {κ : Type*} (s : Finset κ) (f : κ → E →L[ℝ] E) :
    ContinuousLinearMap.adjoint (∑ i ∈ s, f i) =
      ∑ i ∈ s, ContinuousLinearMap.adjoint (f i) := by
  simp

/-- Finite sums of Schatten-4 operators are Schatten-4, with the triangle
inequality for the `S₄` norm. -/
lemma sd_schatten4_finset_sum {κ : Type*} (s : Finset κ) (f : κ → E →L[ℝ] E)
    (hf : ∀ i, IsSchatten4 (f i)) :
    IsSchatten4 (∑ i ∈ s, f i) ∧
      ∀ h, schatten4Norm (∑ i ∈ s, f i) h ≤
        ∑ i ∈ s, schatten4Norm (f i) (hf i) := by
  classical
  let g : κ → κ → E →L[ℝ] E := fun i j => ContinuousLinearMap.adjoint (f i) ∘L f j
  have hg : ∀ i j, IsHilbertSchmidt (g i j) :=
    fun i j => (sd_holder_hs (hf i) (hf j)).1
  have hgs : ∀ i, IsHilbertSchmidt (∑ j ∈ s, g i j) :=
    fun i => sd_isHilbertSchmidt_finset_sum s (fun j => g i j) (hg i)
  have hsumop : IsHilbertSchmidt (∑ i ∈ s, ∑ j ∈ s, g i j) :=
    sd_isHilbertSchmidt_finset_sum s (fun i => ∑ j ∈ s, g i j) hgs
  have hEq : ContinuousLinearMap.adjoint (∑ i ∈ s, f i) ∘L (∑ i ∈ s, f i) =
      ∑ i ∈ s, ∑ j ∈ s, g i j := by
    rw [sd_adjoint_finset_sum]
    exact sd_sum_comp_sum s s (fun i => ContinuousLinearMap.adjoint (f i)) f
  have hHS : IsHilbertSchmidt
      (ContinuousLinearMap.adjoint (∑ i ∈ s, f i) ∘L (∑ i ∈ s, f i)) := by
    rw [hEq]
    exact hsumop
  have hS : IsSchatten4 (∑ i ∈ s, f i) := by
    unfold IsSchatten4
    exact hHS
  have hbound : ∀ h, hsNorm
      (ContinuousLinearMap.adjoint (∑ i ∈ s, f i) ∘L (∑ i ∈ s, f i)) h ≤
      (∑ i ∈ s, schatten4Norm (f i) (hf i)) ^ 2 := by
    intro h
    have hcongr := sd_hsNorm_congr_op hEq h hsumop
    rw [hcongr]
    have hstep1 : hsNorm (∑ i ∈ s, ∑ j ∈ s, g i j) hsumop ≤
        ∑ i ∈ s, hsNorm (∑ j ∈ s, g i j) (hgs i) :=
      sd_hsNorm_finset_sum_le s (fun i => ∑ j ∈ s, g i j) hgs hsumop
    have hstep2 : ∀ i, hsNorm (∑ j ∈ s, g i j) (hgs i) ≤
        ∑ j ∈ s, hsNorm (g i j) (hg i j) :=
      fun i => sd_hsNorm_finset_sum_le s (fun j => g i j) (hg i) (hgs i)
    have hstep3 : ∀ i j, hsNorm (g i j) (hg i j) ≤
        schatten4Norm (f i) (hf i) * schatten4Norm (f j) (hf j) :=
      fun i j => (sd_holder_hs (hf i) (hf j)).2 (hg i j)
    calc hsNorm (∑ i ∈ s, ∑ j ∈ s, g i j) hsumop
        ≤ ∑ i ∈ s, hsNorm (∑ j ∈ s, g i j) (hgs i) := hstep1
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, hsNorm (g i j) (hg i j) :=
          Finset.sum_le_sum (fun i hi => hstep2 i)
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, schatten4Norm (f i) (hf i) * schatten4Norm (f j) (hf j) := by
          refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
          exact hstep3 i j
      _ = (∑ i ∈ s, schatten4Norm (f i) (hf i)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
  refine ⟨hS, fun h => ?_⟩
  have hsq : schatten4Norm (∑ i ∈ s, f i) h ^ 2 ≤
      (∑ i ∈ s, schatten4Norm (f i) (hf i)) ^ 2 := by
    rw [sd_schatten4Norm_sq h]
    exact hbound h
  have hnn1 := schatten4Norm_nonneg (∑ i ∈ s, f i) h
  have hnn2 : 0 ≤ ∑ i ∈ s, schatten4Norm (f i) (hf i) :=
    Finset.sum_nonneg (fun i _ => schatten4Norm_nonneg (f i) (hf i))
  nlinarith [hsq, hnn1, hnn2]


/-- If all finite orthonormal families satisfy the Hilbert–Schmidt bound
`C²`, then the operator is Hilbert–Schmidt with norm at most `C`. -/
lemma sd_isHilbertSchmidt_of_orthonormal_bound' {B : E →L[ℝ] E} {C : ℝ} (hC : 0 ≤ C)
    (hON : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℝ e →
      ∑ i, ‖B (e i)‖ ^ 2 ≤ C ^ 2) :
    ∃ hB : IsHilbertSchmidt B, hsNorm B hB ≤ C := by
  classical
  have hB : IsHilbertSchmidt B := isHilbertSchmidt_of_orthonormal_bound B (C ^ 2) hON
  refine ⟨hB, ?_⟩
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hsqeq := sd_hsNorm_sq_eq_tsum_basis b hB
  have hle : ∀ F : Finset ι, ∑ i ∈ F, ‖B (b i)‖ ^ 2 ≤ C ^ 2 := by
    intro F
    let N := F.card
    let g : Fin N → ι := fun j => ((F.equivFin.symm j : F) : ι)
    have hg : Function.Injective g := by
      intro j k hjk
      exact F.equivFin.symm.injective (Subtype.ext hjk)
    let e : Fin N → E := fun j => b (g j)
    have he : Orthonormal ℝ e := b.orthonormal.comp g hg
    have hONF := hON N e he
    have hsum_eq : ∑ j : Fin N, ‖B (e j)‖ ^ 2 = ∑ i ∈ F, ‖B (b i)‖ ^ 2 := by
      calc ∑ j : Fin N, ‖B (e j)‖ ^ 2
          = ∑ i : F, ‖B (b (i : ι))‖ ^ 2 := by
            refine Fintype.sum_equiv F.equivFin.symm (fun j => ‖B (e j)‖ ^ 2)
              (fun i : F => ‖B (b (i : ι))‖ ^ 2) ?_
            intro j
            rfl
        _ = ∑ i ∈ F, ‖B (b i)‖ ^ 2 := by
            simpa [Finset.univ_eq_attach] using Finset.sum_attach F (fun i => ‖B (b i)‖ ^ 2)
    rw [← hsum_eq]
    exact hONF
  have htsum_le : ∑' i, ‖B (b i)‖ ^ 2 ≤ C ^ 2 :=
    Real.tsum_le_of_sum_le (f := fun i => ‖B (b i)‖ ^ 2)
      (fun i => sq_nonneg _) hle
  have hsq : hsNorm B hB ^ 2 ≤ C ^ 2 := by
    rw [hsqeq]
    exact htsum_le
  have h0 := hsNorm_nonneg B hB
  nlinarith [hsq, h0, hC]

/-- Weak-operator limits of uniformly Hilbert–Schmidt-bounded sequences are
Hilbert–Schmidt with the same bound. -/
lemma sd_isHilbertSchmidt_of_tendsto_wot {Z : ℕ → E →L[ℝ] E} {B : E →L[ℝ] E} {C : ℝ}
    (hZ : ∀ n, IsHilbertSchmidt (Z n))
    (hZb : ∀ n, hsNorm (Z n) (hZ n) ≤ C) (hC : 0 ≤ C)
    (hwot : ∀ x y : E, Tendsto (fun n => ⟪y, Z n x⟫_ℝ) atTop (𝓝 ⟪y, B x⟫_ℝ)) :
    ∃ hB : IsHilbertSchmidt B, hsNorm B hB ≤ C := by
  classical
  have hON : ∀ (N : ℕ) (e : Fin N → E), Orthonormal ℝ e →
      ∑ i, ‖B (e i)‖ ^ 2 ≤ C ^ 2 := by
    intro N e he
    let S : ℝ := ∑ i, ‖B (e i)‖ ^ 2
    have hSnonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    -- convergence of the pairings
    have hterm : ∀ i : Fin N, Tendsto (fun n => ⟪B (e i), Z n (e i)⟫_ℝ) atTop
        (𝓝 ⟪B (e i), B (e i)⟫_ℝ) := fun i => hwot (e i) (B (e i))
    have hlim : Tendsto (fun n => ∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) atTop
        (𝓝 (∑ i, ⟪B (e i), B (e i)⟫_ℝ)) := by
      have hfin : ∀ s : Finset (Fin N),
          Tendsto (fun n => ∑ i ∈ s, ⟪B (e i), Z n (e i)⟫_ℝ) atTop
            (𝓝 (∑ i ∈ s, ⟪B (e i), B (e i)⟫_ℝ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
            simpa only [Finset.sum_insert hi] using (hterm i).add ih
      simpa using hfin Finset.univ
    have hlimS : ∑ i, ⟪B (e i), B (e i)⟫_ℝ = S := by
      simp only [S]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_self_eq_norm_sq]
    rw [hlimS] at hlim
    have hbound : ∀ n : ℕ, ∑ i, ⟪B (e i), Z n (e i)⟫_ℝ ≤ Real.sqrt S * C := by
      intro n
      have hcs1 : (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2 ≤
          S * ∑ i, ‖Z n (e i)‖ ^ 2 := by
        have h1 : (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2 ≤
            (∑ i, ‖B (e i)‖ ^ 2) * (∑ i, ‖Z n (e i)‖ ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun i => ‖B (e i)‖) (fun i => ‖Z n (e i)‖)
          have habs : |∑ i, ⟪B (e i), Z n (e i)⟫_ℝ| ≤
              ∑ i, ‖B (e i)‖ * ‖Z n (e i)‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact Finset.sum_le_sum (fun i _ => abs_real_inner_le_norm _ _)
          calc (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2
              = |∑ i, ⟪B (e i), Z n (e i)⟫_ℝ| ^ 2 := by rw [sq_abs]
            _ ≤ (∑ i, ‖B (e i)‖ * ‖Z n (e i)‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ ≤ (∑ i, ‖B (e i)‖ ^ 2) * (∑ i, ‖Z n (e i)‖ ^ 2) := hcs
        simpa only [S] using h1
      have hnormZ : ∑ i, ‖Z n (e i)‖ ^ 2 ≤ C ^ 2 := by
        calc ∑ i, ‖Z n (e i)‖ ^ 2 ≤ hsNorm (Z n) (hZ n) ^ 2 :=
              sd_orthonormal_sum_sq_le_hsNorm e he (hZ n)
          _ ≤ C ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg _ _) (hZb n) 2
      have hsqle : (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2 ≤ S * C ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnormZ hSnonneg
        exact hcs1.trans this
      have hsqrtS_nonneg : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
      have hle : ∑ i, ⟪B (e i), Z n (e i)⟫_ℝ ≤ |∑ i, ⟪B (e i), Z n (e i)⟫_ℝ| := le_abs_self _
      have h2 : (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2 ≤ (Real.sqrt S * C) ^ 2 := by
        calc (∑ i, ⟪B (e i), Z n (e i)⟫_ℝ) ^ 2 ≤ S * C ^ 2 := hsqle
          _ = (Real.sqrt S * C) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hSnonneg]
      have hnonneg_eq : Real.sqrt ((Real.sqrt S * C) ^ 2) = Real.sqrt S * C := by
        rw [Real.sqrt_sq (mul_nonneg hsqrtS_nonneg hC)]
      -- use nlinarith on squares with abs
      have h3 : |∑ i, ⟪B (e i), Z n (e i)⟫_ℝ| ≤ Real.sqrt S * C := by
        have h4 := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hsqrtS_nonneg hC)] at h4
      exact hle.trans h3
    have hSle : S ≤ Real.sqrt S * C := le_of_tendsto hlim (Eventually.of_forall hbound)
    have hSle_sq : S ≤ C ^ 2 := by
      have hSeq : S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hSnonneg).symm
      have hs_nn : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
      by_cases hs0 : Real.sqrt S = 0
      · have : S = 0 := by rw [hSeq, hs0]; ring
        rw [this]
        exact sq_nonneg C
      · have hspos : 0 < Real.sqrt S := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        have hmul : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * C := by
          calc Real.sqrt S * Real.sqrt S = (Real.sqrt S) ^ 2 := by ring
            _ = S := Real.sq_sqrt hSnonneg
            _ ≤ Real.sqrt S * C := hSle
        have hleC : Real.sqrt S ≤ C := le_of_mul_le_mul_left hmul hspos
        calc S = (Real.sqrt S) ^ 2 := hSeq
          _ ≤ C ^ 2 := pow_le_pow_left₀ hs_nn hleC 2
    simpa only [S] using hSle_sq
  exact sd_isHilbertSchmidt_of_orthonormal_bound' hC hON

/-- Strong limits of Schatten-4 operators with a uniform `S₄` bound remain
Schatten-4 with the same bound. -/
lemma sd_isSchatten4_of_tendsto_strong_seq {Z : ℕ → E →L[ℝ] E} {Zlim : E →L[ℝ] E} {C : ℝ}
    (hC : 0 ≤ C)
    (hZ4 : ∀ n, IsSchatten4 (Z n))
    (hZ4b : ∀ n, schatten4Norm (Z n) (hZ4 n) ≤ C)
    (hconv : ∀ x : E, Tendsto (fun n => Z n x) atTop (𝓝 (Zlim x))) :
    ∃ hZlim : IsSchatten4 Zlim, schatten4Norm Zlim hZlim ≤ C := by
  classical
  let Bn : ℕ → E →L[ℝ] E := fun n => ContinuousLinearMap.adjoint (Z n) ∘L Z n
  have hBn : ∀ n, IsHilbertSchmidt (Bn n) := fun n => hZ4 n
  have hBn_bound : ∀ n, hsNorm (Bn n) (hBn n) ≤ C ^ 2 := by
    intro n
    have hsq := sd_schatten4Norm_sq (hZ4 n)
    have hproof : hsNorm (Bn n) (hBn n) = hsNorm (Bn n) (hZ4 n) :=
      sd_hsNorm_congr_proof (hBn n) (hZ4 n)
    rw [hproof, ← hsq]
    exact pow_le_pow_left₀ (schatten4Norm_nonneg _ _) (hZ4b n) 2
  have hwot : ∀ x y : E, Tendsto (fun n => ⟪y, Bn n x⟫_ℝ) atTop
      (𝓝 ⟪y, (ContinuousLinearMap.adjoint Zlim ∘L Zlim) x⟫_ℝ) := by
    intro x y
    have hinner : Tendsto (fun n => ⟪Z n y, Z n x⟫_ℝ) atTop
        (𝓝 ⟪Zlim y, Zlim x⟫_ℝ) :=
      Filter.Tendsto.inner (hconv y) (hconv x)
    have hfun : ∀ n, ⟪y, Bn n x⟫_ℝ = ⟪Z n y, Z n x⟫_ℝ := by
      intro n
      simp only [Bn, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
    have hfun2 : ⟪y, (ContinuousLinearMap.adjoint Zlim ∘L Zlim) x⟫_ℝ =
        ⟪Zlim y, Zlim x⟫_ℝ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [hfun2]
    exact hinner.congr (fun n => (hfun n).symm)
  obtain ⟨hBlim, hBlim_bound⟩ := sd_isHilbertSchmidt_of_tendsto_wot
    hBn hBn_bound (sq_nonneg C) hwot
  have hZlim : IsSchatten4 Zlim := by
    unfold IsSchatten4
    exact hBlim
  refine ⟨hZlim, ?_⟩
  have hsq := sd_schatten4Norm_sq hZlim
  have hproof : hsNorm (ContinuousLinearMap.adjoint Zlim ∘L Zlim) hZlim =
      hsNorm (ContinuousLinearMap.adjoint Zlim ∘L Zlim) hBlim :=
    sd_hsNorm_congr_proof hZlim hBlim
  have hsqle : schatten4Norm Zlim hZlim ^ 2 ≤ C ^ 2 := by
    rw [hsq]
    rw [hproof]
    exact hBlim_bound
  have hnn := schatten4Norm_nonneg Zlim hZlim
  nlinarith [hsqle, hnn, hC]


/-- The Schatten-4 norm is independent of the chosen `S₄` proof. -/
lemma sd_schatten4Norm_congr_proof {A : E →L[ℝ] E} (h1 h2 : IsSchatten4 A) :
    schatten4Norm A h1 = schatten4Norm A h2 := by
  have hsq1 := sd_schatten4Norm_sq h1
  have hsq2 := sd_schatten4Norm_sq h2
  have hproof : hsNorm (A† ∘L A) h1 = hsNorm (A† ∘L A) h2 :=
    sd_hsNorm_congr_proof h1 h2
  have hsqeq : schatten4Norm A h1 ^ 2 = schatten4Norm A h2 ^ 2 := by
    calc schatten4Norm A h1 ^ 2 = hsNorm (A† ∘L A) h1 := hsq1
      _ = hsNorm (A† ∘L A) h2 := hproof
      _ = schatten4Norm A h2 ^ 2 := hsq2.symm
  nlinarith [schatten4Norm_nonneg A h1, schatten4Norm_nonneg A h2]

/-- The Schatten-4 norm is invariant under equality of operators. -/
lemma sd_schatten4Norm_congr_op {A B : E →L[ℝ] E} (h : A = B)
    (hA : IsSchatten4 A) (hB : IsSchatten4 B) :
    schatten4Norm A hA = schatten4Norm B hB := by
  subst h
  exact sd_schatten4Norm_congr_proof hA hB

end SDHSCalculus


/-! ### Propagator continuity and uniform norm bound -/

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Strong continuity of `s ↦ U_{s,0} x` on `[0,t]`. -/
lemma sd_U_continuousOn_apply (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- `s ↦ ‖U_{s,0} x‖` is continuous on `[0,t]`. -/
lemma sd_U_norm_continuousOn (D : LinearisedPropagatorData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) :
    ContinuousOn (fun s : ℝ => ‖D.Ufam s 0 x‖) (Set.Icc 0 t) :=
  (sd_U_continuousOn_apply D ht x).norm

/-- Uniform operator-norm bound for `U_{s,0}` on the profile time interval,
from scalar Grönwall on the integral equation. -/
lemma sd_U_norm_bound (hbase : C2Profile α T f)
    (D : LinearisedPropagatorData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M := by
  have hTpos : 0 < T := hbase.hT
  have hmem : (T + 1 : ℝ) ∈ profileTimeInterval T := ⟨by linarith, le_rfl⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (D.T_continuous :
      ContinuousOn D.Tfam (Set.Icc (0 : ℝ) (T + 1)))
  let MT : ℝ := max C 0
  have hMT0 : 0 ≤ MT := le_max_right _ _
  have hMT : ∀ r ∈ profileTimeInterval T, ‖D.Tfam r‖ ≤ MT := fun r hr =>
    (hC r hr).trans (le_max_left _ _)
  have hvec : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), ∀ s ∈ Set.Icc (0 : ℝ) (T + 1),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have hsp : s ∈ profileTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T + 1)) :=
      sd_U_norm_continuousOn D hmem x
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T + 1), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T + 1),
        g u ≤ ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ profileTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, MT * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul MT) ?_
        intro r hr
        exact (D.Tfam r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hMT r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, MT * g r = MT * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, MT * g r := by linarith
        _ = ‖x‖ + MT * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T + 1) (A := ‖x‖) (K := MT)
      (by linarith) hMT0 hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (MT * s) := hs'
      _ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hMT0)
  refine ⟨Real.exp (MT * (T + 1)), (Real.exp_pos _).le, fun s hs => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s ⟨hs.1, hs.2⟩
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (MT * (T + 1)) := h
    _ = Real.exp (MT * (T + 1)) * ‖x‖ := by ring

end PropagatorBounds


/-! ### Convergence of uniform left Riemann sums for continuous curves -/

/-- For a continuous curve `g : ℝ → G` on `[0,t]` with values in a real
Banach space, the uniform left Riemann sums converge to the Bochner integral
`∫_0^t g(s) ds`. -/
lemma sd_tendsto_riemannSum_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : ℝ → G} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Set.Icc 0 t)) :
    Tendsto (fun N : ℕ =>
      ∑ i ∈ Finset.range (N + 1),
        (t / ((N : ℝ) + 1)) • g ((i : ℝ) * t / ((N : ℝ) + 1)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  by_cases ht0 : t = 0
  · subst t
    simp [intervalIntegral.integral_same]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεpos : 0 < ε / (2 * t) := by positivity
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * t)) hεpos
  obtain ⟨K, hK⟩ := exists_nat_gt (t / δ)
  have hKpos : (0 : ℝ) < K := lt_trans (div_pos htpos hδpos) hK
  refine ⟨K, fun N hN => ?_⟩
  have hNge : (K : ℝ) ≤ N := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let step : ℝ := t / ((N : ℝ) + 1)
  have hstep_nonneg : 0 ≤ step := div_nonneg ht hN1pos.le
  have hstep_pos : 0 < step := div_pos htpos hN1pos
  let a : ℕ → ℝ := fun k => (k : ℝ) * step
  have hstep_lt : step < δ := by
    have hden : (K : ℝ) < (N : ℝ) + 1 := by linarith
    have h1 : step < t / (K : ℝ) := by
      simp only [step]
      exact div_lt_div_of_pos_left htpos hKpos hden
    have h2 : t / (K : ℝ) < δ := by
      rw [div_lt_iff₀ hKpos]
      have h := (div_lt_iff₀ hδpos).mp hK
      linarith
    linarith
  have ha_mem : ∀ k : ℕ, k ≤ N + 1 → a k ∈ Set.Icc (0 : ℝ) t := by
    intro k hk
    constructor
    · exact mul_nonneg (Nat.cast_nonneg k) hstep_nonneg
    · calc a k = (k : ℝ) * step := rfl
        _ ≤ ((N : ℝ) + 1) * step := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hstep_nonneg
        _ = t := by
            simp only [step]
            field_simp
  have ha_le : ∀ k : ℕ, k ≤ N → a k ≤ a (k + 1) := by
    intro k hk
    have hcast : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
    exact mul_le_mul_of_nonneg_right hcast hstep_nonneg
  have ha_step : ∀ k : ℕ, a (k + 1) - a k = step := by
    intro k
    simp only [a]
    push_cast
    ring
  have hint : ∀ k < N + 1, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    have hk_le : k + 1 ≤ N + 1 := Nat.succ_le_of_lt hk
    have hmem1 := ha_mem k (Nat.le_of_lt hk)
    have hmem2 := ha_mem (k + 1) hk_le
    have hcont : ContinuousOn g (Set.Icc (a k) (a (k + 1))) :=
      hg.mono (fun x hx => ⟨hmem1.1.trans hx.1, hx.2.trans hmem2.2⟩)
    exact hcont.intervalIntegrable_of_Icc (ha_le k (Nat.lt_succ_iff.mp hk))
  have hsum_int : ∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), g s =
      ∫ s in (0 : ℝ)..t, g s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := g) (μ := volume)
      (n := N + 1) hint
    have h0 : a 0 = 0 := by simp [a]
    have hN1 : a (N + 1) = t := by
      simp only [a, step]
      push_cast
      field_simp
    rwa [h0, hN1] at h
  -- rewrite the Riemann sum as a sum of integrals
  have hRS_eq : (∑ i ∈ Finset.range (N + 1),
        (t / ((N : ℝ) + 1)) • g ((i : ℝ) * t / ((N : ℝ) + 1))) =
      ∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), g (a i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have harg : (i : ℝ) * t / ((N : ℝ) + 1) = a i := by
      simp only [a, step]
      ring
    rw [harg]
    have hconst : (∫ s in a i..a (i + 1), g (a i)) =
        (a (i + 1) - a i) • g (a i) := intervalIntegral.integral_const _
    rw [hconst, ha_step i]
  -- difference as sum of integrals of differences
  have hInt_diff : ∀ i ∈ Finset.range (N + 1),
      (∫ s in a i..a (i + 1), g (a i)) - ∫ s in a i..a (i + 1), g s =
        ∫ s in a i..a (i + 1), (g (a i) - g s) := by
    intro i hi
    have hi_lt : i < N + 1 := Finset.mem_range.mp hi
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp hi_lt
    have hInt_g := hint i hi_lt
    have hInt_c : IntervalIntegrable (fun _ : ℝ => g (a i)) volume (a i) (a (i + 1)) :=
      intervalIntegrable_const
    exact (intervalIntegral.integral_sub hInt_c hInt_g).symm
  have hDiff : (∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), g (a i)) -
        ∫ s in (0 : ℝ)..t, g s =
      ∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), (g (a i) - g s) := by
    rw [← hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact hInt_diff i hi
  -- estimate the norm
  rw [dist_eq_norm, hRS_eq]
  have hbd : ‖(∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), g (a i)) -
        ∫ s in (0 : ℝ)..t, g s‖ ≤ ε / 2 := by
    rw [hDiff]
    have hnorm_sum : ‖∑ i ∈ Finset.range (N + 1),
          ∫ s in a i..a (i + 1), (g (a i) - g s)‖ ≤
        ∑ i ∈ Finset.range (N + 1),
          ‖∫ s in a i..a (i + 1), (g (a i) - g s)‖ :=
      norm_sum_le _ _
    have hnorm_int : ∀ i ∈ Finset.range (N + 1),
        ‖∫ s in a i..a (i + 1), (g (a i) - g s)‖ ≤
          ∫ s in a i..a (i + 1), ‖g (a i) - g s‖ := by
      intro i hi
      exact intervalIntegral.norm_integral_le_integral_norm (ha_le i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have hpoint : ∀ i ∈ Finset.range (N + 1), ∀ s ∈ Set.Icc (a i) (a (i + 1)),
        ‖g (a i) - g s‖ ≤ ε / (2 * t) := by
      intro i hi s hs
      have hi_lt : i < N + 1 := Finset.mem_range.mp hi
      have hmem1 := ha_mem i (Nat.le_of_lt hi_lt)
      have hmem2 := ha_mem (i + 1) (Nat.succ_le_of_lt hi_lt)
      have hsmem : s ∈ Set.Icc (0 : ℝ) t := ⟨hmem1.1.trans hs.1, hs.2.trans hmem2.2⟩
      have hdist : dist (a i) s < δ := by
        rw [Real.dist_eq]
        have hs_le : s - a i ≤ step := by
          have h1 : s - a i ≤ a (i + 1) - a i := sub_le_sub_right hs.2 (a i)
          rwa [ha_step i] at h1
        have hnonneg : 0 ≤ s - a i := by linarith [hs.1]
        rw [abs_sub_comm, abs_of_nonneg hnonneg]
        exact lt_of_le_of_lt hs_le hstep_lt
      have hclose := hδ (a i) hmem1 s hsmem hdist
      simpa [dist_eq_norm] using le_of_lt hclose
    have hnorm_int_const : ∀ i ∈ Finset.range (N + 1),
        ∫ s in a i..a (i + 1), ‖g (a i) - g s‖ ≤
          (a (i + 1) - a i) * (ε / (2 * t)) := by
      intro i hi
      have hi_lt : i < N + 1 := Finset.mem_range.mp hi
      have hle := ha_le i (Nat.lt_succ_iff.mp hi_lt)
      have hcont : ContinuousOn (fun s => ‖g (a i) - g s‖) (Set.Icc (a i) (a (i + 1))) := by
        refine ContinuousOn.norm ?_
        have hgcont : ContinuousOn g (Set.Icc (a i) (a (i + 1))) := by
          have hmem1 := ha_mem i (Nat.le_of_lt hi_lt)
          have hmem2 := ha_mem (i + 1) (Nat.succ_le_of_lt hi_lt)
          exact hg.mono (fun x hx => ⟨hmem1.1.trans hx.1, hx.2.trans hmem2.2⟩)
        exact continuousOn_const.sub hgcont
      have hInt_norm : IntervalIntegrable (fun s => ‖g (a i) - g s‖) volume (a i) (a (i + 1)) :=
        hcont.intervalIntegrable_of_Icc hle
      have hInt_const : IntervalIntegrable (fun _ : ℝ => ε / (2 * t)) volume (a i) (a (i + 1)) :=
        intervalIntegrable_const
      calc ∫ s in a i..a (i + 1), ‖g (a i) - g s‖
          ≤ ∫ s in a i..a (i + 1), (ε / (2 * t)) := by
            refine intervalIntegral.integral_mono_on hle hInt_norm hInt_const ?_
            intro s hs
            exact hpoint i hi s hs
        _ = (a (i + 1) - a i) * (ε / (2 * t)) := by
            rw [intervalIntegral.integral_const]
            simp [smul_eq_mul]
    calc ‖∑ i ∈ Finset.range (N + 1),
          ∫ s in a i..a (i + 1), (g (a i) - g s)‖
        ≤ ∑ i ∈ Finset.range (N + 1),
            ‖∫ s in a i..a (i + 1), (g (a i) - g s)‖ := hnorm_sum
      _ ≤ ∑ i ∈ Finset.range (N + 1), ∫ s in a i..a (i + 1), ‖g (a i) - g s‖ :=
          Finset.sum_le_sum hnorm_int
      _ ≤ ∑ i ∈ Finset.range (N + 1), (a (i + 1) - a i) * (ε / (2 * t)) :=
          Finset.sum_le_sum hnorm_int_const
      _ = (∑ i ∈ Finset.range (N + 1), (a (i + 1) - a i)) * (ε / (2 * t)) := by
          rw [Finset.sum_mul]
      _ = t * (ε / (2 * t)) := by
          congr 1
          have htel : ∑ i ∈ Finset.range (N + 1), (a (i + 1) - a i) = a (N + 1) - a 0 := by
            rw [Finset.sum_range_sub]
          have h0 : a 0 = 0 := by simp [a]
          have hN1 : a (N + 1) = t := by
            simp only [a, step]
            push_cast
            field_simp
          rw [htel, h0, hN1, sub_zero]
      _ = ε / 2 := by
          field_simp [htpos.ne']
  exact lt_of_le_of_lt hbd (by linarith)


/-! ### The Duhamel/Riemann-sum derivation of `hU4` and `hU4adj` -/

section DuhamelSchatten4

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform left Riemann sum for the Duhamel integral
`U_{t,0} - 1 = - ∫_0^t T_s U_{s,0} ds`. -/
noncomputable def sd_duhamelRiemann (D : LinearisedPropagatorData α T f) (t : ℝ) (N : ℕ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  - ∑ i ∈ Finset.range (N + 1),
      (t / ((N : ℝ) + 1)) •
        (D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1)) ∘L
          D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0)

lemma sd_duhamelRiemann_isSchatten4_bound
    (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f)
    {C4 M : ℝ} (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ profileTimeInterval T, ‖D.Ufam s 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) :
    ∃ h : IsSchatten4 (sd_duhamelRiemann D t N),
      schatten4Norm (sd_duhamelRiemann D t N) h ≤ C4 * M * t := by
  classical
  let d : ℝ := (N : ℝ) + 1
  have hdpos : 0 < d := by positivity
  let c : ℝ := t / d
  have hc0 : 0 ≤ c := div_nonneg ht.1 hdpos.le
  let term : ℕ → Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) := fun i =>
    if hi : i < N + 1 then
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
    else 0
  have hgrid_mem : ∀ i : ℕ, i < N + 1 →
      ((i : ℝ) * t / d) ∈ profileTimeInterval T := by
    intro i hi
    have hi_le : (i : ℝ) ≤ d := by
      have hile : i ≤ N + 1 := Nat.le_of_lt hi
      simpa [d] using (show (i : ℝ) ≤ (N : ℝ) + 1 by exact_mod_cast hile)
    have hsi_nonneg : 0 ≤ (i : ℝ) * t / d := by
      refine div_nonneg ?_ hdpos.le
      exact mul_nonneg (Nat.cast_nonneg i) ht.1
    have hsi_le_t : (i : ℝ) * t / d ≤ t := by
      rw [div_le_iff₀ hdpos]
      calc (i : ℝ) * t ≤ d * t := mul_le_mul_of_nonneg_right hi_le ht.1
        _ = t * d := by ring
    exact ⟨hsi_nonneg, by linarith [hsi_le_t, ht.2, hbase.hT]⟩
  have hterm4 : ∀ i, IsSchatten4 (term i) := by
    intro i
    by_cases hi : i < N + 1
    · have hsi := hgrid_mem i hi
      have hcomp : IsSchatten4
          (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
        sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
          (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      have hsmul : IsSchatten4
          (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
        sd_isSchatten4_smul _ hcomp c
      have hterm_eq : term i =
          c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
        dsimp only [term]
        rw [dif_pos hi]
      rw [hterm_eq]
      exact hsmul
    · have hterm_eq : term i = 0 := by
        dsimp only [term]
        rw [dif_neg hi]
      rw [hterm_eq]
      exact isSchatten4_zero
  have hterm_bound : ∀ i ∈ Finset.range (N + 1),
      schatten4Norm (term i) (hterm4 i) ≤ c * (C4 * M) := by
    intro i hi_range
    have hi : i < N + 1 := Finset.mem_range.mp hi_range
    have hsi := hgrid_mem i hi
    have hcomp : IsSchatten4
        (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
      sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
        (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
    have hsmul : IsSchatten4
        (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
      sd_isSchatten4_smul _ hcomp c
    have hterm_eq : term i =
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
      dsimp only [term]
      rw [dif_pos hi]
    let X : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
      D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0
    have hnorm1 : schatten4Norm (term i) (hterm4 i) =
        schatten4Norm (c • X) hsmul := by
      exact sd_schatten4Norm_congr_op hterm_eq (hterm4 i) hsmul
    have hproofeq : schatten4Norm (c • X) hsmul =
        schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) :=
      sd_schatten4Norm_congr_proof hsmul (sd_isSchatten4_smul X hcomp c)
    have hnorm2 : schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) =
        |c| * schatten4Norm X hcomp := sd_schatten4Norm_smul X hcomp c
    rw [hnorm1, hproofeq, hnorm2, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    calc schatten4Norm X hcomp
        ≤ schatten4Norm (D.Tfam ((i : ℝ) * t / d)) (hT4 _ hsi) *
            ‖D.Ufam ((i : ℝ) * t / d) 0‖ := by
          exact sd_schatten4Norm_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
            (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      _ ≤ C4 * M := by
          exact mul_le_mul (hT4b _ hsi) (hM _ hsi) (norm_nonneg _) hC4
  have hsum4 := sd_schatten4_finset_sum (Finset.range (N + 1)) term hterm4
  have hsum_eq : (∑ i ∈ Finset.range (N + 1), term i) =
      ∑ i ∈ Finset.range (N + 1),
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt := Finset.mem_range.mp hi
    dsimp only [term]
    rw [dif_pos hi_lt]
  let S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    ∑ i ∈ Finset.range (N + 1),
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
  have hS4 : IsSchatten4 S := by
    dsimp only [S]
    rw [← hsum_eq]
    exact hsum4.1
  have hSb : schatten4Norm S hS4 ≤ C4 * M * t := by
    have h1 : schatten4Norm S hS4 = schatten4Norm (∑ i ∈ Finset.range (N + 1), term i)
        hsum4.1 := sd_schatten4Norm_congr_op hsum_eq.symm hS4 hsum4.1
    rw [h1]
    calc schatten4Norm (∑ i ∈ Finset.range (N + 1), term i) hsum4.1
        ≤ ∑ i ∈ Finset.range (N + 1), schatten4Norm (term i) (hterm4 i) :=
          hsum4.2 hsum4.1
      _ ≤ ∑ i ∈ Finset.range (N + 1), c * (C4 * M) :=
          Finset.sum_le_sum hterm_bound
      _ = (N + 1 : ℝ) * (c * (C4 * M)) := by simp
      _ = C4 * M * t := by
          simp only [c, d]
          field_simp
  have hneg4 : IsSchatten4 (-S) := by
    have h := sd_isSchatten4_smul S hS4 (-1)
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have h4 : IsSchatten4 (-S) := by rw [← heq]; exact h
    exact h4
  have hnegb : schatten4Norm (-S) hneg4 ≤ C4 * M * t := by
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have hsmul := sd_isSchatten4_smul S hS4 (-1)
    have h1 : schatten4Norm (-S) hneg4 = schatten4Norm ((-1 : ℝ) • S) hsmul :=
      sd_schatten4Norm_congr_op heq.symm hneg4 hsmul
    rw [h1, sd_schatten4Norm_smul]
    have hcabs : |(-1 : ℝ)| = 1 := by norm_num
    rw [hcabs, one_mul]
    exact hSb
  have hRS_eq : sd_duhamelRiemann D t N = -S := by
    simp only [sd_duhamelRiemann, S, c, d]
  have hRS4 : IsSchatten4 (sd_duhamelRiemann D t N) := by
    rw [hRS_eq]; exact hneg4
  refine ⟨hRS4, ?_⟩
  have hnorm : schatten4Norm (sd_duhamelRiemann D t N) hRS4 = schatten4Norm (-S) hneg4 :=
    sd_schatten4Norm_congr_op hRS_eq hRS4 hneg4
  rw [hnorm]
  exact hnegb

/-- **Duhamel/Schatten-4 derivation of `hU4` and `hU4adj`** from a uniform
`S₄` bound `C4` for the generator `T_s` on the profile interval. -/
theorem sd_duhamel_isSchatten4
    (hbase : C2Profile α T f) (D : LinearisedPropagatorData α T f)
    (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4) :
    ∃ CU : ℝ, 0 ≤ CU ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
        ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
          schatten4Norm (D.Ufam t 0 - 1) h0 ≤ CU * t) ∧
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
        ∃ h0 : IsSchatten4 ((D.Ufam t 0 - 1)†),
          schatten4Norm ((D.Ufam t 0 - 1)†) h0 ≤ CU * t) := by
  classical
  obtain ⟨M, hM0, hM⟩ := sd_U_norm_bound hbase D
  have hU4 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
      ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
        schatten4Norm (D.Ufam t 0 - 1) h0 ≤ C4 * M * t := by
    intro t ht
    have htp : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
    have hpair : ∀ N : ℕ, ∃ h : IsSchatten4 (sd_duhamelRiemann D t N),
        schatten4Norm (sd_duhamelRiemann D t N) h ≤ C4 * M * t :=
      fun N => sd_duhamelRiemann_isSchatten4_bound hbase D hC4 hM0 hT4 hT4b hM ht N
    let hRS4 : ∀ N : ℕ, IsSchatten4 (sd_duhamelRiemann D t N) := fun N => (hpair N).choose
    have hRSb : ∀ N : ℕ, schatten4Norm (sd_duhamelRiemann D t N) (hRS4 N) ≤ C4 * M * t :=
      fun N => (hpair N).choose_spec
    have hconv : ∀ x : Lp ℝ 2 (vlasovMeasure f 0),
        Tendsto (fun N : ℕ => (sd_duhamelRiemann D t N) x) atTop
          (𝓝 ((D.Ufam t 0 - 1) x)) := by
      intro x
      have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
      have hTcont : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.Icc 0 t) :=
        D.T_continuous.mono (fun s hs =>
          ⟨hs.1, by linarith [hs.2, ht.2, hbase.hT]⟩)
      have hUcont : ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) :=
        sd_U_continuousOn_apply D htp x
      have hgcont : ContinuousOn
          (fun s : ℝ => D.Tfam s (D.Ufam s 0 x)) (Set.Icc 0 t) :=
        hTcont.clm_apply hUcont
      have hR := sd_tendsto_riemannSum_left ht.1 hgcont
      have hInt : ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x) =
          x - D.Ufam t 0 x := by
        have hin := D.propagator.integral_eq 0 h0mem t htp x
        calc ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)
            = x - (x - ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)) := by abel
          _ = x - D.Ufam t 0 x := by rw [← hin]
      have hneg : Tendsto (fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x)) atTop
          (𝓝 (- ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x))) :=
        hR.neg
      rw [hInt] at hneg
      have hlim_eq : -(x - D.Ufam t 0 x) = (D.Ufam t 0 - 1) x := by
        change -(x - D.Ufam t 0 x) = D.Ufam t 0 x - x
        abel
      rw [hlim_eq] at hneg
      have hfun : (fun N : ℕ => (sd_duhamelRiemann D t N) x) =
          fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x) := by
        funext N
        simp [sd_duhamelRiemann]
      rw [hfun]
      exact hneg
    obtain ⟨hlim, hlimb⟩ := sd_isSchatten4_of_tendsto_strong_seq
      (Z := fun N => sd_duhamelRiemann D t N) (Zlim := D.Ufam t 0 - 1)
      (C := C4 * M * t)
      (mul_nonneg (mul_nonneg hC4 hM0) ht.1) hRS4 hRSb hconv
    exact ⟨hlim, by simpa [mul_assoc] using hlimb⟩
  refine ⟨C4 * M, mul_nonneg hC4 hM0, hU4, ?_⟩
  intro t ht
  obtain ⟨h0, h0b⟩ := hU4 t ht
  let h0adj : IsSchatten4 ((D.Ufam t 0 - 1)†) := sd_isSchatten4_adjoint _ h0
  refine ⟨h0adj, ?_⟩
  have hnorm : schatten4Norm ((D.Ufam t 0 - 1)†) h0adj =
      schatten4Norm (D.Ufam t 0 - 1) h0 :=
    sd_schatten4Norm_adjoint_eq (D.Ufam t 0 - 1) h0
  rw [hnorm]
  exact h0b

end DuhamelSchatten4

end RieszChaos.ProofsB
