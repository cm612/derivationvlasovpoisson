module

public import RieszChaos.ProofsB.SchattenReduction
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Adjoint invariance of the Schatten-4 class

For the repository's `IsSchatten4 A := IsHilbertSchmidt (A† ∘L A)`, this file
proves that `IsSchatten4 A` implies `IsSchatten4 A†` and that
`schatten4Norm A† = schatten4Norm A`, together with the intermediate
finite-rank monotonicity lemma for Hilbert--Schmidt norms of positive
operators.

The main application is `schattenInputs_of_hT4_hU4`, which removes the
independent `hU4adj` field of `RieszChaos.ProofsB.SchattenInputs`: once `hU4`
is known, the adjoint `S₄` membership and norm bound follow automatically.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProduct InnerProductSpace
open RieszChaos
namespace RieszChaos.ProofsB
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma finite_sum_apply' {κ : Type*} (s : Finset κ) (f : κ → E →L[ℝ] E) (x : E) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (f a) x + (∑ k ∈ s, f k) x = (f a) x + ∑ k ∈ s, f k x
      rw [ih]

lemma rankOne_self_adjoint (x : E) :
    (InnerProductSpace.rankOne ℝ x x)† = InnerProductSpace.rankOne ℝ x x := by
  rw [InnerProductSpace.adjoint_rankOne]

lemma adjoint_add' (A B : E →L[ℝ] E) : (A + B)† = A† + B† := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, star_add]

lemma finite_sum_rankOne_adjoint {κ : Type*} (s : Finset κ) (u : κ → E) :
    (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k))† =
      ∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rw [adjoint_add', ih, rankOne_self_adjoint]

lemma finite_sum_rankOne_nonneg {κ : Type*} (s : Finset κ) (u : κ → E) :
    0 ≤ ∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  constructor
  · exact (ContinuousLinearMap.isSelfAdjoint_iff'.2 (finite_sum_rankOne_adjoint s u)).isSymmetric
  · intro x
    rw [finite_sum_apply', sum_inner]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left]
    apply Finset.sum_nonneg
    intro k hk
    exact mul_self_nonneg _

lemma rankOne_eq_zero_of_orthogonal {W : Submodule ℝ E} {u y : E}
    (hu : u ∈ W) (hy : y ∈ Wᗮ) :
    InnerProductSpace.rankOne ℝ u u y = 0 := by
  rw [InnerProductSpace.rankOne_apply]
  have hinner : ⟪u, y⟫_ℝ = 0 := by
    have := (Submodule.mem_orthogonal W y).mp hy u hu
    simpa using this
  rw [hinner]
  simp

lemma finite_sum_rankOne_eq_zero_of_orthogonal {κ : Type*} (s : Finset κ) (u : κ → E)
    {W : Submodule ℝ E} (hu : ∀ k ∈ s, u k ∈ W) {y : E} (hy : y ∈ Wᗮ) :
    (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k)) y = 0 := by
  classical
  rw [finite_sum_apply']
  apply Finset.sum_eq_zero
  intro k hk
  exact rankOne_eq_zero_of_orthogonal (hu k hk) hy

lemma finite_sum_rankOne_apply_eq_sum_inner {κ : Type*} (s : Finset κ) (u : κ → E) (x : E) :
    (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k)) x =
      ∑ k ∈ s, (⟪u k, x⟫_ℝ) • u k := by
  rw [finite_sum_apply']
  apply Finset.sum_congr rfl
  intro k hk
  rw [InnerProductSpace.rankOne_apply]

-- main finite-dimensional decomposition lemma
lemma exists_orthonormal_eigenbasis_finset_rankOne {κ : Type*} [Fintype κ] (u : κ → E) :
    ∃ (n : ℕ) (v : Fin n → E) (lam : Fin n → ℝ),
      Orthonormal ℝ v ∧ (∀ i, 0 ≤ lam i) ∧
      (∀ i, (∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)) (v i) = lam i • v i) ∧
      (∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)) =
        ∑ i, lam i • InnerProductSpace.rankOne ℝ (v i) (v i) := by
  classical
  let B : E →L[ℝ] E := ∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hWfin : FiniteDimensional ℝ W := by
    apply FiniteDimensional.span_of_finite ℝ
    exact Set.finite_range u
  haveI : CompleteSpace W := FiniteDimensional.completeSpace (𝕜 := ℝ) (E := W)
  have hWmem : ∀ x : E, B x ∈ W := by
    intro x
    have hx : B x = ∑ k : κ, (⟪u k, x⟫_ℝ) • u k := by
      simp only [B]
      exact finite_sum_rankOne_apply_eq_sum_inner Finset.univ u x
    rw [hx]
    exact Submodule.sum_mem _ (fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  let BtoW : E →L[ℝ] W := B.codRestrict W hWmem
  let BW : W →L[ℝ] W := BtoW.comp W.subtypeL
  have hBW_apply : ∀ x : W, (BW x : E) = B (x : E) := by
    intro x; rfl
  have hBW_symm : (BW : W →ₗ[ℝ] W).IsSymmetric := by
    intro x y
    have hx : (BW x : E) = B (x : E) := hBW_apply x
    change ⟪(BW x : E), (y : E)⟫_ℝ = ⟪(x : E), (BW y : E)⟫_ℝ
    rw [hx, hBW_apply y]
    have hBadj : B† = B := finite_sum_rankOne_adjoint Finset.univ u
    have hstep : ∀ a b : E, ⟪B a, b⟫_ℝ = ⟪a, B b⟫_ℝ := by
      intro a b
      have h := ContinuousLinearMap.adjoint_inner_right B a b
      rw [hBadj] at h
      exact h.symm
    exact hstep _ _
  have hWpos : (BW : W →ₗ[ℝ] W).IsPositive := by
    refine ⟨hBW_symm, ?_⟩
    intro x
    change 0 ≤ ⟪BW x, x⟫_ℝ
    change 0 ≤ ⟪(BW x : E), (x : E)⟫_ℝ
    rw [hBW_apply]
    have hBnonneg : 0 ≤ B := finite_sum_rankOne_nonneg Finset.univ u
    have hBpos : B.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive).mp hBnonneg
    have h := hBpos.inner_nonneg_right (x : E)
    rwa [real_inner_comm] at h
  set n : ℕ := Module.finrank ℝ W with hn_def
  let hnoun : Module.finrank ℝ W = n := rfl
  let e : OrthonormalBasis (Fin n) ℝ W := hBW_symm.eigenvectorBasis hnoun
  let lam : Fin n → ℝ := hBW_symm.eigenvalues hnoun
  let v : Fin n → E := fun i => (e i : E)
  have hv_ortho : Orthonormal ℝ v := by
    constructor
    · intro i
      change ‖(e i : E)‖ = 1
      exact e.orthonormal.1 i
    · intro i j hij
      change ⟪(e i : E), (e j : E)⟫_ℝ = 0
      exact e.orthonormal.2 hij
  have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i => hWpos.nonneg_eigenvalues hnoun i
  have hBv : ∀ i, B (v i) = lam i • v i := by
    intro i
    have hlin := hBW_symm.apply_eigenvectorBasis hnoun i
    have hcoe := congrArg (fun y : W => (y : E)) hlin
    calc B (v i) = (BW (e i) : E) := (hBW_apply (e i)).symm
      _ = ((lam i • e i : W) : E) := hcoe
      _ = lam i • v i := by simp [v]
  refine ⟨n, v, lam, hv_ortho, hlam_nonneg, hBv, ?_⟩
  change B = ∑ i, lam i • InnerProductSpace.rankOne ℝ (v i) (v i)
  -- operator equality
  have hBzero : ∀ y ∈ Wᗮ, B y = 0 := by
    intro y hy
    have hmemW : ∀ k : κ, u k ∈ W := fun k => Submodule.subset_span (Set.mem_range_self k)
    simp only [B]
    exact finite_sum_rankOne_eq_zero_of_orthogonal Finset.univ u
      (fun k hk => hmemW k) hy
  have hBfact : B = B ∘L W.starProjection := by
    ext x
    have hx : x = W.starProjection x + (x - W.starProjection x) := by abel
    conv_lhs => rw [hx]
    rw [map_add, ContinuousLinearMap.comp_apply]
    have hzero : B (x - W.starProjection x) = 0 :=
      hBzero (x - W.starProjection x) (W.sub_starProjection_mem_orthogonal x)
    rw [hzero, add_zero]
  rw [hBfact]
  -- replace starProjection by sum rankOne over eigenbasis
  have hproj : W.starProjection = ∑ i : Fin n, InnerProductSpace.rankOne ℝ (v i) (v i) := by
    have h := OrthonormalBasis.starProjection_eq_sum_rankOne e
    -- h : W.starProjection = ∑ i, rankOne (e i) (e i) with coercions
    simpa [v] using h
  rw [hproj]
  -- Need expand comp over sum
  have hcomp : B ∘L (∑ i : Fin n, InnerProductSpace.rankOne ℝ (v i) (v i)) =
      ∑ i : Fin n, B ∘L InnerProductSpace.rankOne ℝ (v i) (v i) := by
    simpa using (ContinuousLinearMap.comp_finsetSum B
      (fun i : Fin n => InnerProductSpace.rankOne ℝ (v i) (v i)))
  rw [hcomp]
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp_i : B ∘L InnerProductSpace.rankOne ℝ (v i) (v i) =
      lam i • InnerProductSpace.rankOne ℝ (v i) (v i) := by
    ext x
    change B ((⟪v i, x⟫_ℝ) • v i) = lam i • ((⟪v i, x⟫_ℝ) • v i)
    rw [map_smul, hBv i, smul_smul, smul_smul, mul_comm]
  rw [hcomp_i]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isHilbertSchmidt_finset_rankOne {κ : Type*} (s : Finset κ) (u : κ → E) :
    IsHilbertSchmidt (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k)) := by
  classical
  have h := isHilbertSchmidt_finset_sum s
    (fun k => InnerProductSpace.rankOne ℝ (u k) (u k))
    (fun k hk => isHilbertSchmidt_rankOne (u k) (u k))
  simpa using h

lemma hsNorm_finset_rankOne_sq {κ : Type*} (s : Finset κ) (u : κ → E)
    (hB : IsHilbertSchmidt (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k))) :
    hsNorm (∑ k ∈ s, InnerProductSpace.rankOne ℝ (u k) (u k)) hB ^ 2 =
      ∑ j ∈ s, ∑ m ∈ s, (⟪u j, u m⟫_ℝ) ^ 2 := by
  classical
  obtain ⟨ι0, b0, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  rw [← hsInner_self_eq b0 hB]
  let f : κ → E →L[ℝ] E := fun k => InnerProductSpace.rankOne ℝ (u k) (u k)
  have hf : ∀ k ∈ s, IsHilbertSchmidt (f k) :=
    fun k hk => isHilbertSchmidt_rankOne (u k) (u k)
  change hsInner b0 (∑ k ∈ s, f k) (∑ k ∈ s, f k) = _
  rw [hsInner_finset_sum_left b0 s f hB hf]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hsInner_finset_sum_right b0 s f (hf j hj) hf]
  apply Finset.sum_congr rfl
  intro m hm
  exact hsInner_rankOne_self b0 (u j) (u m)

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma hsNorm_finset_rankOne_le {κ : Type*} [Fintype κ] (u : κ → E)
    {C : E →L[ℝ] E} (hC : IsHilbertSchmidt C)
    (hBC : (∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)) ≤ C) :
    ∀ hB : IsHilbertSchmidt (∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)),
      hsNorm (∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)) hB ≤ hsNorm C hC := by
  classical
  intro hB
  let B : E →L[ℝ] E := ∑ k : κ, InnerProductSpace.rankOne ℝ (u k) (u k)
  change hsNorm B hB ≤ hsNorm C hC
  change B ≤ C at hBC
  obtain ⟨n, v, lam, hv, hlam, hBv, hBeq⟩ :=
    exists_orthonormal_eigenbasis_finset_rankOne u
  have hBeq' : B = ∑ i : Fin n, lam i • InnerProductSpace.rankOne ℝ (v i) (v i) := by
    simpa [B] using hBeq
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have h0 : ⟪v i, v j⟫_ℝ = 0 := hv.2 hne
    rw [hij, real_inner_self_eq_norm_sq, hv.1 j] at h0
    norm_num at h0
  have hvsub : Orthonormal ℝ (Subtype.val : Set.range v → E) := by
    rw [orthonormal_iff_ite]
    intro a c
    rcases a with ⟨x, i, rfl⟩
    rcases c with ⟨y, j, rfl⟩
    have hsubeq : (⟨v i, ⟨i, rfl⟩⟩ : Set.range v) = ⟨v j, ⟨j, rfl⟩⟩ ↔ i = j := by
      constructor
      · intro hh; exact hv_inj (congrArg Subtype.val hh)
      · intro hh; subst hh; rfl
    simp only [Subtype.val, hsubeq]
    exact (orthonormal_iff_ite.mp hv) i j
  obtain ⟨w, b, hsub, hb⟩ := hvsub.exists_hilbertBasis_extension
  let idx : Fin n → w := fun i => ⟨v i, hsub ⟨i, rfl⟩⟩
  have hb_idx : ∀ i, b (idx i) = v i := by
    intro i
    rw [hb]
  have hidx_inj : Function.Injective idx := by
    intro i j h
    apply hv_inj
    have := congrArg Subtype.val h
    simpa [idx] using this
  let F : Finset w := Finset.univ.image idx
  have hlam_le : ∀ i, lam i ≤ ⟪v i, C (v i)⟫_ℝ := by
    intro i
    have hCminus : (C - B).IsPositive := (ContinuousLinearMap.le_def).mp hBC
    have hnonneg := hCminus.inner_nonneg_right (v i)
    have hdiff : (C - B) (v i) = C (v i) - B (v i) := rfl
    rw [hdiff, inner_sub_right] at hnonneg
    have hBinner : ⟪v i, B (v i)⟫_ℝ = lam i := by
      have hBvi : B (v i) = lam i • v i := by simpa [B] using hBv i
      rw [hBvi, inner_smul_right, real_inner_self_eq_norm_sq, hv.1 i]
      ring
    linarith
  have hlam_le_norm : ∀ i, lam i ^ 2 ≤ ‖C (v i)‖ ^ 2 := by
    intro i
    have h1 := hlam_le i
    have h2 : 0 ≤ ⟪v i, C (v i)⟫_ℝ := le_trans (hlam i) h1
    have hcs := norm_inner_le_norm (𝕜 := ℝ) (v i) (C (v i))
    calc lam i ^ 2 ≤ (⟪v i, C (v i)⟫_ℝ) ^ 2 := pow_le_pow_left₀ (hlam i) h1 2
      _ = ‖⟪v i, C (v i)⟫_ℝ‖ ^ 2 := by rw [Real.norm_eq_abs, abs_of_nonneg h2]
      _ ≤ (‖v i‖ * ‖C (v i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖C (v i)‖ ^ 2 := by rw [hv.1 i]; ring
  have hsum_lam_le : ∑ i, lam i ^ 2 ≤ ∑ i, ‖C (v i)‖ ^ 2 :=
    Finset.sum_le_sum (fun i _ => hlam_le_norm i)
  have hC_sum : ∑ i, ‖C (v i)‖ ^ 2 ≤ hsNorm C hC ^ 2 := by
    have hsum_b : Summable (fun j : w => ‖C (b j)‖ ^ 2) :=
      ps_IsHilbertSchmidt_summable_along hC b
    have hle_tsum : ∑ j ∈ F, ‖C (b j)‖ ^ 2 ≤ ∑' j : w, ‖C (b j)‖ ^ 2 :=
      Summable.sum_le_tsum F (fun j _ => sq_nonneg _) hsum_b
    have hinj : Set.InjOn idx (↑(Finset.univ : Finset (Fin n))) :=
      fun i _ j _ h => hidx_inj h
    have hF_sum : ∑ j ∈ F, ‖C (b j)‖ ^ 2 = ∑ i, ‖C (v i)‖ ^ 2 := by
      change ∑ j ∈ Finset.univ.image idx, ‖C (b j)‖ ^ 2 = _
      rw [Finset.sum_image (f := fun j : w => ‖C (b j)‖ ^ 2) hinj]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hb_idx i]
    rw [← hF_sum]
    exact hle_tsum.trans (le_of_eq (hsNorm_sq_eq_tsum_basis b hC).symm)
  have hB_sum : hsNorm B hB ^ 2 = ∑ i, lam i ^ 2 := by
    have hb_sum : Summable (fun j : w => ‖B (b j)‖ ^ 2) :=
      ps_IsHilbertSchmidt_summable_along hB b
    have hzero_out : ∀ j : w, j ∉ F → B (b j) = 0 := by
      intro j hjnot
      have hbj_notmem : b j ∉ Set.range v := by
        intro hmem
        rcases hmem with ⟨i, hi⟩
        have hbmem : b j = v i := hi.symm
        have hji : j = idx i := by
          apply Subtype.ext
          rw [show (idx i).1 = v i from rfl]
          rw [hb] at hbmem
          exact hbmem
        exact hjnot (by rw [hji]; exact Finset.mem_image_of_mem idx (Finset.mem_univ i))
      have horth : ∀ i : Fin n, ⟪v i, b j⟫_ℝ = 0 := by
        intro i
        have hne : j ≠ idx i := by
          intro hji
          apply hbj_notmem
          refine ⟨i, ?_⟩
          rw [← hb_idx i, hji]
        have h0 : ⟪b j, b (idx i)⟫_ℝ = 0 := b.orthonormal.2 hne
        rw [hb_idx i] at h0
        simpa [real_inner_comm] using h0
      rw [hBeq']
      rw [finite_sum_apply' Finset.univ
        (fun i => lam i • InnerProductSpace.rankOne ℝ (v i) (v i)) (b j)]
      apply Finset.sum_eq_zero
      intro i hi
      change lam i • (InnerProductSpace.rankOne ℝ (v i) (v i) (b j)) = 0
      rw [InnerProductSpace.rankOne_apply, horth i, zero_smul, smul_zero]
    have htsum_eq : ∑' j : w, ‖B (b j)‖ ^ 2 = ∑ j ∈ F, ‖B (b j)‖ ^ 2 := by
      apply tsum_eq_sum
      intro j hj
      rw [hzero_out j hj, norm_zero]
      norm_num
    rw [hsNorm_sq_eq_tsum_basis b hB, htsum_eq]
    have hinj : Set.InjOn idx (↑(Finset.univ : Finset (Fin n))) :=
      fun i _ j _ h => hidx_inj h
    have hF_sum : ∑ j ∈ F, ‖B (b j)‖ ^ 2 = ∑ i, ‖B (v i)‖ ^ 2 := by
      change ∑ j ∈ Finset.univ.image idx, ‖B (b j)‖ ^ 2 = _
      rw [Finset.sum_image (f := fun j : w => ‖B (b j)‖ ^ 2) hinj]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hb_idx i]
    rw [hF_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hBvi : B (v i) = lam i • v i := by simpa [B] using hBv i
    rw [hBvi, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam i), hv.1 i, mul_one, sq]
  have hsq : hsNorm B hB ^ 2 ≤ hsNorm C hC ^ 2 := by
    rw [hB_sum]
    exact hsum_lam_le.trans hC_sum
  nlinarith [hsNorm_nonneg B hB, hsNorm_nonneg C hC]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma sum_subtype_finset {w : Type*} [DecidableEq w] (F : Finset w)
    (H : {j // j ∈ F} → ℝ) :
    (∑ j : {j // j ∈ F}, H j) = ∑ j ∈ F, if h : j ∈ F then H ⟨j, h⟩ else 0 := by
  classical
  rw [Finset.univ_eq_attach]
  rw [← Finset.sum_attach F (fun j => if h : j ∈ F then H ⟨j, h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro x hx
  simp [x.2]

lemma isHilbertSchmidt_comp_adjoint_of_comp_self (A : E →L[ℝ] E)
    (hA : IsHilbertSchmidt (A† ∘L A)) :
    ∃ hS : IsHilbertSchmidt (A ∘L A†),
      hsNorm (A ∘L A†) hS ≤ hsNorm (A† ∘L A) hA := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  let C : E →L[ℝ] E := A† ∘L A
  have hC : IsHilbertSchmidt C := hA
  let g : w × w → ℝ := fun p => (⟪(A†) (b p.1), (A†) (b p.2)⟫_ℝ) ^ 2
  have hCadj : C† = C := by
    simp [C, ContinuousLinearMap.adjoint_comp]
  have hrect : ∀ F : Finset w,
      ∑ j ∈ F, ∑ m ∈ F, g (j, m) ≤ hsNorm C hC ^ 2 := by
    intro F
    let u : {j // j ∈ F} → E := fun j => (A†) (b j.1)
    let BF : E →L[ℝ] E := ∑ j : {j // j ∈ F}, InnerProductSpace.rankOne ℝ (u j) (u j)
    have hBF_HS : IsHilbertSchmidt BF := by
      have h := isHilbertSchmidt_finset_rankOne Finset.univ u
      simpa [BF] using h
    have hBFadj : BF† = BF := by
      have h := finite_sum_rankOne_adjoint Finset.univ u
      simpa [BF] using h
    have hBC : BF ≤ C := by
      rw [ContinuousLinearMap.le_def]
      rw [ContinuousLinearMap.isPositive_iff]
      constructor
      · have hsubadj : (C - BF)† = C - BF := by
          rw [← ContinuousLinearMap.star_eq_adjoint, star_sub,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
            hCadj, hBFadj]
        exact (ContinuousLinearMap.isSelfAdjoint_iff'.2 hsubadj).isSymmetric
      · intro x
        rw [real_inner_comm]
        have hsubapp : (C - BF) x = C x - BF x := rfl
        rw [hsubapp, inner_sub_right]
        suffices h : ⟪x, BF x⟫_ℝ ≤ ⟪x, C x⟫_ℝ by linarith
        have hCinner : ⟪x, C x⟫_ℝ = ‖A x‖ ^ 2 := by
          have h := ContinuousLinearMap.adjoint_inner_right A x (A x)
          change ⟪x, (A†) (A x)⟫_ℝ = ‖A x‖ ^ 2
          rw [h, real_inner_self_eq_norm_sq]
        have hBFinner : ⟪x, BF x⟫_ℝ =
            ∑ j : {j // j ∈ F}, (⟪(A†) (b j.1), x⟫_ℝ) ^ 2 := by
          simp only [BF]
          rw [finite_sum_apply', inner_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [InnerProductSpace.rankOne_apply, inner_smul_right]
          have hc : ⟪x, u j⟫_ℝ = ⟪u j, x⟫_ℝ := (real_inner_comm x (u j)).symm
          rw [hc]
          ring
        rw [hBFinner, hCinner]
        have hsum_mem : Summable fun j : w => (⟪(A†) (b j), x⟫_ℝ) ^ 2 := by
          have h1 : Summable fun j : w => ‖⟪b j, A x⟫_ℝ‖ ^ 2 :=
            b.summable_norm_inner_sq (A x)
          convert h1 using 2 with j
          rw [ContinuousLinearMap.adjoint_inner_left A x (b j), Real.norm_eq_abs, sq_abs]
        have hsum_sub : (∑ j : {j // j ∈ F}, (⟪(A†) (b j.1), x⟫_ℝ) ^ 2) =
            ∑ j ∈ F, (⟪(A†) (b j), x⟫_ℝ) ^ 2 := by
          rw [Finset.sum_subtype F (fun x => Iff.rfl)
            (fun j : w => (⟪(A†) (b j), x⟫_ℝ) ^ 2)]
        rw [hsum_sub]
        calc ∑ j ∈ F, (⟪(A†) (b j), x⟫_ℝ) ^ 2
            ≤ ∑' j : w, (⟪(A†) (b j), x⟫_ℝ) ^ 2 :=
              Summable.sum_le_tsum F (fun j _ => sq_nonneg _) hsum_mem
          _ = ‖A x‖ ^ 2 := by
              calc ∑' j : w, (⟪(A†) (b j), x⟫_ℝ) ^ 2
                  = ∑' j : w, ‖⟪b j, A x⟫_ℝ‖ ^ 2 := by
                    apply tsum_congr
                    intro j
                    rw [ContinuousLinearMap.adjoint_inner_left A x (b j),
                      Real.norm_eq_abs, sq_abs]
                _ = ‖A x‖ ^ 2 := b.tsum_norm_inner_sq (A x)
    have hBle := hsNorm_finset_rankOne_le u hC hBC hBF_HS
    have hsqBF : hsNorm BF hBF_HS ^ 2 = ∑ j ∈ F, ∑ m ∈ F, g (j, m) := by
      have hsq := hsNorm_finset_rankOne_sq Finset.univ u hBF_HS
      -- hsq over subtype sums via Finset.univ
      have hinner_eq : hsNorm BF hBF_HS ^ 2 =
          ∑ j : {j // j ∈ F}, ∑ m : {m // m ∈ F}, (⟪u j, u m⟫_ℝ) ^ 2 := by
        simpa [BF] using hsq
      have hconv : (∑ j : {j // j ∈ F}, ∑ m : {m // m ∈ F}, (⟪u j, u m⟫_ℝ) ^ 2)
          = ∑ j ∈ F, ∑ m ∈ F, g (j, m) := by
        rw [sum_subtype_finset F
          (fun j : {j // j ∈ F} => ∑ m : {m // m ∈ F}, (⟪u j, u m⟫_ℝ) ^ 2)]
        apply Finset.sum_congr rfl
        intro j hj
        rw [dif_pos hj]
        rw [sum_subtype_finset F
          (fun m : {m // m ∈ F} => (⟪u ⟨j, hj⟩, u m⟫_ℝ) ^ 2)]
        apply Finset.sum_congr rfl
        intro m hm
        rw [dif_pos hm]
      exact hinner_eq.trans hconv
    have hsqle : hsNorm BF hBF_HS ^ 2 ≤ hsNorm C hC ^ 2 := by
      have h1 : hsNorm BF hBF_HS ≤ hsNorm C hC := hBle
      exact pow_le_pow_left₀ (hsNorm_nonneg BF hBF_HS) h1 2
    rw [← hsqBF]
    exact hsqle
  have hbound_finset : ∀ P : Finset (w × w), ∑ p ∈ P, g p ≤ hsNorm C hC ^ 2 := by
    intro P
    let F : Finset w := (P.image Prod.fst) ∪ (P.image Prod.snd)
    have hPsub : P ⊆ F ×ˢ F := by
      intro p hp
      have h1 : p.1 ∈ F :=
        Finset.mem_union_left (Finset.image Prod.snd P) (Finset.mem_image_of_mem Prod.fst hp)
      have h2 : p.2 ∈ F :=
        Finset.mem_union_right (Finset.image Prod.fst P) (Finset.mem_image_of_mem Prod.snd hp)
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    have hle1 : ∑ p ∈ P, g p ≤ ∑ p ∈ F ×ˢ F, g p :=
      Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun p hp hpn => sq_nonneg _)
    have hle2 : ∑ p ∈ F ×ˢ F, g p = ∑ j ∈ F, ∑ m ∈ F, g (j, m) := by
      rw [Finset.sum_product]
    exact hle1.trans (hle2.le.trans (hrect F))
  have hg_sum : Summable g :=
    summable_of_sum_le (f := g) (fun p => sq_nonneg _) hbound_finset
  have hg_tsum_le : ∑' p : w × w, g p ≤ hsNorm C hC ^ 2 :=
    Real.tsum_le_of_sum_le (f := g) (fun p => sq_nonneg _) hbound_finset
  have hslice : ∀ j : w, ∑' m : w, g (j, m) = ‖(A ∘L A†) (b j)‖ ^ 2 := by
    intro j
    have hsum_m : Summable fun m : w => g (j, m) :=
      ((summable_prod_of_nonneg (f := g) (fun p => sq_nonneg _)).mp hg_sum).1 j
    calc ∑' m : w, g (j, m)
        = ∑' m : w, ‖⟪b m, (A ∘L A†) (b j)⟫_ℝ‖ ^ 2 := by
          apply tsum_congr
          intro m
          rw [show g (j, m) = (⟪(A†) (b m), (A†) (b j)⟫_ℝ) ^ 2 from by
            simp [g, real_inner_comm]]
          rw [show ⟪(A†) (b m), (A†) (b j)⟫_ℝ = ⟪b m, A ((A†) (b j))⟫_ℝ from
            ContinuousLinearMap.adjoint_inner_left A ((A†) (b j)) (b m)]
          rw [Real.norm_eq_abs, sq_abs]
          rfl
      _ = ‖(A ∘L A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A ∘L A†) (b j))
  have hSsum : Summable fun j : w => ‖(A ∘L A†) (b j)‖ ^ 2 := by
    have hs2 : Summable fun j : w => ∑' m : w, g (j, m) :=
      ((summable_prod_of_nonneg (f := g) (fun p => sq_nonneg _)).mp hg_sum).2
    exact hs2.congr (fun j => hslice j)
  let hS : IsHilbertSchmidt (A ∘L A†) := ⟨w, b, hSsum⟩
  refine ⟨hS, ?_⟩
  have hnormS_sq : hsNorm (A ∘L A†) hS ^ 2 =
      ∑' j : w, ‖(A ∘L A†) (b j)‖ ^ 2 := hsNorm_sq_eq_tsum_basis b hS
  have heq_tsum : ∑' j : w, ‖(A ∘L A†) (b j)‖ ^ 2 = ∑' p : w × w, g p := by
    calc ∑' j : w, ‖(A ∘L A†) (b j)‖ ^ 2
        = ∑' j : w, ∑' m : w, g (j, m) := by
          apply tsum_congr
          intro j
          exact (hslice j).symm
      _ = ∑' p : w × w, g p := hg_sum.tsum_prod.symm
  have hsq_le : hsNorm (A ∘L A†) hS ^ 2 ≤ hsNorm C hC ^ 2 := by
    rw [hnormS_sq, heq_tsum]
    exact hg_tsum_le
  have hCeq : hsNorm C hC = hsNorm (A† ∘L A) hA := rfl
  rw [hCeq]
  nlinarith [hsNorm_nonneg (A ∘L A†) hS, hsNorm_nonneg (A† ∘L A) hA]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma hsNorm_comp_self_eq_comp_adjoint (A : E →L[ℝ] E)
    (hA : IsHilbertSchmidt (A† ∘L A))
    (hS : IsHilbertSchmidt (A ∘L A†)) :
    hsNorm (A ∘L A†) hS = hsNorm (A† ∘L A) hA := by
  obtain ⟨hS1, hle1⟩ := isHilbertSchmidt_comp_adjoint_of_comp_self A hA
  have hle1' : hsNorm (A ∘L A†) hS ≤ hsNorm (A† ∘L A) hA := by
    rw [hsNorm_congr_proof hS hS1]
    exact hle1
  have hAadj : IsHilbertSchmidt ((A†)† ∘L A†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact hS
  obtain ⟨hS2, hle2⟩ := isHilbertSchmidt_comp_adjoint_of_comp_self (A†) hAadj
  have hop1 : (A† ∘L A) = ((A†) ∘L (A†)†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  let hS2' : IsHilbertSchmidt (A† ∘L A) := hop1.symm ▸ hS2
  have h2a : hsNorm (A† ∘L A) hS2' = hsNorm ((A†) ∘L (A†)†) hS2 :=
    hsNorm_congr_op hop1 hS2' hS2
  have hop2 : ((A†)† ∘L A†) = (A ∘L A†) := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  have h2b : hsNorm ((A†)† ∘L A†) hAadj = hsNorm (A ∘L A†) hS :=
    hsNorm_congr_op hop2 hAadj hS
  have h2c : hsNorm (A† ∘L A) hS2' = hsNorm (A† ∘L A) hA :=
    hsNorm_congr_proof hS2' hA
  have hle2' : hsNorm (A† ∘L A) hA ≤ hsNorm (A ∘L A†) hS := by
    calc hsNorm (A† ∘L A) hA = hsNorm (A† ∘L A) hS2' := h2c.symm
      _ = hsNorm ((A†) ∘L (A†)†) hS2 := h2a
      _ ≤ hsNorm ((A†)† ∘L A†) hAadj := hle2
      _ = hsNorm (A ∘L A†) hS := h2b
  exact le_antisymm hle1' hle2'

theorem isSchatten4_adjoint (A : E →L[ℝ] E) (hA : IsSchatten4 A) : IsSchatten4 (A†) := by
  unfold IsSchatten4
  rw [show (A†)† = A from ContinuousLinearMap.adjoint_adjoint A]
  exact (isHilbertSchmidt_comp_adjoint_of_comp_self A hA).choose

theorem schatten4Norm_adjoint (A : E →L[ℝ] E) (hA : IsSchatten4 A) :
    schatten4Norm (A†) (isSchatten4_adjoint A hA) = schatten4Norm A hA := by
  have hnorm : hsNorm ((A†)† ∘L A†) (isSchatten4_adjoint A hA) =
      hsNorm (A† ∘L A) hA := by
    let hop : (A†)† ∘L A† = A ∘L A† := by
      rw [ContinuousLinearMap.adjoint_adjoint]
    have hA1 : IsHilbertSchmidt ((A†)† ∘L A†) := isSchatten4_adjoint A hA
    have hA2 : IsHilbertSchmidt (A ∘L A†) := hop ▸ hA1
    calc hsNorm ((A†)† ∘L A†) hA1
        = hsNorm (A ∘L A†) hA2 := hsNorm_congr_op hop hA1 hA2
      _ = hsNorm (A† ∘L A) hA := hsNorm_comp_self_eq_comp_adjoint A hA hA2
  unfold schatten4Norm
  rw [hnorm]


variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- `SchattenInputs` can be built from the generator bound `hT4` and the
propagator-defect bound `hU4` alone: the adjoint `S₄` membership and bound
`hU4adj` are derived from `isSchatten4_adjoint` and `schatten4Norm_adjoint`. -/
def schattenInputs_of_hT4_hU4 {D : LinearisedPropagatorData α T f}
    {C4 CU : ℝ} (hC4 : 0 ≤ C4) (hCU : 0 ≤ CU)
    (hT4 : ∀ s ∈ profileTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4_bound : ∀ s (hs : s ∈ profileTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4)
    (hU4 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T), IsSchatten4 (D.Ufam t 0 - 1))
    (hU4_bound : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T),
      schatten4Norm (D.Ufam t 0 - 1) (hU4 t ht) ≤ CU * t) :
    SchattenInputs D := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  refine ⟨C4, hC4, hT4, hT4_bound, CU, hCU, hU4, hU4_bound, ?_, ?_⟩
  · intro t ht
    exact isSchatten4_adjoint (D.Ufam t 0 - 1) (hU4 t ht)
  · intro t ht
    rw [schatten4Norm_adjoint (D.Ufam t 0 - 1) (hU4 t ht)]
    exact hU4_bound t ht

end RieszChaos.ProofsB
