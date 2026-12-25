module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.Setting.C2Linearised
public import RieszChaos.Main.CentredSigma

/-!
# Reduction between the two covariance-defect Hilbert--Schmidt nodes

Candidate production file under `RieszChaos/ProofsB/`, namespace
`RieszChaos.ProofsB`.

It proves that, under the hypotheses of `theo:main`,
`IsHilbertSchmidt (A_t D.Ufam t)` and
`IsHilbertSchmidt (centredSigmaOperator D t ht - 1)` are equivalent,
and that both follow from the single remaining estimate
`IsHilbertSchmidt (D.Ufam t 0 - 1)`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section HSClosure

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma ps_summable_adjoint_of_summable {ι : Type*} (b : HilbertBasis ι ℝ E)
    (A : E →L[ℝ] E) (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i => ‖(A†) (b i)‖ ^ 2 := by
  let f : ι × ι → ℝ := fun p => ‖⟪b p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    exact b.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    have hfun : (fun i => ∑' j, f (i, j)) = fun i => ‖A (b i)‖ ^ 2 := by
      funext i
      exact b.tsum_norm_inner_sq (A (b i))
    rw [hfun]
    exact hA
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun p => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [ContinuousLinearMap.adjoint_inner_right A (b i) (b j), real_inner_comm]
      _ = ‖(A†) (b j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b j))
  have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b j)‖ ^ 2 := funext h_eq
  rwa [hfun] at hf_swap

lemma ps_summable_along_of_summable {ι ι' : Type*} (b : HilbertBasis ι ℝ E)
    (b' : HilbertBasis ι' ℝ E) (A : E →L[ℝ] E)
    (hA : Summable fun i => ‖A (b i)‖ ^ 2) :
    Summable fun i : ι' => ‖A (b' i)‖ ^ 2 := by
  let f : ι × ι' → ℝ := fun p => ‖⟪b' p.2, A (b p.1)⟫_ℝ‖ ^ 2
  have hf_slice : ∀ i, Summable fun j => f (i, j) := by
    intro i
    exact b'.summable_norm_inner_sq (A (b i))
  have hf_outer : Summable fun i => ∑' j, f (i, j) := by
    have hfun : (fun i => ∑' j, f (i, j)) = fun i => ‖A (b i)‖ ^ 2 := by
      funext i
      exact b'.tsum_norm_inner_sq (A (b i))
    rw [hfun]
    exact hA
  have hf : Summable f :=
    (summable_prod_of_nonneg (f := f) (fun p => sq_nonneg _)).2 ⟨hf_slice, hf_outer⟩
  have hf_swap : Summable fun j => ∑' i, f (i, j) := hf.prod_symm.prod
  have h_eq : ∀ j, (∑' i, f (i, j)) = ‖(A†) (b' j)‖ ^ 2 := by
    intro j
    calc
      ∑' i, f (i, j) = ∑' i, ‖⟪b i, (A†) (b' j)⟫_ℝ‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp only [f]
        rw [ContinuousLinearMap.adjoint_inner_right A (b i) (b' j), real_inner_comm]
      _ = ‖(A†) (b' j)‖ ^ 2 := b.tsum_norm_inner_sq ((A†) (b' j))
  have hAadj : Summable fun j : ι' => ‖(A†) (b' j)‖ ^ 2 := by
    have hfun : (fun j => ∑' i, f (i, j)) = fun j => ‖(A†) (b' j)‖ ^ 2 := funext h_eq
    rwa [hfun] at hf_swap
  have hAA : Summable fun j : ι' => ‖((A†)†) (b' j)‖ ^ 2 :=
    ps_summable_adjoint_of_summable b' (A†) hAadj
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hAA

lemma ps_IsHilbertSchmidt_summable_along {A : E →L[ℝ] E} (hA : IsHilbertSchmidt A)
    {ι : Type*} (b : HilbertBasis ι ℝ E) :
    Summable fun i => ‖A (b i)‖ ^ 2 := by
  obtain ⟨w, b₀, hb₀⟩ := hA
  exact ps_summable_along_of_summable b₀ b A hb₀

theorem ps_isHilbertSchmidt_adjoint (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (A†) := by
  obtain ⟨w, b, hb⟩ := hA
  exact ⟨w, b, ps_summable_adjoint_of_summable b A hb⟩

theorem ps_isHilbertSchmidt_add (A B : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) : IsHilbertSchmidt (A + B) := by
  obtain ⟨w, b, hbA⟩ := hA
  obtain ⟨wB, bB, hbB⟩ := hB
  refine ⟨w, b, ?_⟩
  have hA' : Summable fun i => ‖A (b i)‖ ^ 2 := hbA
  have hB' : Summable fun i => ‖B (b i)‖ ^ 2 :=
    ps_summable_along_of_summable bB b B hbB
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    ((hA'.mul_left 2).add (hB'.mul_left 2))
  have htri : ‖(A + B) (b i)‖ ≤ ‖A (b i)‖ + ‖B (b i)‖ := by
    have hsum : (A + B) (b i) = A (b i) + B (b i) := rfl
    rw [hsum]
    exact norm_add_le _ _
  calc ‖(A + B) (b i)‖ ^ 2 ≤ (‖A (b i)‖ + ‖B (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ = ‖A (b i)‖ ^ 2 + 2 * ‖A (b i)‖ * ‖B (b i)‖ + ‖B (b i)‖ ^ 2 := by ring
    _ ≤ 2 * ‖A (b i)‖ ^ 2 + 2 * ‖B (b i)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖A (b i)‖ - ‖B (b i)‖)]

theorem ps_isHilbertSchmidt_neg (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (-A) := by
  obtain ⟨w, b, hb⟩ := hA
  refine ⟨w, b, ?_⟩
  have hfun : (fun i => ‖(-A) (b i)‖ ^ 2) = fun i => ‖A (b i)‖ ^ 2 := by
    funext i
    simp
  rw [hfun]
  exact hb

theorem ps_isHilbertSchmidt_sub (A B : E →L[ℝ] E) (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) : IsHilbertSchmidt (A - B) := by
  simpa only [sub_eq_add_neg] using
    ps_isHilbertSchmidt_add A (-B) hA (ps_isHilbertSchmidt_neg B hB)

theorem ps_isHilbertSchmidt_comp_left (B A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (B ∘L A) := by
  obtain ⟨w, b, hbA⟩ := hA
  refine ⟨w, b, ?_⟩
  have hA' : Summable fun i => ‖A (b i)‖ ^ 2 := hbA
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
    (hA'.mul_left (‖B‖ ^ 2))
  calc ‖(B ∘L A) (b i)‖ ^ 2 = ‖B (A (b i))‖ ^ 2 := rfl
    _ ≤ (‖B‖ * ‖A (b i)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
    _ = ‖B‖ ^ 2 * ‖A (b i)‖ ^ 2 := by ring

theorem ps_isHilbertSchmidt_comp_right (A B : E →L[ℝ] E) (hA : IsHilbertSchmidt A) :
    IsHilbertSchmidt (A ∘L B) := by
  have hAdj : IsHilbertSchmidt (A†) := ps_isHilbertSchmidt_adjoint A hA
  have hcomp : IsHilbertSchmidt ((B†) ∘L (A†)) :=
    ps_isHilbertSchmidt_comp_left (B†) (A†) hAdj
  have hadj := ps_isHilbertSchmidt_adjoint ((B†) ∘L (A†)) hcomp
  have heq : (((B†) ∘L (A†))†) = A ∘L B := by
    rw [ContinuousLinearMap.adjoint_comp]
    simp
  rwa [heq] at hadj

end HSClosure

section CentredSubspace

variable {μ : Measure Phase} [IsFiniteMeasure μ] [IsProbabilityMeasure μ]

noncomputable def constOneLp (μ : Measure Phase) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  Lp.const 2 μ (1 : ℝ)

lemma constOneLp_norm : ‖constOneLp μ‖ = 1 := by
  have hne : NeZero μ := ⟨fun h => by
    have h1 : μ Set.univ = 1 := measure_univ
    rw [h] at h1
    simp at h1⟩
  rw [constOneLp, Lp.norm_const 2 μ (1 : ℝ) (by norm_num)]
  have hreal : μ.real Set.univ = 1 := probReal_univ
  rw [hreal]
  norm_num

lemma integralCLM₂_constOneLp : integralCLM₂ μ (constOneLp μ) = 1 := by
  have h := inner_const_eq_mul_integralCLM₂ (μ := μ) (1 : ℝ) (constOneLp μ)
  simp only [one_mul] at h
  rw [← h]
  change ⟪constOneLp μ, constOneLp μ⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, constOneLp_norm, one_pow]

lemma sub_smul_constOneLp_mem_centredL2 (x : Lp ℝ 2 μ) :
    x - integralCLM₂ μ x • (constOneLp μ) ∈ centredL2 μ := by
  change integralCLM₂ μ (x - integralCLM₂ μ x • (constOneLp μ)) = 0
  rw [map_sub, map_smul, integralCLM₂_constOneLp, smul_eq_mul, mul_one, sub_self]

lemma constOneLp_mem_orthogonal_centredL2 : constOneLp μ ∈ (centredL2 μ)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro f hf
  rw [real_inner_comm]
  rw [constOneLp, inner_const_eq_mul_integralCLM₂, one_mul]
  rw [integralCLM₂_apply]
  exact (mem_centredL2_iff μ f).1 hf

lemma constOneLp_inner_centredL2 (f : centredL2 μ) :
    ⟪(f : Lp ℝ 2 μ), constOneLp μ⟫_ℝ = 0 := by
  have h := constOneLp_mem_orthogonal_centredL2 (μ := μ)
  rw [Submodule.mem_orthogonal] at h
  exact h f f.2

noncomputable def combinedFamily {ι : Type*}
    (bF : HilbertBasis ι ℝ (centredL2 μ)) : Option ι → Lp ℝ 2 μ
  | none => constOneLp μ
  | some i => (bF i : Lp ℝ 2 μ)

lemma combinedFamily_orthonormal {ι : Type*}
    (bF : HilbertBasis ι ℝ (centredL2 μ)) :
    Orthonormal ℝ (combinedFamily (μ := μ) bF) := by
  constructor
  · intro o
    cases o with
    | none => simpa [combinedFamily] using constOneLp_norm (μ := μ)
    | some i =>
        have h := bF.orthonormal.norm_eq_one i
        simpa [combinedFamily, Submodule.norm_coe] using h
  · intro a b hab
    cases a with
    | none =>
        cases b with
        | none => exact absurd rfl hab
        | some j =>
            rw [real_inner_comm]
            simpa [combinedFamily] using constOneLp_inner_centredL2 (μ := μ) (bF j)
    | some i =>
        cases b with
        | none =>
            simpa [combinedFamily] using constOneLp_inner_centredL2 (μ := μ) (bF i)
        | some j =>
            have hij : i ≠ j := by
              intro h
              exact hab (by rw [h])
            have h := bF.orthonormal.inner_eq_zero hij
            rw [Submodule.coe_inner] at h
            simpa only [combinedFamily] using h

lemma combinedFamily_dense {ι : Type*}
    (bF : HilbertBasis ι ℝ (centredL2 μ)) :
    ⊤ ≤ (Submodule.span ℝ (Set.range (combinedFamily (μ := μ) bF))).topologicalClosure := by
  intro x _
  set S : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ (Set.range (combinedFamily (μ := μ) bF)) with hS
  have hrange : ∀ i : ι, (bF i : Lp ℝ 2 μ) ∈ S := by
    intro i
    apply Submodule.subset_span
    exact ⟨some i, rfl⟩
  have hconst : constOneLp μ ∈ S := by
    apply Submodule.subset_span
    exact ⟨none, rfl⟩
  set y : centredL2 μ := ⟨x - integralCLM₂ μ x • constOneLp μ,
    sub_smul_constOneLp_mem_centredL2 (μ := μ) x⟩ with hydef
  have hsum_mem : ∀ i : ι, (bF.repr y) i • (bF i : Lp ℝ 2 μ) ∈ S := by
    intro i
    exact Submodule.smul_mem _ _ (hrange i)
  have hhs := bF.hasSum_repr y
  have hmap := hhs.map (Submodule.subtypeL (centredL2 μ))
    (Submodule.subtypeL (centredL2 μ)).continuous
  have hy_mem : (y : Lp ℝ 2 μ) ∈ S.topologicalClosure := by
    change (y : Lp ℝ 2 μ) ∈ (S.topologicalClosure : Set (Lp ℝ 2 μ))
    rw [Submodule.topologicalClosure_coe]
    have hmap'' : HasSum (fun i => (bF.repr y) i • (bF i : Lp ℝ 2 μ))
        (y : Lp ℝ 2 μ) :=
      hmap.congr_fun (fun i => by
        simp [Function.comp, Submodule.subtypeL_apply])
    have hmap' : Tendsto (fun s : Finset ι =>
        ∑ i ∈ s, (bF.repr y) i • (bF i : Lp ℝ 2 μ)) atTop (nhds (y : Lp ℝ 2 μ)) := hmap''
    exact mem_closure_of_tendsto (b := atTop) hmap'
      (Eventually.of_forall (fun s => Submodule.sum_mem _ (fun i _ => hsum_mem i)))
  have hconst_mem : constOneLp μ ∈ S.topologicalClosure :=
    Submodule.le_topologicalClosure S hconst
  have hx : x = (y : Lp ℝ 2 μ) + integralCLM₂ μ x • constOneLp μ := by
    simp [hydef]
  rw [hx]
  exact Submodule.add_mem _ hy_mem (Submodule.smul_mem _ _ hconst_mem)

noncomputable def combinedBasis {ι : Type*}
    (bF : HilbertBasis ι ℝ (centredL2 μ)) :
    HilbertBasis (Option ι) ℝ (Lp ℝ 2 μ) :=
  HilbertBasis.mk (combinedFamily_orthonormal (μ := μ) bF)
    (combinedFamily_dense (μ := μ) bF)

lemma summable_option_of_summable_some {ι : Type*} {g : Option ι → ℝ}
    (hpos : ∀ o, 0 ≤ g o) (hs : Summable fun i => g (some i)) :
    Summable g := by
  classical
  refine summable_of_sum_le (c := g none + ∑' i, g (some i)) hpos (fun s => ?_)
  have hinjE : Set.InjOn (some : ι → Option ι) (some ⁻¹' ↑(s.erase none)) :=
    (Option.some_injective ι).injOn
  let t : Finset ι := (s.erase none).preimage (some : ι → Option ι) hinjE
  have hsplit : ∑ o ∈ s, g o =
      (∑ o ∈ s.erase none, g o) + (if none ∈ s then g none else 0) := by
    by_cases hnone : none ∈ s
    · rw [if_pos hnone]
      exact (Finset.sum_erase_add s g hnone).symm
    · rw [if_neg hnone, add_zero, Finset.erase_eq_of_notMem hnone]
  have hpre : ∑ o ∈ s.erase none, g o = ∑ i ∈ t, g (some i) := by
    rw [← Finset.sum_preimage (some : ι → Option ι) (s.erase none) hinjE g]
    intro o ho hnot
    cases o with
    | none => exact absurd rfl (Finset.mem_erase.mp ho).1
    | some i => exact absurd ⟨i, rfl⟩ hnot
  have hle : ∑ i ∈ t, g (some i) ≤ ∑' i, g (some i) :=
    hs.sum_le_tsum t (fun i _ => hpos (some i))
  have hterm : (if none ∈ s then g none else 0) ≤ g none := by
    split_ifs with h <;> linarith [hpos none]
  rw [hsplit, hpre]
  linarith

lemma summability_option_iff {ι : Type*} {g : Option ι → ℝ}
    (hpos : ∀ o, 0 ≤ g o) :
    Summable g ↔ Summable fun i => g (some i) := by
  constructor
  · intro hg
    exact hg.comp_injective (Option.some_injective ι)
  · exact summable_option_of_summable_some hpos

lemma restrict_norm_sq_eq {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : ∀ x ∈ centredL2 μ, A x ∈ centredL2 μ) (i : centredL2 μ) :
    ‖(A.restrict hA) i‖ ^ 2 = ‖A (i : Lp ℝ 2 μ)‖ ^ 2 := by
  rw [ContinuousLinearMap.restrict_apply]
  exact congrArg (fun z : ℝ => z ^ 2)
    (Submodule.norm_coe (s := centredL2 μ)
      (x := ⟨A (i : Lp ℝ 2 μ), hA (i : Lp ℝ 2 μ) i.2⟩)).symm

lemma isHilbertSchmidt_of_restrict_centred {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : ∀ x ∈ centredL2 μ, A x ∈ centredL2 μ)
    (hAF : IsHilbertSchmidt (A.restrict hA)) :
    IsHilbertSchmidt A := by
  obtain ⟨w, bF, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := centredL2 μ)
  have hbFsum : Summable fun i : w => ‖(A.restrict hA) (bF i)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hAF bF
  let bE : HilbertBasis (Option w) ℝ (Lp ℝ 2 μ) := combinedBasis (μ := μ) bF
  have hbE_coe : ⇑bE = combinedFamily (μ := μ) bF := HilbertBasis.coe_mk _ _
  have hsome : Summable fun i : w => ‖A (bE (some i))‖ ^ 2 := by
    have hrew : (fun i : w => ‖A (bE (some i))‖ ^ 2) =
        fun i : w => ‖(A.restrict hA) (bF i)‖ ^ 2 := by
      funext i
      rw [hbE_coe]
      change ‖A (bF i : Lp ℝ 2 μ)‖ ^ 2 = ‖(A.restrict hA) (bF i)‖ ^ 2
      exact (restrict_norm_sq_eq (μ := μ) hA (bF i)).symm
    rwa [hrew]
  have hpos : ∀ o : Option w, 0 ≤ ‖A (bE o)‖ ^ 2 := fun _ => sq_nonneg _
  have hsumOption : Summable fun o : Option w => ‖A (bE o)‖ ^ 2 :=
    (summability_option_iff (g := fun o : Option w => ‖A (bE o)‖ ^ 2) hpos).2
      (by simpa using hsome)
  obtain ⟨wE, bEset, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  exact ⟨wE, bEset, ps_summable_along_of_summable bE bEset A hsumOption⟩

lemma isHilbertSchmidt_restrict_centred_of {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : ∀ x ∈ centredL2 μ, A x ∈ centredL2 μ)
    (hAHS : IsHilbertSchmidt A) :
    IsHilbertSchmidt (A.restrict hA) := by
  obtain ⟨w, bF, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := centredL2 μ)
  let bE : HilbertBasis (Option w) ℝ (Lp ℝ 2 μ) := combinedBasis (μ := μ) bF
  have hbE_coe : ⇑bE = combinedFamily (μ := μ) bF := HilbertBasis.coe_mk _ _
  have hsumE : Summable fun o : Option w => ‖A (bE o)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along hAHS bE
  have hsome : Summable fun i : w => ‖A (bE (some i))‖ ^ 2 :=
    hsumE.comp_injective (Option.some_injective w)
  refine ⟨w, bF, ?_⟩
  have hrew : (fun i : w => ‖(A.restrict hA) (bF i)‖ ^ 2) =
      fun i : w => ‖A (bE (some i))‖ ^ 2 := by
    funext i
    rw [hbE_coe]
    change ‖(A.restrict hA) (bF i)‖ ^ 2 = ‖A (bF i : Lp ℝ 2 μ)‖ ^ 2
    exact restrict_norm_sq_eq (μ := μ) hA (bF i)
  rw [hrew]
  exact hsome

end CentredSubspace


section OperatorAlgebra

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma ps_sigma_sub_one_eq_conj (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (hinv : U t 0 ∘L U 0 t = 1) :
    Sigma_t U t - 1 = U t 0 ∘L (A_t U t) ∘L U 0 t := by
  have h : ∀ y, U t 0 (U 0 t y) = y := fun y => by
    have := congrArg (fun L : E →L[ℝ] E => L y) hinv
    simpa using this
  ext x
  simp [Sigma_t, A_t, U_t, h]

lemma ps_A_t_eq_conj (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (hinv : U 0 t ∘L U t 0 = 1) :
    A_t U t = U 0 t ∘L (Sigma_t U t - 1) ∘L U t 0 := by
  have h : ∀ y, U 0 t (U t 0 y) = y := fun y => by
    have := congrArg (fun L : E →L[ℝ] E => L y) hinv
    simpa using this
  ext x
  simp [Sigma_t, A_t, U_t, h]

lemma ps_isHilbertSchmidt_sigma_sub_one_of_A_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (hinv : U t 0 ∘L U 0 t = 1)
    (hA : IsHilbertSchmidt (A_t U t)) :
    IsHilbertSchmidt (Sigma_t U t - 1) := by
  have h1 : IsHilbertSchmidt (U t 0 ∘L (A_t U t)) :=
    ps_isHilbertSchmidt_comp_left (U t 0) (A_t U t) hA
  have h2 : IsHilbertSchmidt ((U t 0 ∘L (A_t U t)) ∘L U 0 t) :=
    ps_isHilbertSchmidt_comp_right (U t 0 ∘L (A_t U t)) (U 0 t) h1
  have heq : (U t 0 ∘L (A_t U t)) ∘L U 0 t = Sigma_t U t - 1 :=
    (ps_sigma_sub_one_eq_conj U t hinv).symm
  rwa [heq] at h2

lemma ps_isHilbertSchmidt_A_t_of_sigma_sub_one (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (hinv : U 0 t ∘L U t 0 = 1)
    (hS : IsHilbertSchmidt (Sigma_t U t - 1)) :
    IsHilbertSchmidt (A_t U t) := by
  have h1 : IsHilbertSchmidt (U 0 t ∘L (Sigma_t U t - 1)) :=
    ps_isHilbertSchmidt_comp_left (U 0 t) (Sigma_t U t - 1) hS
  have h2 : IsHilbertSchmidt ((U 0 t ∘L (Sigma_t U t - 1)) ∘L U t 0) :=
    ps_isHilbertSchmidt_comp_right (U 0 t ∘L (Sigma_t U t - 1)) (U t 0) h1
  have heq : (U 0 t ∘L (Sigma_t U t - 1)) ∘L U t 0 = A_t U t :=
    (ps_A_t_eq_conj U t hinv).symm
  rwa [heq] at h2

lemma ps_A_t_eq_decomp (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) :
    A_t U t = ((U t 0 - 1)† ∘L (U t 0 - 1)) + (U t 0 - 1)† + (U t 0 - 1) := by
  ext x
  simp [A_t, U_t]

lemma ps_isHilbertSchmidt_A_t_of_sub_one (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (h : IsHilbertSchmidt (U t 0 - 1)) :
    IsHilbertSchmidt (A_t U t) := by
  rw [ps_A_t_eq_decomp]
  have h1 : IsHilbertSchmidt ((U t 0 - 1)†) := ps_isHilbertSchmidt_adjoint _ h
  have h2 : IsHilbertSchmidt ((U t 0 - 1)† ∘L (U t 0 - 1)) :=
    ps_isHilbertSchmidt_comp_left ((U t 0 - 1)†) (U t 0 - 1) h
  exact ps_isHilbertSchmidt_add _ _ (ps_isHilbertSchmidt_add _ _ h2 h1) h

end OperatorAlgebra

section CovarianceReduction

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

local notation "μ0" => vlasovMeasure f 0

lemma centredSigmaOperator_preserves_centred (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∀ x ∈ centredL2 (vlasovMeasure f 0),
      (Sigma_t D.Ufam t - 1) x ∈ centredL2 (vlasovMeasure f 0) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  intro x hx
  change integralCLM₂ (vlasovMeasure f 0) ((Sigma_t D.Ufam t - 1) x) = 0
  have hsub : (Sigma_t D.Ufam t - 1) x = Sigma_t D.Ufam t x - x := by simp
  have hxint : integralCLM₂ (vlasovMeasure f 0) x = 0 := by
    rw [integralCLM₂_apply]
    exact (mem_centredL2_iff (vlasovMeasure f 0) x).1 hx
  rw [hsub, map_sub, average_sigma D ht x, hxint, sub_self]

lemma centredSigmaOperator_sub_one_eq_restrict (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    centredSigmaOperator D t ht - 1 =
      ((Sigma_t D.Ufam t - 1).restrict
        (centredSigmaOperator_preserves_centred D ht)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  ext x
  rfl

theorem centredSigma_sub_one_hilbertSchmidt_of_A_t
    (hbase : C2Profile α T f) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    (hA : IsHilbertSchmidt (A_t D.Ufam t)) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv := D.propagator.inverse h0 ht
  have hSigma : IsHilbertSchmidt (Sigma_t D.Ufam t - 1) :=
    ps_isHilbertSchmidt_sigma_sub_one_of_A_t D.Ufam t hinv.1 hA
  rw [centredSigmaOperator_sub_one_eq_restrict D ht]
  exact isHilbertSchmidt_restrict_centred_of (μ := vlasovMeasure f 0)
    (centredSigmaOperator_preserves_centred D ht) hSigma

theorem A_t_hilbertSchmidt_of_centredSigma_sub_one
    (hbase : C2Profile α T f) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    (hS : IsHilbertSchmidt (centredSigmaOperator D t ht - 1)) :
    IsHilbertSchmidt (A_t D.Ufam t) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv := D.propagator.inverse h0 ht
  have hEq := centredSigmaOperator_sub_one_eq_restrict D ht
  have hres : IsHilbertSchmidt
      ((Sigma_t D.Ufam t - 1).restrict (centredSigmaOperator_preserves_centred D ht)) := by
    rw [← hEq]
    exact hS
  have hFull : IsHilbertSchmidt (Sigma_t D.Ufam t - 1) :=
    isHilbertSchmidt_of_restrict_centred (μ := vlasovMeasure f 0)
      (centredSigmaOperator_preserves_centred D ht) hres
  exact ps_isHilbertSchmidt_A_t_of_sigma_sub_one D.Ufam t hinv.2 hFull

theorem centredSigma_sub_one_hilbertSchmidt_iff_A_t
    (hbase : C2Profile α T f) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) ↔
      IsHilbertSchmidt (A_t D.Ufam t) :=
  ⟨A_t_hilbertSchmidt_of_centredSigma_sub_one hbase D ht,
    centredSigma_sub_one_hilbertSchmidt_of_A_t hbase D ht⟩

theorem sigma_sub_one_hilbertSchmidt_of_sub_one
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : C2Profile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hHS : IsHilbertSchmidt (D.Ufam t 0 - 1)) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  centredSigma_sub_one_hilbertSchmidt_of_A_t hbase D ht
    (ps_isHilbertSchmidt_A_t_of_sub_one D.Ufam t hHS)

end CovarianceReduction


section AbstractA_t

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma ps_one_add_A_t_eq (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) :
    1 + A_t U t = (U t 0)† ∘L (U t 0) := by
  simp [A_t, U_t]

theorem ps_isSelfAdjoint_A_t (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) :
    IsSelfAdjoint (A_t U t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  simp [A_t, U_t]

theorem ps_one_add_A_t_isStrictlyPositive (U : ℝ → ℝ → E →L[ℝ] E) (t : ℝ)
    (hright : ∀ x : E, U 0 t (U t 0 x) = x) :
    IsStrictlyPositive (1 + A_t U t) := by
  intro x hx
  rw [ps_one_add_A_t_eq]
  change 0 < ⟪((U t 0)†) ((U t 0) x), x⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left (U t 0) x (U t 0 x),
    real_inner_self_eq_norm_sq]
  have hne : U t 0 x ≠ 0 := by
    intro h
    apply hx
    have h1 := hright x
    rw [h] at h1
    rw [map_zero] at h1
    exact h1.symm
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem ps_isStrictlyPositive_one : IsStrictlyPositive (1 : E →L[ℝ] E) := by
  intro x hx
  change 0 < ⟪x, x⟫_ℝ
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

theorem ps_A_t_selfAdjoint_and_strictlyPositive {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSelfAdjoint (A_t D.Ufam t) ∧ IsStrictlyPositive (1 + A_t D.Ufam t) := by
  refine ⟨ps_isSelfAdjoint_A_t D.Ufam t, ?_⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hinv := (D.propagator.inverse h0 ht).2
  have hright : ∀ x : Lp ℝ 2 (vlasovMeasure f 0), D.Ufam 0 t (D.Ufam t 0 x) = x := by
    intro x
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
        Lp ℝ 2 (vlasovMeasure f 0) => L x) hinv
    simpa using this
  exact ps_one_add_A_t_isStrictlyPositive D.Ufam t hright

end AbstractA_t

section FullNodeReductions

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem A_t_full_of_sub_one
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : C2Profile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hHS : IsHilbertSchmidt (D.Ufam t 0 - 1)) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hsp := ps_A_t_selfAdjoint_and_strictlyPositive hbase D ht
  exact ⟨ps_isHilbertSchmidt_A_t_of_sub_one D.Ufam t hHS, hsp.1, hsp.2⟩

theorem A_t_full_of_centredSigma_sub_one
    (hbase : C2Profile α T f) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T)
    (hS : IsHilbertSchmidt (centredSigmaOperator D t ht - 1)) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hsp := ps_A_t_selfAdjoint_and_strictlyPositive hbase D ht
  exact ⟨A_t_hilbertSchmidt_of_centredSigma_sub_one hbase D ht hS, hsp.1, hsp.2⟩

end FullNodeReductions


end RieszChaos.ProofsB
