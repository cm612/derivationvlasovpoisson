module

public import RieszChaos.ProofsB.SoftReverse.RvsKerE
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import RieszChaos.Infra.TraceLog
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb
public import RieszChaos.ProofsB.SigmaReduction
public import RieszChaos.ProofsB.LimitHS
public import RieszChaos.ProofsB.SoftReverse.RvsGauFour
public import RieszChaos.ProofsB.SoftReverse.RvsGauEig
public import Mathlib.Analysis.InnerProductSpace.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

namespace RvsFeat

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

section Spec

variable [IsProbabilityMeasure μ]

lemma emb_orthonormal (F : RvsFeat μ m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) :
    Orthonormal ℝ (fun i => F.emb (b i)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · show ‖F.emb (b i)‖ = 1
    rw [F.emb_norm]
    exact b.orthonormal.1 i
  · show inner ℝ (F.emb (b i)) (F.emb (b j)) = 0
    rw [F.emb_inner]
    exact b.orthonormal.2 hij

lemma emb_range_orthonormal (F : RvsFeat μ m) (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) :
    Orthonormal ℝ ((↑) : Set.range (fun i => F.emb (b i)) → Lp ℝ 2 μ) :=
  (orthonormal_subtype_range (F.emb_orthonormal b).linearIndependent.injective).2
    (F.emb_orthonormal b)

/-- `T_h` kills vectors orthogonal to the range of `E`. -/
lemma Th_eq_zero_of_perp (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (x : Lp ℝ 2 μ)
    (hx : ∀ i, inner ℝ x (F.emb (b i)) = 0) : F.Th h x = 0 := by
  have hadj : F.adj x = 0 := by
    apply InnerProductSpace.ext_inner_left_basis b.toBasis
    intro i
    simp only [OrthonormalBasis.coe_toBasis, inner_zero_right]
    rw [real_inner_comm, F.adj_inner]
    exact hx i
  rw [Th_apply, hadj, map_zero, map_zero]

lemma Th_emb_basis (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (heig : ∀ i, h (b i) = lam i • b i) (i : Fin m) :
    F.Th h (F.emb (b i)) = lam i • F.emb (b i) := by
  rw [Th_apply, F.adj_emb, heig, map_smul]

/-- **K2 eigen basis.** For an eigenbasis `b` of a symmetric `h` (no positivity needed), the
orthonormal family `E ∘ b` extends to a Hilbert basis `bW` of `L²(μ)` whose basis vectors are
eigenvectors of `T_h`: `T_h (bW x) = ⟪bW x, T_h (bW x)⟫ • bW x`, with eigenvalue `lam i` at
`bW (g i) = E (b i)` and eigenvalue `0` off the range of `g`. -/
theorem rvs_ker_eig (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (heig : ∀ i, h (b i) = lam i • b i) :
    ∃ (w : Set (Lp ℝ 2 μ)) (bW : HilbertBasis w ℝ (Lp ℝ 2 μ)) (g : Fin m → w),
      Function.Injective g ∧ (∀ i, bW (g i) = F.emb (b i)) ∧
      (∀ x : w, F.Th h (bW x) = (inner ℝ (bW x) (F.Th h (bW x))) • bW x) ∧
      (∀ x : w, x ∉ Set.range g → inner ℝ (bW x) (F.Th h (bW x)) = 0) ∧
      (∀ i, inner ℝ (bW (g i)) (F.Th h (bW (g i))) = lam i) := by
  classical
  obtain ⟨w, bW, hsub, hbW⟩ := (F.emb_range_orthonormal b).exists_hilbertBasis_extension
  have hx_eq : ∀ x : w, bW x = (x : Lp ℝ 2 μ) := fun x => congrFun hbW x
  let g : Fin m → w := fun i => ⟨F.emb (b i), hsub (Set.mem_range_self i)⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h1 : F.emb (b i) = F.emb (b j) := congrArg Subtype.val hij
    exact (F.emb_orthonormal b).linearIndependent.injective h1
  have hperp_pair : ∀ (x : w) (i : Fin m), x ≠ g i →
      inner ℝ (x : Lp ℝ 2 μ) (F.emb (b i)) = 0 := by
    intro x i hne
    have h1 : inner ℝ (bW x) (bW (g i)) = 0 := bW.orthonormal.2 hne
    rw [hx_eq x, hx_eq (g i)] at h1
    exact h1
  have hperp : ∀ x : w, x ∉ Set.range g → F.Th h (x : Lp ℝ 2 μ) = 0 := by
    intro x hx
    apply Th_eq_zero_of_perp F h b
    intro i
    apply hperp_pair x i
    intro hxeq
    exact hx ⟨i, hxeq.symm⟩
  have hn : ∀ i, inner ℝ (b i) (b i) = (1 : ℝ) := by
    intro i
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    norm_num
  have hlam_g : ∀ i, inner ℝ (bW (g i)) (F.Th h (bW (g i))) = lam i := by
    intro i
    rw [hx_eq (g i)]
    show inner ℝ (F.emb (b i)) (F.Th h (F.emb (b i))) = lam i
    rw [Th_emb_basis F h b lam heig i, inner_smul_right, F.emb_inner, hn i, mul_one]
  have hT : ∀ x : w, F.Th h (bW x) = (inner ℝ (bW x) (F.Th h (bW x))) • bW x := by
    intro x
    rw [hx_eq x]
    by_cases hx : x ∈ Set.range g
    · obtain ⟨i, rfl⟩ := hx
      have hc := hlam_g i
      rw [hx_eq (g i)] at hc
      rw [hc]
      exact Th_emb_basis F h b lam heig i
    · rw [hperp x hx, inner_zero_right, zero_smul]
  have hoff : ∀ x : w, x ∉ Set.range g → inner ℝ (bW x) (F.Th h (bW x)) = 0 := by
    intro x hx
    rw [hx_eq x, hperp x hx, inner_zero_right]
  refine ⟨w, bW, g, hg, fun i => ?_, hT, hoff, hlam_g⟩
  rw [hx_eq (g i)]

/-- **K2 core.** Spectral resolution of `T_h` built from an eigenbasis `b` of `h` with
eigenvalues `lam > -1`. -/
theorem rvs_ker_spec (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (heig : ∀ i, h (b i) = lam i • b i) (hpos : ∀ i, 0 < 1 + lam i) :
    ∃ res : RieszChaos.HasSpectralResolution (F.Th h), ∃ g : Fin m → res.ι,
      Function.Injective g ∧ (∀ i, res.b (g i) = F.emb (b i)) ∧
      (∀ x, x ∉ Set.range g → res.lam x = 0) ∧ (∀ i, res.lam (g i) = lam i) := by
  obtain ⟨w, bW, g, hg, hbg, hT, hoff, hlg⟩ := F.rvs_ker_eig h b lam heig
  let res : RieszChaos.HasSpectralResolution (F.Th h) :=
    { ι := w
      b := bW
      lam := fun x => inner ℝ (bW x) (F.Th h (bW x))
      eigen := hT
      summable_sq := (hg.summable_iff (f := fun x => (inner ℝ (bW x) (F.Th h (bW x))) ^ 2)
        (fun x hx => by simp [hoff x hx])).1 Summable.of_finite
      one_add_pos := fun x => by
        show 0 < 1 + inner ℝ (bW x) (F.Th h (bW x))
        by_cases hx : x ∈ Set.range g
        · obtain ⟨i, rfl⟩ := hx
          rw [hlg i]
          exact hpos i
        · rw [hoff x hx]
          norm_num }
  exact ⟨res, g, hg, hbg, fun x hx => hoff x hx, hlg⟩

end Spec

section Consequences

variable [IsProbabilityMeasure μ]

/-- `‖T_h‖_HS² = ‖h‖_HS² = Σ λᵢ²` (K2 consequence, no spectral gap needed). -/
theorem hsNorm_Th_sq (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (hh : h.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (heig : ∀ i, h (b i) = lam i • b i) :
    hsNorm (F.Th h) (F.Th_hs h hh) ^ 2 = rvsHS h := by
  obtain ⟨w, bW, g, hg, -, hT, hoff, hlg⟩ := F.rvs_ker_eig h b lam heig
  have hnorm : ∀ x : w, ‖F.Th h (bW x)‖ ^ 2 = (inner ℝ (bW x) (F.Th h (bW x))) ^ 2 := by
    intro x
    have hx := hT x
    generalize inner ℝ (bW x) (F.Th h (bW x)) = c at hx ⊢
    rw [hx, norm_smul, bW.orthonormal.1 x, mul_one, Real.norm_eq_abs, sq_abs]
  have hsum : Summable fun x : w => ‖F.Th h (bW x)‖ ^ 2 :=
    ps_IsHilbertSchmidt_summable_along (F.Th_hs h hh) bW
  have hsupp : Function.support (fun x : w => (inner ℝ (bW x) (F.Th h (bW x))) ^ 2)
      ⊆ Set.range g := by
    intro x hx
    by_contra hc
    apply hx
    simp [hoff x hc]
  rw [hsNorm_eq_sqrt_tsum_along bW (F.Th h) (F.Th_hs h hh) hsum,
    Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  simp only [hnorm]
  rw [← hg.tsum_eq hsupp]
  simp only [hlg]
  rw [tsum_fintype]
  unfold rvsHS
  rw [rvs_HS_eig h b lam heig (EuclideanSpace.basisFun (Fin m) ℝ)]

/-- `m(T_h) = rvsM h` (K2 consequence). -/
theorem m_Th (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (heig : ∀ i, h (b i) = lam i • b i) (hpos : ∀ i, 0 < 1 + lam i) :
    RieszChaos.m (F.Th h) = rvsM h := by
  obtain ⟨res, g, hg, -, hoff, hlg⟩ := F.rvs_ker_spec h b lam heig hpos
  have hsupp : Function.support (fun x => res.lam x - Real.log (1 + res.lam x)) ⊆ Set.range g := by
    intro x hx
    by_contra hc
    apply hx
    simp [hoff x hc]
  rw [RieszChaos.m_eq_spectralLogMass res, RieszChaos.spectralLogMass, ← hg.tsum_eq hsupp]
  simp only [hlg]
  rw [tsum_fintype]
  have htr : LinearMap.trace ℝ (RvsV m) h.toLinearMap = ∑ i, lam i := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    apply Finset.sum_congr rfl
    intro i _
    have hn : inner ℝ (b i) (b i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      norm_num
    show inner ℝ (b i) (h (b i)) = lam i
    rw [heig i, inner_smul_right, hn, mul_one]
  have hdet : LinearMap.det ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap)
      = ∏ i, (1 + lam i) := by
    refine rvs_det_diag b _ (fun i => 1 + lam i) fun i => ?_
    show b i + h (b i) = _
    rw [heig i, add_smul, one_smul, add_comm]
  have hlog : Real.log (LinearMap.det ((1 + h : RvsV m →L[ℝ] RvsV m).toLinearMap))
      = ∑ i, Real.log (1 + lam i) := by
    rw [hdet, Real.log_prod]
    intro i _
    exact ne_of_gt (hpos i)
  unfold rvsM
  rw [htr, hlog, Finset.sum_sub_distrib, mul_sub]

end Consequences

end RvsFeat

end RieszChaos.ProofsB
