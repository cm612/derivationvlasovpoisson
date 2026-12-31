module

public import RieszChaos.ProofsB.ZeroSub.ZskOperator
public import RieszChaos.ProofsB.I1Compare.Trunc
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb

/-! # Trace-log and Hilbert–Schmidt norm under isometric zero extension -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

section Isometric

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def zsc_extend (J : E →ₗᵢ[ℝ] H) (A : E →L[ℝ] E) : H →L[ℝ] H :=
  J.toContinuousLinearMap ∘L A ∘L J.toContinuousLinearMap†

/-- The isometric image of an eigenbasis extends to a basis by adding
vectors in the kernel of the adjoint of the embedding. -/
theorem zsc_extend_resolution (J : E →ₗᵢ[ℝ] H) {A : E →L[ℝ] E}
    (r : HasSpectralResolution A) :
    ∃ s : HasSpectralResolution (zsc_extend J A), ∃ ι : r.ι → s.ι,
      Function.Injective ι ∧ (∀ i, s.lam (ι i) = r.lam i) ∧
      (∀ i, i ∉ Set.range ι → s.lam i = 0) := by
  classical
  let V : E →L[ℝ] H := J.toContinuousLinearMap
  let B := zsc_extend J A
  have hV (x : E) : (V†) (V x) = x :=
    congrArg (fun C : E →L[ℝ] E => C x) J.adjoint_comp_self
  have hor : Orthonormal ℝ (fun i => J (r.b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [J.inner_map_map]
    exact (orthonormal_iff_ite.mp r.b.orthonormal) i j
  have hor' := (orthonormal_subtype_range hor.linearIndependent.injective).2 hor
  obtain ⟨w, b, hsub, hb⟩ := hor'.exists_hilbertBasis_extension
  have hb' (x : w) : b x = (x : H) := congrFun hb x
  let ι (i : r.ι) : w := ⟨J (r.b i), hsub (Set.mem_range_self i)⟩
  have hi : Function.Injective ι := fun i j hij =>
    hor.linearIndependent.injective (congrArg Subtype.val hij)
  have hperp (y : w) (hy : y ∉ Set.range ι) : (V†) (b y) = 0 := by
    apply r.b.repr.injective
    ext i
    rw [r.b.repr_apply_apply, r.b.repr_apply_apply, inner_zero_right,
      ContinuousLinearMap.adjoint_inner_right]
    have hyi : ι i ≠ y := fun h => hy ⟨i, h⟩
    have hz : ⟪b (ι i), b y⟫_ℝ = 0 := b.orthonormal.2 hyi
    rwa [hb' (ι i)] at hz
  have hker (y : w) (hy : y ∉ Set.range ι) : B (b y) = 0 := by
    change V (A ((V†) (b y))) = 0
    rw [hperp y hy, map_zero, map_zero]
  have heig (i : r.ι) : B (b (ι i)) = r.lam i • b (ι i) := by
    rw [hb' (ι i)]
    change V (A ((V†) (V (r.b i)))) = r.lam i • V (r.b i)
    rw [hV, r.eigen, map_smul]
  let lam (y : w) := ⟪b y, B (b y)⟫_ℝ
  have hlam (i : r.ι) : lam (ι i) = r.lam i := by
    change ⟪b (ι i), B (b (ι i))⟫_ℝ = _
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.norm_eq_one (ι i)]
    ring
  have hzero (y : w) (hy : y ∉ Set.range ι) : lam y = 0 := by
    change ⟪b y, B (b y)⟫_ℝ = _
    rw [hker y hy, inner_zero_right]
  have hsumm : Summable (fun y => (lam y)^2) := by
    apply (hi.summable_iff (f := fun y => (lam y)^2)
      (fun y hy => by simp [hzero y hy])).mp ?_
    simpa only [Function.comp_def, hlam] using r.summable_sq
  have he (y : w) : B (b y) = lam y • b y := by
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := hy
      rw [hlam]
      exact heig i
    · rw [hker y hy, hzero y hy, zero_smul]
  have hp (y : w) : 0 < 1 + lam y := by
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := hy
      exact hlam i ▸ r.one_add_pos i
    · simp [hzero y hy]
  let s : HasSpectralResolution B := ⟨w, b, lam, he, hsumm, hp⟩
  exact ⟨s, ι, hi, hlam, hzero⟩

/-- Trace-log and the Hilbert–Schmidt norm are unchanged by the zero block,
and a gap bounded above by one passes to the extended resolution. -/
theorem zsc_extend_invariants (J : E →ₗᵢ[ℝ] H) {A : E →L[ℝ] E}
    (r : HasSpectralResolution A) {c : ℝ} (hc : c ≤ 1)
    (hgap : ∀ i, c ≤ 1 + r.lam i) :
    ∃ (s : HasSpectralResolution (zsc_extend J A))
      (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt (zsc_extend J A)),
      m (zsc_extend J A) = m A ∧
        hsNorm (zsc_extend J A) hB = hsNorm A hA ∧ (∀ i, c ≤ 1 + s.lam i) := by
  obtain ⟨s, ι, hi, hlam, hzero⟩ := zsc_extend_resolution J r
  refine ⟨s, I1.isHilbertSchmidt_of_hasSpectralResolution r,
    I1.isHilbertSchmidt_of_hasSpectralResolution s, ?_, ?_, ?_⟩
  · have hsupp : Function.support (fun x => s.lam x - Real.log (1 + s.lam x)) ⊆ Set.range ι := by
      intro x hx
      by_contra hc
      exact hx (by simp [hzero x hc])
    rw [m_eq_spectralLogMass s, m_eq_spectralLogMass r, spectralLogMass, spectralLogMass,
      ← hi.tsum_eq hsupp]
    simp only [hlam]
  · have hsupp : Function.support (fun x => (s.lam x)^2) ⊆ Set.range ι := by
      intro x hx
      by_contra hc
      exact hx (by simp [hzero x hc])
    rw [I1.hsNorm_eq_sqrt_tsum_lam s, I1.hsNorm_eq_sqrt_tsum_lam r, ← hi.tsum_eq hsupp]
    simp only [hlam]
  · intro i
    by_cases h : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := h
      simpa only [hlam] using hgap j
    · simpa only [hzero i h, add_zero] using hc

end Isometric

#print axioms zsc_extend_resolution
#print axioms zsc_extend_invariants

end RieszChaos.ProofsB
