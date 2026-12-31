module

public import RieszChaos.Main.TheoremProcess
public import RieszChaos.ProofsB.ZeroSub.ZstGenerator
public import RieszChaos.ProofsB.ZeroSub.ZstPhysical
public import RieszChaos.ProofsB.ZeroSub.ZstChain
public import RieszChaos.ProofsB.ZeroSub.ZstDysonProjection
public import RieszChaos.ProofsB.FlatAdjoint
public import RieszChaos.ProofsB.VarSup.ProcessFieldPath
public import RieszChaos.Main.TheoremProcess

@[expose] public section

open Filter MeasureTheory Set RieszChaos.I1
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_canonical_adjoint
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    ∃ ψ : AdjointRepresentative D φ, ∀ t ∈ processTimeInterval T, ∀ z,
      ψ.ψ t z = I1.dysonSol α f D.Φ φ t 0 z := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  let ψ : ℝ → Phase → ℝ := fun t z =>
    if ht : t ∈ processTimeInterval T then I1.dysonRep α f D.Φ φ t z else 0
  let hrep : AdjointRepresentative D φ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    · have hcont := flat_dysonRep_continuous (hf := hf) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine hcont.congr (fun p hp => ?_)
      change ψ p.1 p.2 = I1.dysonRep α f D.Φ φ p.1 p.2
      dsimp [ψ]
      rw [ite_eq_left (show p.1 ∈ processTimeInterval T from hp.1)]
    · obtain ⟨C, hC0, hC⟩ := flat_dysonRep_bound (hf := hf) (hα1 := hα1)
        (hαmax := hαmax) (hframe := D.frame) (φ := φ)
      refine ⟨C, hC0, fun t ht z => ?_⟩
      change |ψ t z| ≤ C
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      simp only [ψ, dite_eq_left htI]
      exact hC t htI z
    · intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) T := ht
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hf.hT.le⟩
      have hEq := flat_dysonSolClass_eq_Ufam_adjoint
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI 0 h0I htI.1
      have hcoef := flat_dysonSolClass_coeFn
        (hf := hf) (hα1 := hα1) (hαmax := hαmax)
        (D := D) (φ := φ) htI h0I
      have hfun : (fun z : Phase => ψ t z) =
          fun z : Phase => I1.dysonSol α f D.Φ φ t 0 z := by
        funext z
        have hval : ψ t z = I1.dysonRep α f D.Φ φ t z := by
          simp only [ψ, dite_eq_left htI]
        rw [hval, I1.dysonRep_eq_dysonSol_zero]
      change (fun z : Phase => ψ t z) =ᵐ[vlasovMeasure f 0]
        (adjointTestClass D φ t : Phase → ℝ)
      rw [hfun]
      have hclass_eq : (flat_dysonSolClass hf hα1 hαmax D φ htI 0 : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
          ((((D.Ufam t 0)†) (φ.toLp t) : Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) := by
        rw [hEq]
      have htrans := hcoef.symm.trans hclass_eq
      simpa [adjointTestClass, U_t] using htrans
  refine ⟨hrep, fun t ht z => ?_⟩
  change ψ t z = _
  simp only [ψ, dite_eq_left ht, I1.dysonRep_eq_dysonSol_zero]


/-- The physical test and its transport equation along an arbitrary forced
characteristic. The last integral gives the first projection with its sign.
The first time argument is the terminal parameter. -/
structure ZstAdjointCurve {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) {φ : ProcessTest f T}
    (ψ : AdjointRepresentative D φ) where
  a : ℝ → ℝ → Phase → ℝ
  g : ℝ → ℝ → Phase → Pos →L[ℝ] ℝ
  c : ℝ → ℝ → Phase → ℝ
  initial : ∀ t ∈ processTimeInterval T, ∀ x, a t 0 x = ψ.ψ t x
  terminal : ∀ t ∈ processTimeInterval T, ∀ x, a t t x = φ.toFun t (D.Φ 0 t x)
  continuous : ∀ t ∈ processTimeInterval T, ContinuousOn (Function.uncurry (a t))
    (Icc 0 t ×ˢ (univ : Set Phase))
  deriv : ∀ t ∈ processTimeInterval T, ∀ s ∈ Ioo (0 : ℝ) t,
    ∀ (x : ℝ → Phase) (b : Pos), HasDerivAt x (velocity (x s), b) s →
      HasDerivAt (fun r => a t r (x r))
        (c t s (x s) + g t s (x s) (b - rieszField α f s (position (x s)))) s
  B : ℝ
  nonneg : 0 ≤ B
  meas : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, Measurable (g t s) ∧ Measurable (c t s)
  bound : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, ∀ x,
    ‖g t s x‖ ≤ B ∧ |c t s x| ≤ B
  lip : ∀ s ∈ Ioo (0 : ℝ) T, ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
    ∀ x, ‖g u s x - g v s x‖ ≤ B * dist u v ∧ |c u s x - c v s x| ≤ B * dist u v
  projection : ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ processTimeInterval T, ∀ y,
    c t s y = -(∫ x, g t s x (linearisedForceKernel α f s x y) ∂vlasovMeasure f s)

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Below the diagonal, use the terminal value at the running time. This
extends the two derivative estimates without changing the transport equation. -/

theorem zst_adjoint_curve (hf : FlatProfile α T f) (D : LinearisedData α T f) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (φ : ProcessTest f T)
    (ψ : AdjointRepresentative D φ)
    (hψ : ∀ t ∈ processTimeInterval T, ∀ z, ψ.ψ t z = I1.dysonSol α f D.Φ φ t 0 z) :
    Nonempty (ZstAdjointCurve D ψ) := by
  let a (t s : ℝ) (x : Phase) := I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  let j : Pos →L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  let g (t s : ℝ) (x : Phase) := fderiv ℝ (a (max t s) s) x ∘L j
  let c (t s : ℝ) (x : Phase) := zstDysonSource D φ (max t s) s (D.Φ 0 s x)
  have hj : ‖j‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  obtain ⟨A⟩ := zst_dyson_source_bounds hf h1 hm D φ (zst_flat_gen_cd hf h1 hm D)
  obtain ⟨C,hC,hcd,hl⟩ := zst_physical_space hf h1 hm D φ A
  obtain ⟨_,_,hcd',_⟩ := zst_dyson_space hf h1 hm D φ A
  obtain ⟨_,_,hframe⟩ := zst_inverse_frame hf (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) D
  have ht' {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ processTimeInterval T) :
      max t s ∈ processTimeInterval T :=
    ⟨le_max_of_le_left ht.1,max_le ht.2 hs.2.le⟩
  have hB₁ : C ≤ max C (max A.B A.L) := le_max_left _ _
  have hB₂ : A.B ≤ max C (max A.B A.L) := le_max_of_le_right (le_max_left _ _)
  have hB₃ : A.L ≤ max C (max A.B A.L) := le_max_of_le_right (le_max_right _ _)
  refine ⟨⟨a,g,c,?_,?_,?_,?_,max C (max A.B A.L),hC.trans hB₁,?_,?_,?_,?_⟩⟩
  · intro t ht x
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
    dsimp only [a]
    rw [D.frame.characteristics.identity 0 h0]
    exact (hψ t ht x).symm
  · intro t ht x
    dsimp only [a]
    rw [flat_dysonSol_integral_eq hf h1 hm D.frame φ ht ht le_rfl,
      intervalIntegral.integral_same, sub_zero]
  · intro t ht
    have hI : Icc 0 t ⊆ processTimeInterval T := Icc_subset_Icc_right ht.2
    have hΦ : ContinuousOn (fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
        (Icc 0 t ×ˢ (univ : Set Phase)) :=
      D.frame.characteristics.contDiffOn_backward.continuousOn.mono
        (fun _ hp => ⟨mem_profileTimeInterval_of_mem_processTimeInterval (hI hp.1),mem_univ _⟩)
    exact (flat_dysonSol_continuous hf h1 hm D.frame φ).comp
      (continuousOn_const.prodMk (continuousOn_fst.prodMk hΦ))
      (fun _ hp => ⟨ht,hI hp.1,mem_univ _⟩)
  · intro t ht s hs x b hx
    have hs' : s ∈ processTimeInterval T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    dsimp only [c,g]
    rw [max_eq_left hs.2.le]
    exact zst_dyson_chain hf h1 hm D φ ht hs (hcd' t ht s hs' hs.2.le).1 x b hx
  · intro s hs t ht
    have hs' : s ∈ processTimeInterval T := Ioo_subset_Icc_self hs
    have hd : ContDiff ℝ 1 (a (max t s) s) :=
      (hcd _ (ht' hs ht) s hs' (le_max_right _ _)).1
    refine ⟨((hd.continuous_fderiv (by simp)).clm_comp continuous_const).measurable,?_⟩
    exact ((A.cd _ (ht' hs ht) s hs').continuous.comp (hframe s hs').1.continuous).measurable
  · intro s hs t ht x
    have hs' : s ∈ processTimeInterval T := Ioo_subset_Icc_self hs
    refine ⟨?_,(A.bound _ (ht' hs ht) s hs' _).1.trans hB₂⟩
    exact ((ContinuousLinearMap.opNorm_comp_le _ j).trans
      (mul_le_of_le_one_right (norm_nonneg _) hj)).trans
        (((hcd _ (ht' hs ht) s hs' (le_max_right _ _)).2 x).trans hB₁)
  · intro s hs u hu v hv x
    have hs' : s ∈ processTimeInterval T := Ioo_subset_Icc_self hs
    have hd : dist (max u s) (max v s) ≤ dist u v := by
      rw [Real.dist_eq,Real.dist_eq]
      exact abs_max_sub_max_le_abs _ _ _
    have h := hl _ (ht' hs hu) _ (ht' hs hv) s hs' (le_max_right _ _) (le_max_right _ _) x
    refine ⟨?_,((A.inc _ (ht' hs hu) _ (ht' hs hv) s hs' (le_max_right _ _)
      (le_max_right _ _) (D.Φ 0 s x)).1).trans (mul_le_mul hB₃ hd (dist_nonneg) (hC.trans hB₁))⟩
    dsimp only [g]
    rw [← ContinuousLinearMap.sub_comp]
    exact ((ContinuousLinearMap.opNorm_comp_le _ j).trans
      (mul_le_of_le_one_right (norm_nonneg _) hj)).trans
        (h.trans (mul_le_mul hB₁ hd dist_nonneg (hC.trans hB₁)))
  · intro s hs t ht y
    have hs' : s ∈ processTimeInterval T := Ioo_subset_Icc_self hs
    have h := hcd _ (ht' hs ht) s hs' (le_max_right _ _)
    exact zst_dyson_projection hf h1 hm D φ hs' (ht' hs ht) h.1 h.2 y


variable {α T : ℝ} {f : ℝ → Phase → ℝ} {D : LinearisedData α T f}
  {φ : ProcessTest f T} {ψ : AdjointRepresentative D φ}
  {S : ∀ n : ℕ, ℝ → Config n → Config n}

/-- The empirical test along the actual particle flow, with both endpoints
free. Its derivative is taken in the running time only. -/
noncomputable def zstFieldSweep (A : ZstAdjointCurve D ψ) (hS : ∀ n, IsRieszParticleFlow α (S n)) (n : ℕ) :
    VarSupSweep T n where
  F t s z := empiricalField (A.a t s) (S n s z)
  G t s z := (n : ℝ)^(-(1/2 : ℝ)) * ∑ i,
    (A.c t s (S n s z i) + A.g t s (S n s z i)
      (RieszChaos.rieszAcceleration α (S n s z) i -
        rieszField α f s (position (S n s z i))))
  measurable t s hs := by
    have ha : Continuous (A.a t s) :=
      (A.continuous t t.2).comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨hs,mem_univ x⟩)
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ =>
      ha.measurable.comp ((measurable_pi_apply i).comp ((hS n).measurable s))
  continuous t z hz := by
    have hS : Continuous fun s => S n s z :=
      continuous_iff_continuousAt.mpr fun s => ((hS n).deriv s z hz).continuousAt
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    exact (A.continuous t t.2).comp
      (continuous_id.prodMk ((continuous_apply i).comp hS)).continuousOn
      (fun s hs => ⟨hs,mem_univ _⟩)
  deriv t z hz s hs := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum (A := fun i r => A.a t r (S n r z i))
    intro i _
    exact A.deriv t t.2 s hs (fun r => S n r z i)
      (RieszChaos.rieszAcceleration α (S n s z) i) (hasDerivAt_pi.mp ((hS n).deriv s z hz) i)

/-- Both endpoints agree exactly, including the normalization of the
adjoint sample. -/
theorem zst_field_endpoints (A : ZstAdjointCurve D ψ)
    (hf : FlatProfile α T f) (hS : ∀ n, IsRieszParticleFlow α (S n)) (n : ℕ) (z : Config n)
    (t : processTimeInterval T) :
    (zstFieldSweep A hS n).F t t z - (zstFieldSweep A hS n).F t 0 z =
      processResidualValue D (S n) φ ψ t z := by
  simp only [zstFieldSweep,empiricalField, (hS n).zero, A.initial t t.2, A.terminal t t.2,
    processResidualValue, processFieldAt,pulledBackEmpiricalField,vlasovPullback,backwardCharacteristic,
    D.frame.characteristics.identity 0 (FlatM4.pr_zero_mem_interval hf)]


#print axioms zst_canonical_adjoint
#print axioms zst_adjoint_curve
#print axioms zstFieldSweep
#print axioms zst_field_endpoints

end RieszChaos.ProofsB
