module

public import RieszChaos.ProofsB.VarSup.ProcessDysonChain
public import RieszChaos.ProofsB.VarSup.ProcessDysonProjection
public import RieszChaos.ProofsB.VarSup.ProcessDysonInitial
public import RieszChaos.ProofsB.VarSup.ProcessPhysicalSpace
public import RieszChaos.ProofsB.VarSup.ProcessGeneratorCD
public import RieszChaos.ProofsB.VarSup.ProcessFieldReduction

/-! # Realization of the adjoint equation by the backward Dyson solution (TeX 648–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- Below the diagonal, use the terminal value at the running time. This
extends the two derivative estimates without changing the transport equation. -/
theorem varSup_adjoint_curve (P : VarSupExperiment hf) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (φ : ProcessTest f T)
    (ψ : AdjointRepresentative P.D φ) : Nonempty (VarSupAdjointCurve P ψ) := by
  let D := P.D
  let a (t s : ℝ) (x : Phase) := dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  let j : Pos →L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos
  let g (t s : ℝ) (x : Phase) := fderiv ℝ (a (max t s) s) x ∘L j
  let c (t s : ℝ) (x : Phase) := varSupDysonSource D φ (max t s) s (D.Φ 0 s x)
  have hj : ‖j‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  obtain ⟨A⟩ := varSup_dyson_source_bounds hf h1 hm D φ (varSup_gen_cd hf h1 hm D)
  obtain ⟨C,hC,hcd,hl⟩ := varSup_physical_space hf h1 hm D φ A
  obtain ⟨_,_,hcd',_⟩ := varSup_dyson_space hf h1 hm D φ A
  obtain ⟨_,_,hframe⟩ := varSup_inverse_frame hf D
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
    exact varSup_dyson_initial hf h1 hm D φ ψ ht x
  · intro t ht x
    exact varSup_dyson_terminal hf h1 hm D φ ht _
  · intro t ht
    have hI : Icc 0 t ⊆ processTimeInterval T := Icc_subset_Icc_right ht.2
    have hΦ : ContinuousOn (fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
        (Icc 0 t ×ˢ (univ : Set Phase)) :=
      D.frame.characteristics.contDiffOn_backward.continuousOn.mono
        (fun _ hp => ⟨mem_profileTimeInterval_of_mem_processTimeInterval (hI hp.1),mem_univ _⟩)
    exact (dysonSol_continuous hf h1 hm D.frame φ).comp
      (continuousOn_const.prodMk (continuousOn_fst.prodMk hΦ))
      (fun _ hp => ⟨ht,hI hp.1,mem_univ _⟩)
  · intro t ht s hs x b hx
    have hs' : s ∈ processTimeInterval T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    dsimp only [c,g]
    rw [max_eq_left hs.2.le]
    exact varSup_dyson_chain hf h1 hm D φ ht hs (hcd' t ht s hs' hs.2.le).1 x b hx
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
    exact varSup_dyson_projection hf h1 hm D φ hs' (ht' hs ht) h.1 h.2 y

/-- Uniform comparison on the prefix for all the prescribed field tests. -/
theorem varSup_process_field (P : VarSupExperiment hf) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) {m : ℕ} {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) : VarSupStoppedField P ψ X :=
  varSup_field_transport P ψ hx (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm)
    (hm.trans (by rw [maxSubcriticalAlpha_eq]; norm_num))
    (fun i => varSup_adjoint_curve P h1 hm (φ i) (ψ i))

end RieszChaos.ProofsB
