module

public import RieszChaos.ProofsB.Cut.SymbolSmoothField

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

private theorem cut_symbol_integral_continuous {S : Type} [TopologicalSpace S]
    [FirstCountableTopology S] {Q : S → Phase → ℝ} {L : Phase → ℝ}
    (hc : Continuous (Function.uncurry Q)) (hi : Integrable L)
    (h : ∀ p w, ‖Q p w‖ ≤ L w) : Continuous (fun p => ∫ w, Q p w) := by
  refine continuous_of_dominated (F := Q) (bound := L) ?_ (fun p => ae_of_all _ (h p)) hi ?_
  · intro p
    exact (hc.comp (show Continuous (fun w : Phase => (p,w)) from
      continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun w => hc.comp (show Continuous (fun p : S => (p,w)) from
      continuous_id.prodMk continuous_const)

set_option maxHeartbeats 620000 in
theorem cut_symbol_field_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) :
    ContinuousOn (Function.uncurry
      (cut_symbol_marginal_field α χ r f (mthree_truncated_symbol χ R a)))
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let S := (profileTimeInterval T ×ˢ (univ : Set Pos) : Set (ℝ × Pos))
  let b := mthree_truncated_symbol χ R a
  let K := shellRieszKernel α χ r
  let Q := fun (p : S) (w : Phase) =>
    ⟪f p.1.1 w • b p.1.1 w, K (p.1.2-position w)⟫_ℝ
  have hK : Continuous K := (mthree_kernel_smooth hχ hr).continuous
  have hc : Continuous (Function.uncurry Q) := by
    have ht : Continuous (fun p : S × Phase => (p.1.1.1,p.2)) := by fun_prop
    have hmem (p : S × Phase) : (p.1.1.1,p.2) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) :=
      ⟨p.1.2.1,mem_univ _⟩
    have ha' := ha.continuous.comp_continuous ht hmem
    have hf' := hf.classical.contDiffOn.continuousOn.comp_continuous ht hmem
    exact (hf'.smul (((mthree_symbol_cutoff_smooth hχ R).continuous.comp
      continuous_snd).smul ha')).inner (hK.comp (show Continuous
        (fun p : S × Phase => p.1.1.2-position p.2) by unfold position; fun_prop))
  obtain ⟨A,hA,HA⟩ := cut_symbol_truncated_schwartz hf.schwartz ha hχ 0 8
  obtain ⟨C,hC,H⟩ := mthree_kernel_jet_bounds (α := α) hχ 0
  have hk (y : Pos) : ‖K y‖ ≤ C*r^(-α) := by
    have h := H r hr 0 le_rfl y
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by split <;> norm_num))
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : S.domRestrict (Function.uncurry (cut_symbol_marginal_field α χ r f b)) =
      fun p : S => ∫ w, Q p w := by
    funext p
    change (∫ w, ⟪b p.1.1 w,K (p.1.2-position w)⟫_ℝ ∂vlasovMeasure f p.1.1) = _
    rw [pr_vlasov_integral hf.toC2 p.2.1]
    exact integral_congr_ae (ae_of_all _ fun w => by simp [Q,real_inner_smul_left])
  change Continuous (S.domRestrict (Function.uncurry (cut_symbol_marginal_field α χ r f b)))
  rw [he]
  let L := fun w : Phase => A*(japaneseBracket w)^(-(8:ℝ)) * (C*r^(-α))
  have hi : Integrable L :=
    ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul A).mul_const (C*r^(-α))
  refine cut_symbol_integral_continuous hc hi ?_
  intro p w
  have h1 : ‖f p.1.1 w • b p.1.1 w‖ ≤ A * (japaneseBracket w)^(-(8:ℝ)) := by
    have hp := japaneseBracket_pos w
    rw [Real.rpow_neg hp.le,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    have h := HA R hR p.1.1 p.2.1 w 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  exact (norm_inner_le_norm (f p.1.1 w • b p.1.1 w) (K (p.1.2-position w))).trans
    (mul_le_mul h1 (hk _) (norm_nonneg _) ((norm_nonneg _).trans h1))

end RieszChaos.ProofsB
