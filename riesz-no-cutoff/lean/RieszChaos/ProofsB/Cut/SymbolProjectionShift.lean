module

public import RieszChaos.ProofsB.Cut.SymbolConvolution
public import RieszChaos.ProofsB.Cut.SymbolVelocity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_symbol_weighted_integrable {Q : Phase → Pos} (hm : Continuous Q)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, japaneseBracket z ^ 8 * ‖Q z‖ ≤ C) :
    Integrable Q ∧ ∀ x : Pos, Integrable (fun v : Pos => Q (x,v)) := by
  constructor
  · refine ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul C).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hp := japaneseBracket_pos z
    rw [Real.rpow_neg hp.le,show (8:ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans (hb z))
  · intro x
    exact (s2_integrable_vel_majorant.const_mul C).mono'
      (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun v => cut_symbol_decay_velocity hC (hb (x,v)))

theorem cut_symbol_shift_integral {Q : Phase → Pos} {K : Pos → Pos} (hk : Continuous K)
    {B : ℝ} (hb : ∀ y, ‖K y‖ ≤ B) (hi : Integrable Q)
    (hv : ∀ x : Pos, Integrable (fun v : Pos => Q (x,v))) (x : Pos) :
    (∫ w : Phase, ⟪Q w,K (x-position w)⟫_ℝ) =
      cut_symbol_convolution K (fun z : Pos => ∫ v : Pos, Q (z,v)) x := by
  have hm : Continuous (fun w : Phase => K (x-position w)) :=
    hk.comp (continuous_const.sub continuous_fst)
  have h : Integrable (fun w : Phase => ⟪Q w,K (x-position w)⟫_ℝ) := by
    refine (hi.norm.mul_const B).mono'
      (hi.aestronglyMeasurable.inner hm.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  change Integrable _ ((volume : Measure Pos).prod volume) at h
  unfold cut_symbol_convolution
  rw [← integral_sub_left_eq_self
    (fun y : Pos => ⟪K y,∫ v : Pos, Q (x-y,v)⟫_ℝ) (volume : Measure Pos) x]
  rw [Measure.volume_eq_prod,integral_prod _ h]
  congr 1
  funext y
  rw [sub_sub_cancel,← integral_inner (hv y)]
  exact integral_congr_ae (ae_of_all _ fun v => real_inner_comm _ _)

theorem cut_symbol_projection_shift {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 < r)
    {a : Phase → Pos} (hi : Integrable (f s • a))
    (hv : ∀ x : Pos, Integrable (fun v : Pos => f s (x,v) • a (x,v))) (x : Pos) :
    (∫ w, ⟪a w,shellRieszKernel α χ r (x-position w)⟫_ℝ ∂vlasovMeasure f s) =
      cut_symbol_convolution (shellRieszKernel α χ r)
        (fun z : Pos => ∫ v : Pos, f s (z,v) • a (z,v)) x := by
  obtain ⟨C,hC,H⟩ := mthree_kernel_jet_bounds (α := α) hχ 0
  have hk (y : Pos) : ‖shellRieszKernel α χ r y‖ ≤ C*r^(-α) := by
    have h := H r hr 0 le_rfl y
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by split <;> norm_num))
  rw [pr_vlasov_integral hf.toC2 hs]
  refine Eq.trans ?_ (cut_symbol_shift_integral (mthree_kernel_smooth hχ hr).continuous hk hi hv x)
  exact integral_congr_ae (ae_of_all _ fun w => by simp [real_inner_smul_left])

end RieszChaos.ProofsB
