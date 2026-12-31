module

public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Cut.CoulSliceField
public import RieszChaos.ProofsB.Cut.SymbolSmoothField
public import RieszChaos.ProofsB.M3.KernelFieldJets
public import RieszChaos.ProofsB.Cut.MarkAddPrimitive

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
open scoped InnerProductSpace

set_option maxHeartbeats 670000 in
theorem cut_sym_shell_mean_data (D : CutTrial) (R : ℕ→ℝ) (h : cut_sym_data D R) :
    ∃ F ≥ 0,∃ G ≥ 0,∀ N : ℕ,∀ t∈profileTimeInterval D.T,∀ S : ℝ,0≤S→
      let b := mthree_truncated_symbol D.χ (R N) (D.a 0)
      (∀ z,‖b t z‖≤S) → ∀ r : ℝ,0<r→
      let E := shellRieszField 2 D.χ r D.g t
      let H := cut_symbol_marginal_field 2 D.χ r D.g b t
      let K := shellRieszKernel 2 D.χ r
      let μ := vlasovMeasure D.g t
      (∀ x : Pos,Integrable (fun w : Phase=>K (x-position w)) μ ∧
        Integrable (fun w : Phase=>⟪b t w,K (x-position w)⟫_ℝ) μ ∧
        (∫ z : Phase,K (x-position z) ∂μ)=E x) ∧
      ContDiff ℝ 4 E ∧ (∀ j ≤ 3,∀ x,‖iteratedFDeriv ℝ j E x‖≤F*r^(3-2-(j:ℝ))) ∧
      ContDiff ℝ 3 H ∧ (∀ j ≤ 3,∀ x,‖iteratedFDeriv ℝ j H x‖≤G*r^(3-2:ℝ)) ∧
      ‖cut_mark_shell_constant 2 D.χ r D.g b t‖≤(S*F+G)*r^(3-2:ℝ) := by
  obtain ⟨F,hF,HF⟩ := mthree_field_jets_base h.base D.hχ
  obtain ⟨G,hG,HG⟩ := cut_symbol_field_uniform h.base h.symb D.hχ 3
  obtain ⟨A,hA,HA⟩ := mthree_kernel_jet_bounds (α:=2) D.hχ 0
  refine ⟨F,hF,G,hG,?_⟩
  intro N t ht S hS b hb r hr E H K μ
  haveI : IsProbabilityMeasure μ := h.base.isProbabilityMeasure_vlasovMeasure h.frame ht
  have ⟨hEc,hEj⟩ := HF r hr t ht
  have ⟨hHc,hHj⟩ := HG (R N) (h.slow.1 N) r hr t ht
  have hKm : Continuous K := (mthree_kernel_smooth D.hχ hr).continuous
  have hbm : Continuous (b t) := (mthree_truncated_symbol_smooth h.symb D.hχ (R N) t ht).continuous
  have hKb (x : Pos) : ‖K x‖≤A*r^(-(2:ℝ)) := by
    have H' := HA r hr 0 le_rfl x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at H'
    exact H'.trans (mul_le_of_le_one_right (by positivity) (by split <;> norm_num))
  have hInt (x : Pos) : Integrable (fun w : Phase=>K (x-position w)) μ ∧
      Integrable (fun w : Phase=>⟪b t w,K (x-position w)⟫_ℝ) μ := by
    have hm : Continuous (fun w : Phase=>K (x-position w)) := hKm.comp (continuous_const.sub continuous_fst)
    refine ⟨(integrable_const (A*r^(-(2:ℝ)))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun w=>hKb _),?_⟩
    exact (integrable_const (S*(A*r^(-(2:ℝ))))).mono' (hbm.inner hm).aestronglyMeasurable
      (ae_of_all _ fun w=>(norm_inner_le_norm _ _).trans (mul_le_mul (hb w) (hKb _) (norm_nonneg _) hS))
  have he (x : Pos) : (∫ w : Phase,K (x-position w) ∂μ)=E x :=
    cut_slice_kernel_fubini (h.base.schwartz.contDiff t ht).continuous.measurable
      (fun z=>(h.base.positive t ht z).le) (fun y=>K (x-y)) (hInt x).1
  refine ⟨fun x=>⟨(hInt x).1,(hInt x).2,he x⟩,hEc,hEj,hHc,hHj,?_⟩
  have hR (z : Phase) : (∫ w,mthree_raw_symbol_shell 2 D.χ r (b t) z w ∂μ)=
      ⟪b t z,E (position z)⟫_ℝ-H (position z) := by
    rw [mthree_symbol_shell_first_mean z (hInt (position z)).1 (hInt (position z)).2,he]
    rfl
  change ‖∫ z, (∫ w, mthree_raw_symbol_shell 2 D.χ r (b t) z w ∂μ) ∂μ‖ ≤ _
  simp_rw [hR]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hEb (x : Pos) : ‖E x‖≤F*r^(3-2:ℝ) := by simpa using hEj 0 (by omega) x
  have hHb (x : Pos) : ‖H x‖≤G*r^(3-2:ℝ) := by simpa using hHj 0 (by omega) x
  have hdom (z : Phase) : ‖⟪b t z,E (position z)⟫_ℝ-H (position z)‖≤(S*F+G)*r^(3-2:ℝ) := by
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul (hb z) (hEb _) (norm_nonneg _) hS))
      (hHb _)).trans_eq (by ring))
  simpa using integral_mono_of_nonneg
    (μ:=μ) (ae_of_all _ (fun _=>norm_nonneg _)) (integrable_const _) (ae_of_all _ hdom)

end RieszChaos.ProofsB
