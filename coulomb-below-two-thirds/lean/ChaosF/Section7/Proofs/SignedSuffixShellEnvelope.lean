module

public import ChaosF.Section7.Proofs.SignedDyadicKernel
public import ChaosF.Section7.Proofs.SignedSuffixKernel
public import ChaosF.Section7.Proofs.TwoVisitSide

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Dyadic envelope of a suffix inverse-cube edge, with the region
outside unit distance estimated by the interval length. -/
theorem signed_suffix_shell_envelope {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (ha : L.I.a ∈ paddedWindow F.E.T pad)
    (hW : Icc L.I.b L.T' ⊆ paddedWindow F.E.T pad)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (K : ℕ)
    (hK : 1/scRf N ≤ (2:ℝ)^K) (z w : Phase) :
    let r := fun k : ℕ => 1/(2:ℝ)^k
    let d := fun t : ℝ => ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖
    ENNReal.ofReal (signedSuffixH F L z w) ≤
      ENNReal.ofReal (charge N*scTau N) *
        (volume (Icc L.I.b L.T') +
          ∑ k ∈ Finset.range (K+1), ENNReal.ofReal (8/(r k)^3) *
            ∫⁻ t in Icc L.I.b L.T', if d t ≤ r k then (1:ℝ≥0∞) else 0) := by
  let r := fun k : ℕ => 1/(2:ℝ)^k
  let I := Icc L.I.b L.T'
  let c := fun t : ℝ => max L.I.b (min t L.T')
  let D := fun t => ‖(F.E.φ (c t) L.I.a z).1-(F.E.φ (c t) L.I.a w).1‖
  have hce (t) (ht : t∈I) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hc (t) : c t∈I := ⟨le_max_left _ _,max_le hL.suffix (min_le_right _ _)⟩
  have hcm : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hφc := visit_flow_continuous_on_clock h.env.flow ha c hcm (fun t => hW (hc t))
  have hz (x : Phase) : Continuous (fun t => (F.E.φ (c t) L.I.a x).1) :=
    (hφc.comp (continuous_const.prodMk continuous_id)).fst
  have hD : Measurable D := ((hz z).sub (hz w)).norm.measurable
  let A := fun k t => if D t ≤ r k then (1:ℝ≥0∞) else 0
  have hA (k) : Measurable (A k) :=
    Measurable.ite (measurableSet_le hD measurable_const) measurable_const measurable_const
  have hqτ : 0 ≤ charge N*scTau N := by unfold charge scTau powScale; positivity
  have hr (k) : 0 < r k := by unfold r; positivity
  let f := fun t => ((scRf N+D t)^3)⁻¹
  have hf (t) : 0 ≤ f t := by unfold f D; positivity
  have hfm : Measurable f := ((measurable_const.add hD).pow_const 3).inv
  have hfi : IntegrableOn f I := by
    have hDc : Continuous D := ((hz z).sub (hz w)).norm
    exact (((continuousOn_const.add hDc.continuousOn).pow 3).inv₀
      (fun _ _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')).integrableOn_Icc
  have hEq :
      signedSuffixH F L z w ≤ charge N*scTau N*∫ t in I, f t := by
    unfold signedSuffixH
    apply (min_le_right _ _).trans_eq
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by simp [f,D,hce t ht])
  refine (ENNReal.ofReal_le_ofReal hEq).trans ?_
  rw [ENNReal.ofReal_mul hqτ,ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let J := Finset.range (K+1)
  have hpoint (t : ℝ) : ENNReal.ofReal (f t) ≤
      1 + ∑ k∈J, ENNReal.ofReal (8/(r k)^3)*A k t := by
    by_cases hd : D t ≤ 1
    · have hK' := signed_dyadic_kernel 3 K (scRf N) 1 (D t) hR hR₁ (norm_nonneg _) hd hK
      have he : f t ≤ ∑ k∈J, if D t ≤ r k then 8/(r k)^3 else 0 := by
        unfold f
        rw [← one_div]
        refine hK'.trans_eq ?_
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        change 2^3*(if D t ≤ r k then 1/(r k)^3 else 0) = _
        split_ifs <;> ring
      refine (ENNReal.ofReal_le_ofReal he).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> positivity)]
      refine (Finset.sum_le_sum (fun k _ => show ENNReal.ofReal
        (if D t ≤ r k then 8/(r k)^3 else 0) ≤ ENNReal.ofReal (8/(r k)^3)*A k t from by
          unfold A
          split_ifs <;> simp)).trans (le_add_self)
    · have hB : f t ≤ 1 := by
        unfold f
        rw [inv_le_one₀ (by positivity)]
        exact one_le_pow₀ (by linarith [lt_of_not_ge hd])
      exact (by simpa using ENNReal.ofReal_le_ofReal hB :
        ENNReal.ofReal (f t) ≤ 1).trans le_self_add
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,one_mul,Measure.restrict_apply_univ,
    lintegral_finsetSum J (f:=fun k t => ENNReal.ofReal (8/(r k)^3)*A k t)
      (fun k _ => measurable_const.mul (hA k))]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [lintegral_const_mul _ (hA k)]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  unfold A D
  rw [hce t ht]

end ChaosF.S7
