module

public import ChaosF.Section7.Proofs.SignedDyadicKernel
public import ChaosF.Section7.Proofs.SignedPhysicalOccupation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Dyadic inverse-cube weight on any physical-time interval.
This is used on both sides of the short step for the full restoration edge. -/
theorem signed_cube_shell_envelope {T pad : ℝ} {f₀ : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f₀ φ)
    {a b c : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c)
    (hW : Icc b c ⊆ paddedWindow T pad)
    (R Q : ℝ) (hQ : 0 ≤ Q) (hR : 0 < R) (hR₁ : R ≤ 1) (K : ℕ)
    (hK : 1/R ≤ (2:ℝ)^K) (z w : Phase) :
    let r := fun k : ℕ => 1/(2:ℝ)^k
    ENNReal.ofReal (Q*∫ t in Icc b c, ((R+‖(φ t a z).1-(φ t a w).1‖)^3)⁻¹) ≤
      ENNReal.ofReal Q *
        (volume (Icc b c) +
          ∑ k ∈ Finset.range (K+1), ENNReal.ofReal (8/(r k)^3) *
            signedOcc φ a b c w (r k) z) := by
  unfold signedOcc
  let r := fun k : ℕ => 1/(2:ℝ)^k
  let I := Icc b c
  let cl := fun t : ℝ => max b (min t c)
  let D := fun t => ‖(φ (cl t) a z).1-(φ (cl t) a w).1‖
  have hce (t) (ht : t∈I) : cl t=t := by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hc (t) : cl t∈I := ⟨le_max_left _ _,max_le hbc (min_le_right _ _)⟩
  have hcm : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hφc := visit_flow_continuous_on_clock hφ ha cl hcm (fun t => hW (hc t))
  have hz (x : Phase) : Continuous (fun t => (φ (cl t) a x).1) :=
    (hφc.comp (continuous_const.prodMk continuous_id)).fst
  have hD : Measurable D := ((hz z).sub (hz w)).norm.measurable
  let A := fun k t => if D t ≤ r k then (1:ℝ≥0∞) else 0
  have hA (k) : Measurable (A k) :=
    Measurable.ite (measurableSet_le hD measurable_const) measurable_const measurable_const
  have hr (k) : 0 < r k := by unfold r; positivity
  let f := fun t => ((R+D t)^3)⁻¹
  have hf (t) : 0 ≤ f t := by unfold f D; positivity
  have hfm : Measurable f := ((measurable_const.add hD).pow_const 3).inv
  have hfi : IntegrableOn f I := by
    have hDc : Continuous D := ((hz z).sub (hz w)).norm
    exact (((continuousOn_const.add hDc.continuousOn).pow 3).inv₀
      (fun _ _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne')).integrableOn_Icc
  have hEq :
      (∫ t in I, ((R+‖(φ t a z).1-(φ t a w).1‖)^3)⁻¹) = ∫ t in I, f t := by
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by simp [f,D,hce t ht])
  rw [hEq,ENNReal.ofReal_mul hQ,ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf)]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let J := Finset.range (K+1)
  have hpoint (t : ℝ) : ENNReal.ofReal (f t) ≤
      1 + ∑ k∈J, ENNReal.ofReal (8/(r k)^3)*A k t := by
    by_cases hd : D t ≤ 1
    · have hK' := signed_dyadic_kernel 3 K (R) 1 (D t) hR hR₁ (norm_nonneg _) hd hK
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
