module

public import RieszChaos.Proofs.Propagator

/-! # The Dyson expansion and the linear covariance term -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Proofs
open scoped InnerProduct InnerProductSpace

theorem varSup_op_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedPropagatorData α T f) :
    let H := Lp ℝ 2 (vlasovMeasure f 0)
    ∃ A : ℝ → H →L[ℝ] H, Continuous A ∧
      (∀ t ∈ profileTimeInterval T, A t = D.Tfam t) ∧
      ∀ t ∈ profileTimeInterval T,
        (Summable (fun n : ℕ => ‖pr_dyson A 0 (n+1) t‖)) ∧
          D.Ufam t 0 = 1 + ∑' n : ℕ, pr_dyson A 0 (n+1) t := by
  intro H
  have hab : 0 ≤ T+1 := by linarith [hf.hT]
  let A : ℝ → H →L[ℝ] H := fun r => D.Tfam (projIcc 0 (T+1) hab r)
  have ha : Continuous A :=
    D.T_continuous.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun r => (projIcc 0 (T+1) hab r).2)
  have heq (r : ℝ) (hr : r ∈ profileTimeInterval T) : A r = D.Tfam r := by
    simp [A, projIcc_of_mem hab hr]
  obtain ⟨M, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  have hM (r : ℝ) : ‖A r‖ ≤ M := hM₀ _ (projIcc 0 (T+1) hab r).2
  let U (t s : ℝ) := pr_U A t s
  have hUc (s : ℝ) : Continuous fun r => U r s :=
    continuous_iff_continuousAt.mpr fun r => (pr_W_hasDerivAt ha hM s r).continuousAt
  have hUi (s t : ℝ) (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
      (x : H) : IntervalIntegrable (fun r => D.Tfam r (U r s x)) volume s t := by
    have hc : Continuous (fun r => A r (U r s x)) := ha.clm_apply ((hUc s).clm_apply continuous_const)
    refine (hc.intervalIntegrable s t).congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
    change A r (U r s x) = D.Tfam r (U r s x)
    rw [heq r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))]
  have hUp : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f D.Φ) D.Tfam U := by
    refine ⟨fun s _ => pr_U_self A s, fun t _ s _ r _ => pr_U_comp ha hM t s r,
      ?_, fun s hs t ht x => hUi s t hs ht x, D.propagator.represents⟩
    intro s hs t ht x
    have hprod : IntervalIntegrable (fun r => A r * U r s) volume s t :=
      (ha.mul (hUc s)).intervalIntegrable s t
    calc
      U t s x = (1 - ∫ r in s..t, A r * U r s) x := by
        exact congrArg (fun L : H →L[ℝ] H => L x) (pr_U_integral_eq ha hM s t)
      _ = x - ∫ r in s..t, A r (U r s x) := by
        change x - (∫ r in s..t, A r * U r s) x = _
        have he : (∫ r in s..t, A r * U r s) x = ∫ r in s..t, A r (U r s x) :=
          ((ContinuousLinearMap.apply ℝ H x).intervalIntegral_comp_comm hprod).symm
        rw [he]
      _ = x - ∫ r in s..t, D.Tfam r (U r s x) := by
        congr 1
        exact intervalIntegral.integral_congr fun r hr => by
          rw [heq r (uIcc_subset_Icc hs ht hr)]
  refine ⟨A, ha, heq, ?_⟩
  intro t ht
  have hsum : Summable fun n : ℕ => ‖pr_dyson A 0 n t‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun n : ℕ => ‖(1 : H →L[ℝ] H)‖ * ((M*|t-0|)^n / n.factorial))
    · intro n
      simpa [mul_div_assoc] using pr_dyson_norm_le ha hM 0 n t
    · exact (Real.summable_pow_div_factorial _).mul_left _
  refine ⟨(summable_nat_add_iff 1).mpr hsum, ?_⟩
  have hz : (0:ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hab⟩
  calc
    D.Ufam t 0 = U t 0 := D.propagator.unique hUp D.T_continuous 0 hz t ht
    _ = _ := by
      unfold U pr_U
      rw [(pr_dyson_summable ha hM 0 t).tsum_eq_zero_add]
      rfl

theorem varSup_op_first {μ : Measure Phase} [IsFiniteMeasure μ]
    (A T : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {t : ℝ}
    (ht : 0 ≤ t) (ha : Continuous A) (heq : ∀ s ∈ Icc 0 t, A s = T s) :
    let B := pr_dyson A 0 1 t
    B + B† = -J_t T t := by
  intro B
  let H := Lp ℝ 2 μ
  let adj : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] H) :=
    ContinuousLinearMap.adjoint.toLinearIsometry
  have hb : B = -(∫ s in (0:ℝ)..t, A s) := by
    simp [B, pr_dyson]
  have hadj : (∫ s in (0:ℝ)..t, A s)† = ∫ s in (0:ℝ)..t, (A s)† :=
    (adj.intervalIntegral_comp_comm A).symm
  have hJ : J_t A t = J_t T t := by
    unfold J_t
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    simp only [b_s, heq r hr]
  rw [hb, show (-(∫ s in (0:ℝ)..t, A s))† = -((∫ s in (0:ℝ)..t, A s)†) from adj.map_neg _,
    hadj, ← neg_add, ← hJ]
  unfold J_t b_s
  have hi : IntervalIntegrable (fun s => (A s)†) volume 0 t :=
    (ContinuousLinearMap.adjoint.continuous.comp ha).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) hi]

end RieszChaos.ProofsB
