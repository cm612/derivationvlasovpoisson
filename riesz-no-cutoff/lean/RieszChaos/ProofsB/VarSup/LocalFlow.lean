module

public import RieszChaos.ProofsB.VarSup.OpFlow
public import RieszChaos.ProofsB.VarSup.Integrate

/-! # The operator flow for a nonempty profile interval -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Proofs

set_option maxHeartbeats 200000 in
private theorem varSup_local_flow_bounded {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 ≤ T + 1) (D : LinearisedPropagatorData α T f) :
    ∃ (A : ℝ → VarSupOp (vlasovMeasure f 0)) (M : ℝ), Continuous A ∧
      (∀ r, ‖A r‖ ≤ M) ∧ (∀ t ∈ profileTimeInterval T, A t = D.Tfam t) ∧
      ∀ t ∈ profileTimeInterval T, D.Ufam t 0 = pr_U A t 0 := by
  let H := Lp ℝ 2 (vlasovMeasure f 0)
  let A : ℝ → H →L[ℝ] H := fun r => D.Tfam (projIcc 0 (T+1) hT r)
  have ha : Continuous A :=
    D.T_continuous.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun r => (projIcc 0 (T+1) hT r).2)
  have heq (r : ℝ) (hr : r ∈ profileTimeInterval T) : A r = D.Tfam r := by
    simp [A, projIcc_of_mem hT hr]
  obtain ⟨M, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  have hM (r : ℝ) : ‖A r‖ ≤ M := hM₀ _ (projIcc 0 (T+1) hT r).2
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
  refine ⟨A, M, ha, hM, heq, ?_⟩
  intro t ht
  exact D.propagator.unique hUp D.T_continuous 0 ⟨le_rfl, hT⟩ t ht

/-- Extend the generator continuously to all times while preserving the
propagator on the profile interval. -/
theorem varSup_local_flow_solution {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 ≤ T + 1) (D : LinearisedPropagatorData α T f) :
    ∃ A : ℝ → VarSupOp (vlasovMeasure f 0), Continuous A ∧
      (∀ t ∈ profileTimeInterval T, A t = D.Tfam t) ∧
      ∀ t ∈ profileTimeInterval T, D.Ufam t 0 = pr_U A t 0 := by
  obtain ⟨A, _, ha, _, heq, hU⟩ := varSup_local_flow_bounded hT D
  exact ⟨A, ha, heq, hU⟩

set_option maxHeartbeats 200000 in
/-- The propagator has an absolutely convergent Dyson expansion throughout
the profile interval. -/
theorem varSup_local_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hT : 0 ≤ T + 1) (D : LinearisedPropagatorData α T f) :
    let H := Lp ℝ 2 (vlasovMeasure f 0)
    ∃ A : ℝ → H →L[ℝ] H, Continuous A ∧
      (∀ t ∈ profileTimeInterval T, A t = D.Tfam t) ∧
      ∀ t ∈ profileTimeInterval T,
        (Summable (fun n : ℕ => ‖pr_dyson A 0 (n+1) t‖)) ∧
          D.Ufam t 0 = 1 + ∑' n : ℕ, pr_dyson A 0 (n+1) t := by
  intro H
  obtain ⟨A, M, ha, hM, heq, hU⟩ := varSup_local_flow_bounded hT D
  refine ⟨A, ha, heq, ?_⟩
  intro t ht
  have hsum : Summable fun n : ℕ => ‖pr_dyson A 0 n t‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun n : ℕ => ‖(1 : H →L[ℝ] H)‖ * ((M * |t - 0|)^n / n.factorial))
    · intro n
      simpa [mul_div_assoc] using pr_dyson_norm_le ha hM 0 n t
    · exact (Real.summable_pow_div_factorial _).mul_left _
  refine ⟨(summable_nat_add_iff 1).mpr hsum, ?_⟩
  rw [hU t ht, pr_U, (pr_dyson_summable ha hM 0 t).tsum_eq_zero_add]
  rfl

end RieszChaos.ProofsB
