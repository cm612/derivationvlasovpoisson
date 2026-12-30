module

public import RieszChaos.ProofsB.VarSup.LossExpansion

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 480000 in
private theorem varSup_shift_op_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    let μ := vlasovMeasure f 0
    ∃ A : ℝ → VarSupOp μ, Continuous A ∧
      (∀ r, s+r ∈ profileTimeInterval T → A r = D.Tfam (s+r)) ∧
      Summable (fun n : ℕ => ‖pr_dyson A 0 (n+1) (t-s)‖) ∧
      D.Ufam t s = 1 + ∑' n : ℕ, pr_dyson A 0 (n+1) (t-s) := by
  intro μ
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let H := Lp ℝ 2 μ
  have hab : 0 ≤ T+1 := by linarith [hf.hT]
  let A₀ : ℝ → VarSupOp μ := fun r => D.Tfam (projIcc 0 (T+1) hab r)
  have hA₀ : Continuous A₀ :=
    D.T_continuous.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun r => (projIcc 0 (T+1) hab r).2)
  have heq (r : ℝ) (hr : r ∈ profileTimeInterval T) : A₀ r = D.Tfam r := by
    simp [A₀, projIcc_of_mem hab hr]
  obtain ⟨M, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  have hM (r : ℝ) : ‖A₀ r‖ ≤ M := hM₀ _ (projIcc 0 (T+1) hab r).2
  let U (r a : ℝ) := pr_U A₀ r a
  have hUc (a : ℝ) : Continuous fun r => U r a :=
    continuous_iff_continuousAt.mpr fun r => (pr_W_hasDerivAt hA₀ hM a r).continuousAt
  have hUp : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f D.Φ) D.Tfam U := by
    refine ⟨fun a _ => pr_U_self A₀ a, fun b _ a _ r _ => pr_U_comp hA₀ hM b a r,
      ?_, ?_, D.propagator.represents⟩
    · intro a ha b hb x
      have hi : IntervalIntegrable (fun r => A₀ r * U r a) volume a b :=
        (hA₀.mul (hUc a)).intervalIntegrable a b
      calc
        U b a x = (1 - ∫ r in a..b, A₀ r * U r a) x :=
          congrArg (fun L : VarSupOp μ => L x) (pr_U_integral_eq hA₀ hM a b)
        _ = x - ∫ r in a..b, A₀ r (U r a x) := by
          change x - (∫ r in a..b, A₀ r * U r a) x = _
          have happly : (∫ r in a..b, A₀ r * U r a) x = ∫ r in a..b, A₀ r (U r a x) :=
            ((ContinuousLinearMap.apply ℝ H x).intervalIntegral_comp_comm hi).symm
          rw [happly]
        _ = x - ∫ r in a..b, D.Tfam r (U r a x) := by
          congr 1
          exact intervalIntegral.integral_congr fun r hr =>
            congrArg (fun L : VarSupOp μ => L (U r a x)) (heq r (uIcc_subset_Icc ha hb hr))
    · intro a ha b hb x
      have hc := hA₀.clm_apply ((hUc a).clm_apply (continuous_const (y := x)))
      refine (hc.intervalIntegrable a b).congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
      exact congrArg (fun L : VarSupOp μ => L (U r a x))
        (heq r (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hr)))
  have hprofile {r : ℝ} (hr : r ∈ Icc 0 T) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  have hU : D.Ufam t s = U t s :=
    D.propagator.unique hUp D.T_continuous s (hprofile hs) t (hprofile ht)
  let A (r : ℝ) : VarSupOp μ := A₀ (s+r)
  have hA : Continuous A := hA₀.comp (continuous_const.add continuous_id)
  have hshift (n : ℕ) (r : ℝ) : pr_dyson A 0 n r = pr_dyson A₀ s n (s+r) := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih =>
      simp only [pr_dyson, A, ih]
      have h := intervalIntegral.integral_comp_add_left
        (a := (0 : ℝ)) (b := r) (fun u => A₀ u * pr_dyson A₀ s n u) s
      exact congrArg Neg.neg (by simpa only [add_zero] using h)
  have hM' (r : ℝ) : ‖A r‖ ≤ M := hM (s+r)
  have hsum : Summable fun n : ℕ => ‖pr_dyson A 0 n (t-s)‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f := fun n : ℕ => ‖(1 : VarSupOp μ)‖ * ((M*|t-s-0|)^n / n.factorial))
    · intro n
      simpa [mul_div_assoc] using pr_dyson_norm_le hA hM' 0 n (t-s)
    · exact (Real.summable_pow_div_factorial _).mul_left _
  have hseries : D.Ufam t s = 1 + ∑' n : ℕ, pr_dyson A 0 (n+1) (t-s) := by
    rw [hU]
    change (∑' n : ℕ, pr_dyson A₀ s n t) = _
    have he (n : ℕ) : pr_dyson A₀ s n t = pr_dyson A 0 n (t-s) := by
      simpa only [show s + (t-s) = t by ring] using (hshift n (t-s)).symm
    simp_rw [he]
    rw [(pr_dyson_summable hA hM' 0 (t-s)).tsum_eq_zero_add]
    rfl
  exact ⟨A, hA, fun r hr => heq (s+r) hr, (summable_nat_add_iff 1).mpr hsum, hseries⟩

private theorem varSup_shift_meas {K : ℝ → Phase → Phase → ℝ}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2)) (s : ℝ) :
    Measurable (fun p : ℝ × Phase × Phase => K (s+p.1) p.2.1 p.2.2) :=
  hm.comp (show Measurable (fun p : ℝ × Phase × Phase => (s+p.1, p.2)) from
    (measurable_const.add measurable_fst).prodMk measurable_snd)

set_option maxHeartbeats 480000 in
/-- At a general starting time, each positive-degree Dyson term is represented
by the signed kernel with its time parameter translated to that starting time. -/
theorem varSup_shift_expansion {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (D : LinearisedData α T f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    let μ := vlasovMeasure f 0
    let K := fun u => varSupGenerator α T f D.Φ (s+u)
    ∃ B : ℕ → VarSupOp μ, Summable (fun n => ‖B n‖) ∧
      D.Ufam t s = 1 + ∑' n, B n ∧
      ∀ n, (∃ R, VarSupUniform μ (varSupSignedDyson μ K n (t-s)) R) ∧
        RepresentsIntegralOperator (varSupSignedDyson μ K n (t-s)) (B n) := by
  dsimp only
  let K (u : ℝ) := varSupGenerator α T f D.Φ (s+u)
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨A, hA, heq, hsum, hseries⟩ := varSup_shift_op_flow hf D hs ht
  have hprofile {r : ℝ} (hr : r ∈ Icc 0 T) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  refine ⟨fun n => pr_dyson A 0 (n+1) (t-s), hsum, hseries, ?_⟩
  intro n
  obtain ⟨R, _, hu⟩ := varSup_loss_uniform hf hα D
  have hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) :=
    varSup_shift_meas (K := varSupGenerator α T f D.Φ) (varSupGenerator_meas hf D.frame hα) s
  have hKR (r : ℝ) (hr : r ∈ Icc 0 (t-s)) :
      VarSupUniform (vlasovMeasure f 0) (K r) R ∧ RepresentsIntegralOperator (K r) (-A r) := by
    have hi : s+r ∈ profileTimeInterval T :=
      hprofile ⟨by linarith [hs.1, hr.1], by linarith [ht.2, hr.2]⟩
    rw [heq r hi]
    exact (hu _ hi).2
  obtain ⟨S, hS⟩ := varSup_dyson_rep (μ := vlasovMeasure f 0) (δ := t-s) (R := R)
    A K hA hm hKR n
  obtain ⟨hS₁, hS₂⟩ := hS (t-s) ⟨sub_nonneg.mpr hst, le_rfl⟩
  exact ⟨⟨S, hS₁⟩, hS₂⟩

end RieszChaos.ProofsB
