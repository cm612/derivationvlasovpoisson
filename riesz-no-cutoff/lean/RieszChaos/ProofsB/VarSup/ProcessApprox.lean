module

public import RieszChaos.ProofsB.VarSup.ProcessFixedBound
public import RieszChaos.ProofsB.VarSup.ProcessErrorCost
public import RieszChaos.ProofsB.VarSup.ProcessMicroLimit
public import RieszChaos.ProofsB.VarSup.ProcessSelf

/-! # Approximation before the first likelihood crossing (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

variable {χ : ℝ → ℝ} {R : ℕ → ℝ}

/-- The two regularization errors in the backward equation.
Only bounds under the time-dependent *product* law are used here. -/
def VarSupRegErrors (D : ∀ r, RegularisedBackwardData α T f χ (R r)) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) T,
    (∀ t ∈ Icc s T, |varSupProcessPairing (D r) s t| ≤ η) ∧
    ∃ b : Config n → ℝ≥0∞, Measurable b ∧
      (∫⁻ z, b z ∂productLaw f s n) ≤ ENNReal.ofReal η ∧
      ∀ z, ∀ t ∈ Icc s T,
        ENNReal.ofReal |pairKernelAverage (backwardQuadraticKernel (D r) s t) z| ≤ b z

private theorem process_tolerance {T ε M : ℝ} (hT : 0 < T) (he : 0 < ε)
    {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 4 ∧
      ENNReal.ofReal T * (ENNReal.ofReal (Real.exp M) * ENNReal.ofReal (5 * η)) /
        ENNReal.ofReal (ε / 2) ≤ δ := by
  have h : Tendsto (fun η : ℝ =>
      ENNReal.ofReal (T * (Real.exp M * (5 * η)) / (ε / 2))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun η : ℝ =>
        ENNReal.ofReal (T * (Real.exp M * (5 * η)) / (ε / 2))) := by
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε / 4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨η,hpos,hsmall,hη⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and
      (hsmall.and (h.eventually_lt_const hd))).exists
  refine ⟨η,hpos,hsmall.le,?_⟩
  rw [ENNReal.ofReal_div_of_pos (half_pos he), ENNReal.ofReal_mul hT.le,
    ENNReal.ofReal_mul (Real.exp_pos M).le] at hη
  exact hη.le

/-- Only the microscopic statement and the two regularization errors are
inputs. The backward remainder is eliminated first at fixed radius. -/
theorem varSup_process_approx (P : VarSupExperiment hf)
    {φ : Fin m → ProcessTest f T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hχ : SmoothCutoff χ) (hR : ∀ r, 0 < R r) (hr : Tendsto R atTop (𝓝[>] 0))
    (D : ∀ r, RegularisedBackwardData α T f χ (R r))
    (herr : VarSupRegErrors D)
    (hmicro : ∃ C : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (P.S N) (C N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (P.S N) (C N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ P.S C N R) atTop)
        (𝓝[>] 0) (𝓝 0)) :
    VarSupQuadApprox f (fun r => varSupRegQuadratic hα hf hχ (hR r) (D r)) X := by
  obtain ⟨C,hsm,hi,hl⟩ := hmicro
  intro M _ ε he δ hd
  obtain ⟨η,hη,hη',hδ⟩ := process_tolerance (M := M) hf.hT he hd
  filter_upwards [herr η hη,varSup_process_micro_limit P.S C hsm hi hl hr hη] with r he' hc
  have hb := Proofs.lemma_backward_error_proof hα.1 hα2 hf hχ (hR r) P.S P.hS (D r)
  filter_upwards [he',hc,hb.eventually_lt_const (ENNReal.ofReal_pos.mpr hη),
    varSup_process_self hα hf hη,eventually_gt_atTop 0] with n hE hC hB hS hn
  refine le_trans (varSup_process_fixed_bound P hx hα hχ (hR r) (D r) hn
    (hsm n _ (hR r)) M he hη' (fun s hs => (hC s hs).1) ?_) hδ
  intro s hs
  refine varSup_process_error_cost hα hf hχ (hR r) (D r) s hs hη (hS s hs)
    ⟨(hi n _ s (hR r) hs).2, (hC s hs).2⟩ (hE s hs).1 (hE s hs).2 ?_
  refine le_trans ?_ hB.le
  exact le_sSup ⟨⟨s,hs⟩,rfl⟩

end RieszChaos.ProofsB
