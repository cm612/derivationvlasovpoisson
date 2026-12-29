module

public import RieszChaos.ProofsB.VarSup.ProcessKernel

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The finite spectral kernel is measurable, square-integrable on the
product law, and separately centered with integrable sections. -/
theorem varSup_process_kernel_l2 (P : VarSupExperiment hf)
    (t : processTimeInterval T) (k : ℕ) :
    let μ := vlasovMeasure f 0
    let H := varSupProcKernel P t k
    Measurable (Function.uncurry H) ∧ MemLp (Function.uncurry H) 2 (μ.prod μ) ∧
      IsSeparatelyCentred μ H ∧
      ∀ x, Integrable (H x) μ ∧ Integrable (fun y => H y x) μ := by
  intro μ H
  let _ : IsFiniteMeasure μ := P.D.finiteMeasure
  let res := varSupProcessRes P t
  let F := thresholdFinset res k
  let K (i : res.ι) (z : Phase × Phase) := res.lam i * (res.b i z.1 * res.b i z.2)
  have hmeas (i : res.ι) : Measurable (K i) := by
    have hb := (Lp.stronglyMeasurable (res.b i)).measurable
    exact measurable_const.mul ((hb.comp measurable_fst).mul (hb.comp measurable_snd))
  have hLp (i : res.ι) : MemLp (K i) 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq (hmeas i).aestronglyMeasurable).mpr
    have hs : Integrable (fun x => (res.b i x)^2) μ := (Lp.memLp (res.b i)).integrable_sq
    have hp : Integrable (fun z : Phase × Phase => (res.b i z.1)^2 * (res.b i z.2)^2)
        (μ.prod μ) := hs.mul_prod hs
    simpa only [K, mul_pow] using hp.const_mul (res.lam i ^ 2)
  have hi (i : res.ι) : Integrable (fun y => res.b i y) μ :=
    (Lp.memLp (res.b i)).integrable one_le_two
  have hrowTerm (x : Phase) (i : res.ι) : Integrable (fun y => K i (x,y)) μ := by
    simpa only [K, mul_assoc] using (hi i).const_mul (res.lam i * res.b i x)
  have hrow (x : Phase) : Integrable (H x) μ :=
    integrable_finsetSum F (fun i _ => hrowTerm x i)
  have hsymm (x y : Phase) : H y x = H x y := by
    change (∑ i ∈ F, K i (y,x)) = ∑ i ∈ F, K i (x,y)
    exact Finset.sum_congr rfl fun i _ => by simp only [K, mul_comm (res.b i y) (res.b i x)]
  have hmean (i : res.ι) (hiF : i ∈ F) : (∫ y, res.b i y ∂μ) = 0 := by
    rw [← integralCLM₂_apply]
    exact varSup_process_b_centred P t k i hiF
  have hleft (x : Phase) : (∫ y, H x y ∂μ) = 0 := by
    change (∫ y, ∑ i ∈ F, K i (x,y) ∂μ) = 0
    rw [integral_finsetSum F (fun i _ => hrowTerm x i)]
    apply Finset.sum_eq_zero
    intro i hiF
    simp only [K, mul_assoc, integral_const_mul, hmean i hiF, mul_zero]
  refine ⟨Finset.measurable_sum F (fun i _ => hmeas i),
    memLp_finsetSum F (fun i _ => hLp i), ⟨hleft, ?_⟩, fun x => ⟨hrow x, ?_⟩⟩
  · intro x
    simpa only [hsymm] using hleft x
  · simpa only [hsymm] using hrow x

end RieszChaos.ProofsB
