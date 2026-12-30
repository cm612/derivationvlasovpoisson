module

public import RieszChaos.ProofsB.Cut.TreeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

/-- Integrate one coordinate per moving vertex, deepest vertices first.
An edge cost may depend on arbitrary strictly shallower variables. -/
theorem cut_forest_velocity {ι X : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [Nonempty X] (ν : Measure X) [SigmaFinite ν]
    (d : ι → ℕ) (w : ι → (ι → X) → ℝ≥0∞) (hw : ∀ a, Measurable (w a))
    (hdep : ∀ a b, a ≠ b → d b ≤ d a → ∀ x v, w b (update x a v) = w b x)
    (K : ι → ℝ≥0∞) (hmass : ∀ a x, (∫⁻ v, w a (update x a v) ∂ν) ≤ K a) :
    (∫⁻ x, ∏ a, w a x ∂Measure.pi fun _ => ν) ≤ ∏ a, K a := by
  let z : ι → X := fun _ => Classical.choice (inferInstance : Nonempty X)
  let μ := fun _ : ι => ν
  have H (s : Finset ι) : lmarginal μ s (fun x => ∏ a ∈ s, w a x) z ≤ ∏ a ∈ s, K a := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hs
      · simp
      obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s d hs
      let t := s.erase a
      have ht : t ⊂ s := Finset.erase_ssubset ha
      have hne : a ∉ t := Finset.notMem_erase a s
      have hm : Measurable (fun x => ∏ b ∈ s, w b x) :=
        Finset.measurable_fun_prod _ fun b _ => hw b
      have hm' : Measurable (fun x => ∏ b ∈ t, w b x) :=
        Finset.measurable_fun_prod _ fun b _ => hw b
      have hstep (x : ι → X) : (∫⁻ v, ∏ b ∈ s, w b (update x a v) ∂ν) ≤
          K a * ∏ b ∈ t, w b x := by
        have he (v) : (∏ b ∈ s, w b (update x a v)) =
            w a (update x a v) * ∏ b ∈ t, w b x := by
          rw [← Finset.mul_prod_erase s _ ha]
          refine congrArg (_ * ·) (Finset.prod_congr rfl fun b hb => ?_)
          exact hdep a b (Finset.mem_erase.mp hb).1.symm
            (hmax b (Finset.mem_erase.mp hb).2) x v
        have hm0 : Measurable (fun v => w a (update x a v)) := (hw a).comp (measurable_update x)
        simp_rw [he]
        rw [lintegral_mul_const _ hm0]
        exact mul_le_mul' (hmass a x) le_rfl
      rw [lmarginal_erase' _ hm ha,← Finset.mul_prod_erase s K ha]
      refine (lmarginal_mono hstep z).trans ?_
      refine le_trans (b := K a * lmarginal μ t (fun x => ∏ b ∈ t, w b x) z) ?_
        (mul_le_mul' le_rfl (ih t ht))
      unfold lmarginal
      exact (lintegral_const_mul _ (hm'.comp (measurable_updateFinset (x := z)))).le
  rw [lintegral_eq_lmarginal_univ z]
  exact H _

end RieszChaos.ProofsB
