module

public import RieszChaos.ProofsB.Cut.ForestJoint

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

/-- The velocity tests of all seed triangles are left unchanged while
integrating the other vertices in decreasing order of depth. -/
theorem cut_tube_peel {ι X : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (d : ι → ℕ) (w : ι → (ι → X) → ℝ≥0∞)
    (hw : ∀ a, Measurable (w a))
    (hdep : ∀ a b, a ≠ b → d b ≤ d a → ∀ x v, w b (update x a v) = w b x)
    (R : Finset ι) (Q : (ι → X) → ℝ≥0∞) (hQ : Measurable Q)
    (hfix : ∀ a ∉ R, ∀ x v, Q (update x a v) = Q x)
    (K : ι → ℝ≥0∞) (hmass : ∀ a ∉ R, ∀ x, (∫⁻ v, w a (update x a v) ∂ν) ≤ K a)
    (z : ι → X) (s : Finset ι) (hs : Disjoint s R) :
    lmarginal (fun _ => ν) (s ∪ R) (fun x => Q x * ∏ a ∈ s, w a x) z ≤
      (∏ a ∈ s, K a) * lmarginal (fun _ => ν) R Q z := by
  let μ := fun _ : ι => ν
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s d hne
    have har := Finset.disjoint_left.mp hs ha
    let t := s.erase a
    have ht : t ⊂ s := Finset.erase_ssubset ha
    have hd : Disjoint t R := hs.mono_left ht.1
    have hm : Measurable (fun x => Q x * ∏ b ∈ s, w b x) :=
      hQ.mul (Finset.measurable_fun_prod _ fun b _ => hw b)
    have hm' : Measurable (fun x => Q x * ∏ b ∈ t, w b x) :=
      hQ.mul (Finset.measurable_fun_prod _ fun b _ => hw b)
    have hstep (x : ι → X) : (∫⁻ v, Q (update x a v) *
        ∏ b ∈ s, w b (update x a v) ∂ν) ≤ K a * (Q x * ∏ b ∈ t, w b x) := by
      have he (v) : Q (update x a v) * (∏ b ∈ s, w b (update x a v)) =
          w a (update x a v) * (Q x * ∏ b ∈ t, w b x) := by
        rw [hfix a har,← Finset.mul_prod_erase s _ ha,mul_left_comm]
        refine congrArg (_ * ·) (congrArg (Q x * ·) (Finset.prod_congr rfl fun b hb => ?_))
        exact hdep a b (Finset.mem_erase.mp hb).1.symm
          (hmax b (Finset.mem_erase.mp hb).2) x v
      have hm0 : Measurable (fun v => w a (update x a v)) := (hw a).comp (measurable_update x)
      simp_rw [he]
      rw [lintegral_mul_const _ hm0]
      exact mul_le_mul' (hmass a har x) le_rfl
    have hu : (s ∪ R).erase a = t ∪ R := by
      ext b
      by_cases he : b = a
      · simp [he,har,t]
      simp [he,t]
    rw [lmarginal_erase' _ hm (Finset.mem_union_left R ha),hu,← Finset.mul_prod_erase s K ha,
      mul_assoc]
    refine (lmarginal_mono hstep z).trans ?_
    refine le_trans (b := K a * lmarginal μ (t ∪ R) (fun x => Q x * ∏ b ∈ t, w b x) z)
      ?_ (mul_le_mul' le_rfl (ih t ht hd))
    unfold lmarginal
    exact (lintegral_const_mul _ (hm'.comp (measurable_updateFinset (x := z)))).le

end RieszChaos.ProofsB
