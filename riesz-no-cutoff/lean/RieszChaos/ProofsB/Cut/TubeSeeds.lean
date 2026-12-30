module

public import RieszChaos.ProofsB.Cut.TubePair

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

def cut_tube_slots (e : κ × Bool ↪ ι) (s : Finset κ) : Finset ι :=
  s.biUnion fun a => {e (a,false),e (a,true)}

theorem cut_tube_mem (e : κ × Bool ↪ ι) (s : Finset κ) (a : κ) (b : Bool) :
    e (a,b) ∈ cut_tube_slots e s ↔ a ∈ s := by
  cases b <;> simp [cut_tube_slots,Finset.mem_biUnion]

theorem cut_tube_seeds {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    (e : κ × Bool ↪ ι) (B : κ → X × X → ℝ≥0∞) (hB : ∀ a, Measurable (B a))
    (K : κ → ℝ≥0∞) (hK : ∀ a, (∫⁻ p, B a p ∂ν.prod ν) ≤ K a)
    (z : ι → X) (s : Finset κ) :
    lmarginal (fun _ => ν) (cut_tube_slots e s)
      (fun x => ∏ a ∈ s, B a (x (e (a,false)), x (e (a,true)))) z ≤ ∏ a ∈ s, K a := by
  classical
  induction s using Finset.induction with
  | empty => simp [cut_tube_slots]
  | @insert a s ha ih =>
    let Q := fun x : ι → X => ∏ b ∈ s, B b (x (e (b,false)),x (e (b,true)))
    have hQ : Measurable Q := Finset.measurable_fun_prod _ fun b _ =>
      (hB b).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hfix (x : ι → X) (u v : X) :
        Q (update (update x (e (a,false)) u) (e (a,true)) v) = Q x := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hba : b ≠ a := by rintro rfl; exact ha hb
      simp [update_apply,hba]
    have he : cut_tube_slots e (insert a s) =
        {e (a,false),e (a,true)} ∪ cut_tube_slots e s := by simp [cut_tube_slots]
    simp only [he,Finset.prod_insert ha]
    exact (cut_tube_pair ν _ _ (by simp : e (a,false) ≠ e (a,true)) (cut_tube_slots e s)
      (by simpa only [cut_tube_mem] using ha) (by simpa only [cut_tube_mem] using ha)
      Q hQ hfix (B a) (hB a) (hK a) z).trans (mul_le_mul' le_rfl ih)

end RieszChaos.ProofsB
