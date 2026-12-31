module

public import RieszChaos.ProofsB.Cut.TubeSeeds

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def cut_tube_leaves (e : κ × Bool ↪ ι) : Finset ι :=
  Finset.univ \ cut_tube_slots e Finset.univ

theorem cut_tube_velocity {X : Type} [MeasurableSpace X] [Nonempty X]
    (ν : Measure X) [SigmaFinite ν] (d : ι → ℕ) (w : ι → (ι → X) → ℝ≥0∞)
    (hw : ∀ a, Measurable (w a))
    (hdep : ∀ a b, a ≠ b → d b ≤ d a → ∀ x v, w b (update x a v) = w b x)
    (e : κ × Bool ↪ ι) (B : κ → X × X → ℝ≥0∞) (hB : ∀ a, Measurable (B a))
    (K : κ → ℝ≥0∞) (hK : ∀ a, (∫⁻ p, B a p ∂ν.prod ν) ≤ K a)
    (L : ι → ℝ≥0∞) (hL : ∀ a ∈ cut_tube_leaves e, ∀ x, (∫⁻ v, w a (update x a v) ∂ν) ≤ L a) :
    (∫⁻ x, (∏ a, B a (x (e (a,false)),x (e (a,true)))) * ∏ b ∈ cut_tube_leaves e, w b x
      ∂Measure.pi fun _ => ν) ≤ (∏ b ∈ cut_tube_leaves e, L b) * ∏ a, K a := by
  let R := cut_tube_slots e Finset.univ
  let Q := fun x : ι → X => ∏ a, B a (x (e (a,false)),x (e (a,true)))
  have hQ : Measurable Q := Finset.measurable_fun_prod _ fun a _ =>
    (hB a).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hfix (b) (hb : b ∉ R) (x : ι → X) (v) : Q (update x b v) = Q x := by
    have hn (a : κ) (c : Bool) : e (a,c) ≠ b := by
      intro he
      exact hb (he ▸ (cut_tube_mem e Finset.univ a c).mpr (Finset.mem_univ a))
    simp only [Q,update_of_ne (hn _ _)]
  let z : ι → X := fun _ => Classical.choice (inferInstance : Nonempty X)
  have he : cut_tube_leaves e ∪ R = Finset.univ := by
    exact Finset.sdiff_union_of_subset (Finset.subset_univ R)
  have hh := cut_tube_peel ν d w hw hdep R Q hQ hfix L
    (fun a ha => hL a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,ha⟩)) z (cut_tube_leaves e)
    Finset.sdiff_disjoint
  rw [he] at hh
  rw [lintegral_eq_lmarginal_univ z]
  exact hh.trans (mul_le_mul' le_rfl (cut_tube_seeds ν e B hB K hK z Finset.univ))

end RieszChaos.ProofsB
