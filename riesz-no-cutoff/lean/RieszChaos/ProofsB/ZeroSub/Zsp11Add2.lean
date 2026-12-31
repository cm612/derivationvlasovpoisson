module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Add

/-!
# zsp_11: `beErr` is additive in `Q` (under integrability of the integral pieces)
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

theorem zsp11_beErr_add {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {N : ℕ} {s : ℝ}
    {A B : Phase → Phase → ℝ}
    (hA : ContDiff ℝ 1 (fun p : Phase × Phase => A p.1 p.2))
    (hB : ContDiff ℝ 1 (fun p : Phase × Phase => B p.1 p.2))
    (hAi : Integrable (fun p : Phase × Phase => A p.1 p.2 * linearisedKernel α (F N) s p.1 p.2)
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)))
    (hBi : Integrable (fun p : Phase × Phase => B p.1 p.2 * linearisedKernel α (F N) s p.1 p.2)
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)))
    (Z : Config N)
    (hAr : ∀ j k : Fin N, Integrable
      (fun w : Phase => A (Z j) w * linearisedKernel α (F N) s w (Z k)) (vlasovMeasure (F N) s))
    (hBr : ∀ j k : Fin N, Integrable
      (fun w : Phase => B (Z j) w * linearisedKernel α (F N) s w (Z k)) (vlasovMeasure (F N) s)) :
    beErr α (F N) s (fun p q => A p q + B p q) N Z =
      beErr α (F N) s A N Z + beErr α (F N) s B N Z := by
  have hI : ∫ p : Phase × Phase, (A p.1 p.2 + B p.1 p.2) * linearisedKernel α (F N) s p.1 p.2
      ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) =
      (∫ p : Phase × Phase, A p.1 p.2 * linearisedKernel α (F N) s p.1 p.2
        ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s))) +
      ∫ p : Phase × Phase, B p.1 p.2 * linearisedKernel α (F N) s p.1 p.2
        ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) := by
    simp only [add_mul]
    exact integral_add hAi hBi
  have hR : ∀ j k : Fin N,
      ∫ w : Phase, (A (Z j) w + B (Z j) w) * linearisedKernel α (F N) s w (Z k)
        ∂(vlasovMeasure (F N) s) =
      (∫ w : Phase, A (Z j) w * linearisedKernel α (F N) s w (Z k) ∂(vlasovMeasure (F N) s)) +
      ∫ w : Phase, B (Z j) w * linearisedKernel α (F N) s w (Z k) ∂(vlasovMeasure (F N) s) := by
    intro j k
    simp only [add_mul]
    exact integral_add (hAr j k) (hBr j k)
  unfold beErr
  simp only [zsp11_beG_add hA hB, inner_add_left, hI, hR, zsp11_ite_add,
    Finset.sum_add_distrib, mul_add]
  ring

end RieszChaos.ProofsB
