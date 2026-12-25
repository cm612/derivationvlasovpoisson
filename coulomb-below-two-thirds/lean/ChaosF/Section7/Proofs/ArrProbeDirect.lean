module

public import ChaosF.Section7.Proofs.ArrProbeVolume
public import ChaosF.Section6.Proofs.ProbeEvent

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- The arbitrary-time probe bound for independent offsets on the selected endpoints. -/
theorem arr_probe_direct {F : Pred} {N k : ℕ} (s : ℝ) (Zh : Config N) (M : Fin k → Fin N × Fin N)
    (hM : IsMatching M) (j : Fin k ↪ Fin N) (hj : ∀ e, j e = (M e).1)
    (t r : Fin k → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hsmall : 4 * scTau N + 2 * ((8748 * max 0 (Bs 1) + 364) / gz 1 N +
      6 * Cf * scTau N ^ 2) ≤ 1 / 4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hr : ∀ e, 0 ≤ r e) (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e,
      ‖(F.dz s (Zh - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0))
        (M e).1 (M e).2 (t e)).1‖ ≤ r e} ≤
      ∏ e, ENNReal.ofReal (4 * r e / scRf N) ^ 3 := by
  apply arr_probe_volume s Zh M hM j hj t r P Bs T pad Cf cf h hexp hsmall ht hr hR hτ
  intro ξ p _ u v t' r' ht' hr'
  exact probe_event_volume s Zh M hM ξ p u v t' r' P Bs T pad Cf cf h hexp hsmall ht' hr' hR hτ

end ChaosF.Proofs
