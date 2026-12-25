module

public import ChaosF.Section7.Proofs.SignedMeasurable
public import ChaosF.Section6.Proofs.FrozenOffsets

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

attribute [local irreducible] incr shift

theorem signed_restore_frozen_measurable (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (hP : P.Ok) (hχ : RadialCutoff χ) (F : Pred) {N n : ℕ} (L : Restart N)
    {Λ : ℝ} (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (Q : Finset (Fin n)) (e : Fin n) :
    Measurable (fun ω => Xinc F L χ Zh M ξ Q ω e) := by
  let Z (ω : Fin n → Pos × Pos) := shift Zh (freeze M Q e (glue M ξ ω))
  have hZ : Measurable Z := measurable_frozen_shift M Zh ξ Q e
  have hX := signed_incr_measurable P hP Bs T pad Cf cf χ hχ F L h hL (M e).1 (M e).2
  exact hX.comp (measurable_const.prodMk hZ)

end ChaosF.S7
