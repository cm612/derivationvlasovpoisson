module
public import ChaosF.Section4.Proofs.PriceExteriorUniform

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 700000 in
/-- The deterministic envelope works for every array and list; it remains
polynomially bounded even on an exceptional colouring. -/
theorem price_ext_uniform {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N) (hh : 0<I.h)
    (hbig : 32+2*Cf≤(N:ℝ)) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (hRN : (N:ℝ)⁻¹≤R) (he : 0<E.ε N) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) :
    (∀ (i : Fin N),∀ (t : ℝ) (_ : t∈Set.Icc I.a I.b), ‖I.extImp E χ R back Z S t i‖≤priceExtS I E χ R back S Z i) ∧
    (∀ (i : Fin N),priceExtS I E χ R back S Z i≤2*(N:ℝ)^5*I.h) := by
  obtain ⟨ha,hb,htime,hlen⟩ := price_step_ends ht back
  let Y := priceExtRow I E χ R back S Z
  let s := I.from' back
  let t := I.to' back
  let M := (N:ℝ)^5
  have hM : 0≤M := by unfold M; positivity
  have hm (i : Fin N) : Measurable (fun v => Y v i) := by
    unfold Y priceExtRow Step.path
    exact ro_row_meas hχ hE.cut hE.data hE.flow ha hb (d:=R) he Z S i
  have hbnd (v : ℝ) (i : Fin N) : ‖Y v i‖≤M :=
    price_ext_row_bound I E hE ht hN hbig χ hχ R hR hRN he back S Z i v

  have H := price_dyad_uniform Y M s t I.h (iu_n N) hh hlen hM hm hbnd
  refine ⟨?_,?_⟩
  · intro i v hv
    have heq := price_ext_imp_eq I E χ ht R back S Z i v hv
    rw [heq]
    change ‖impulseVec I.h s v (fun u => Y u i)‖ ≤ priceDyadS Y M s t (iu_n N) i
    exact H.1 i v (htime.symm ▸ hv)
  · intro i
    change priceDyadS Y M s t (iu_n N) i ≤ 2*M*I.h
    exact H.2 i

end ChaosF.Proofs
