module
public import ChaosF.Section6.Proofs.CurrentInputs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7

/-- Forget the additional row certificate only at the frozen
cur_signed interface. The full current-step assembly retains it. -/
theorem current_signed_of_protected (h : CurrentProtectedSignedInput) :
    CurrentSignedInput := by
  intro P Bs T pad Cf cf hP χ hχ A hA a ha Cl ml
  obtain ⟨m₀,hm₀⟩ := h P Bs T pad Cf cf hP χ hχ A hA a ha Cl ml
  refine ⟨m₀,?_⟩
  intro m₁ hm₁
  obtain ⟨C,c,hC,hc,m,N₀,hN₀⟩ := hm₀ m₁ hm₁
  refine ⟨C,c,hC,hc,m,N₀,?_⟩
  intro F N L hN hF hL hInner
  obtain ⟨G,hGm,hG,Gh,hGhm,hGhb,hGin⟩ := hN₀ F N L hN hF hL hInner
  refine ⟨G,hGm,?_,Gh,hGhm,hGhb,hGin⟩
  intro x hx
  obtain ⟨S,hS,hsub,hsmall,_⟩ := hG x hx
  exact ⟨S,hS,hsub,by simpa only [currentSignedWeight] using hsmall⟩

end ChaosF.Proofs
