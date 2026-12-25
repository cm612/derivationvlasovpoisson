module
public import ChaosF.Section6.Proofs.CurrentSignedFinal
public import ChaosF.Section7.Proofs.CurReceiverRoot
public import ChaosF.Section7.Proofs.CurCapRoot

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7

theorem current_receiver_input_proof : CurrentReceiverInput := by
  intro P Bs T pad Cf cf hP χ hχ a ha Cl ml
  obtain ⟨C,hC,m,N₀,h⟩ := cur_receivers_proof P hP χ hχ Bs T pad Cf cf a ha Cl ml
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L hN hF hL hI
  obtain ⟨G,hG,hg⟩ := h F N L hN hF hL hI
  refine ⟨G,hG,?_⟩
  intro Zh hZh
  obtain ⟨O,hO,ho⟩ := hg Zh hZh
  exact ⟨O,hO,fun i hi=>(ho i hi).1⟩

theorem current_cap_input_proof : CurrentCapInput := by
  intro P Bs T pad Cf cf hP χ hχ C m
  exact cur_cap_proof P hP χ hχ Bs T pad Cf cf C m

/-- Full protected version of the frozen Section 7 current signed
node, with the receiver and cap nodes discharged by P's proofs. -/
theorem current_signed_proof : CurrentProtectedSignedInput :=
  current_protected_signed_proof current_receiver_input_proof current_cap_input_proof
end ChaosF.Proofs
