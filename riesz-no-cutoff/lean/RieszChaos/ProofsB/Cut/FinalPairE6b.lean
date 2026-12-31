module

public import RieszChaos.ProofsB.Cut.FinalPair
public import RieszChaos.ProofsB.Cut.AsmGateRows
public import RieszChaos.ProofsB.S11Main02

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_final_pair_e6b (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : ∀ D : CutTrial, cut_asm_e6b_integrability D)
    (hRef : ∀ D : CutTrial, cut_asm_ref_at D)
    (hT : cut_transport_rows) (h1 : cut_E1) (h3 : cut_E3) (h4 : cut_E4)
    (h5 : cut_E5) (h6 : cut_E6a) : cut_E6b :=
  cut_asm_e6b_rows hFlow hSymbol hI hT h3 h6
    (fun D => S11.transcostBound_le_row D.row D.hrow)
    (fun D => cut_asm_gate_rows h4 h5 D (hFlow D) (hSymbol D) (cut_final_pair_raw h1 D))
    hRef
    (fun D n N s hn _ => (cut_final_pair_meas D n N s hn).1)
    (fun D n N s hn _ => (cut_final_pair_meas D n N s hn).2)

end RieszChaos.ProofsB
