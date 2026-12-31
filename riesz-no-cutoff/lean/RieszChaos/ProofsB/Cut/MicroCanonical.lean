module

public import RieszChaos.ProofsB.Cut.MicroAssembly
public import RieszChaos.ProofsB.Cut.PathH0tCanonical

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_micro_canonical
    (hgood : cut_forest_mixture cut_mix_good_at)
    (hRef : cut_E1 → cut_E4 → cut_E5 → ∀ D, cut_asm_ref_at D)
    (signed : cut_signed_rows) (transport : cut_transport_rows) :
    cut_E0 ∧ cut_E8a :=
  cut_micro_assembly cut_path_flow_all cut_path_symbol_all
    (fun D hm ha => (cut_path_transport_mixture_canonical D hm ha).2.1)
    (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)
    hgood hRef signed transport

end RieszChaos.ProofsB
