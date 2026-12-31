module

public import RieszChaos.ProofsB.PolySymbol.PsjFamily
public import RieszChaos.ProofsB.SignCore.CutMicroClosed
public import RieszChaos.ProofsB.CutTransport.CutTransportAll

/-! # The microscopic estimate for polynomial symbols, closed -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The clipped estimate for every trial. -/
theorem psj_clipped : cut_E8a :=
  (cut_micro_canonical cut_good_closed
    (cut_asm_ref_all cut_path_flow_all cut_path_symbol_all
      (fun D hm ha _ he => cut_mix_score_phase_growth D hm ha he)) cut_signed_all
      cut_transport_all).2

/-- For a flat profile, whose score may be unbounded, and a symbol of polynomial growth there are
corrections with the bounds of `lem:micro`. -/
theorem psj_symbol {T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {S : (N : ℕ) → ℝ → Config N → Config N} (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    pse_symbol_at T (fun _ => f) a S :=
  psj_symbol_of_clipped psj_clipped hf ha hS

end RieszChaos.ProofsB
