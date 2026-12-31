module

public import RieszChaos.ProofsB.Cut.SymbolFieldTime
public import RieszChaos.ProofsB.Cut.SymbolTimeJet
public import RieszChaos.ProofsB.MshPair

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

noncomputable def cut_symbol_observable (α T : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x : Pos) (u : ℝ) (v : Pos) :=
  cut_symbol_marginal_field α χ r f a (micClamp T (s+u))
    (Φ (micClamp T (s+u)) s (x,v)).1

theorem cut_symbol_observable_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r)
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : Pos) :
    Continuous (Function.uncurry
      (cut_symbol_observable α T χ r f (mthree_truncated_symbol χ R a) Φ s x)) := by
  let t := fun p : ℝ × Pos => micClamp T (s+p.1)
  have ht : Continuous t := (micClamp_continuous T).comp (continuous_const.add continuous_fst)
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hX : Continuous (fun p : ℝ × Pos => Φ (t p) s (x,p.2)) :=
    (msh_Phi3_continuousOn hΦ).comp_continuous
      (ht.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
      (fun p => ⟨micClamp_mem hf.hT _,hs',mem_univ _⟩)
  exact (cut_symbol_field_continuous hf ha hχ hR hr).comp_continuous (ht.prodMk hX.fst)
    (fun p => ⟨micClamp_mem hf.hT _,mem_univ _⟩)

end RieszChaos.ProofsB
