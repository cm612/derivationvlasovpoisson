module

public import RepulsiveChaos.Restart.Shell.Defs
public import RepulsiveChaos.Likelihood.TransportProof

/-! TS8: the shell primitive is symmetric in its two marks.  The centred score is symmetric for every
lag time `s` because the pair score is symmetric (`K` odd) and `centreKernel` is symmetric in its
arguments; no window hypothesis is needed. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Centred score symmetry at every lag time (`K` odd). -/
lemma centredScore_symm_any {T pad C c : ℝ} {f : ℝ → Phase → ℝ} {K : Pos → Pos}
    (hKodd : ∀ x, K (-x) = -K x) (s : ℝ) (z z' : Phase) :
    centredScore f K s z z' = centredScore f K s z' z := by
  have hp : ∀ a b : Phase, pairScore f K s a b = pairScore f K s b a := fun a b =>
    tp_pairScore_symm (T := T) (pad := pad) (C := C) (c := c) (f := f) hKodd s a b
  unfold centredScore centreKernel
  have h1 : ∀ a, pairScore f K s z' a = pairScore f K s a z' := fun a => hp z' a
  have h2 : ∀ a, pairScore f K s a z = pairScore f K s z a := fun a => hp a z
  rw [hp z z']
  simp only [h1, h2]
  ring

/-- (TS8) `P z z' = P z' z` (`K` odd). -/
theorem shellPrimitive_symm (δ σ T pad Cdata cdata Csh : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (late : Bool) (sh : RestartShell) (hS : ShellSetting δ σ T pad Cdata cdata Csh N f φ t sh)
    (z z' : Phase) :
    shellPrimitive δ N late sh f φ t z z' = shellPrimitive δ N late sh f φ t z' z := by
  obtain ⟨-, -, -, -, hKodd, -, -, -, -, -, -, -, -⟩ := hS.valid
  unfold shellPrimitive
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
  rw [centredScore_symm_any (T := T) (pad := pad) (C := Cdata) (c := cdata) hKodd]

end RepulsiveChaos
