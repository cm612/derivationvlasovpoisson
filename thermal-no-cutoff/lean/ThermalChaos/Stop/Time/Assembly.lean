module
public import ThermalChaos.Stop.Time.Kernels
public import ThermalChaos.Stop.Time.Smooth
public import ThermalChaos.Stop.Time.Symmetry
public import ThermalChaos.Stop.Shared.ExitMarkov

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem stopTime_facts_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA : 0 ≤ A) :
    (∀ (M : ℝ) (Z : Config g N), stopTime g s a ρ M A Z ≤ lifetime g s Z) ∧
    (∀ (M : ℝ), 0 < M → ∀ Z : Config g N, InitGood g a ρ M Z → 0 < stopTime g s a ρ M A Z) ∧
    (∀ (M M' : ℝ), 0 ≤ M → M ≤ M' → ∀ Z : Config g N,
      stopTime g s a ρ M A Z ≤ stopTime g s a ρ M' A Z) ∧
    (∀ M : ℝ, Measurable (stopTime g s a ρ M A (N := N))) ∧
    (∀ (M : ℝ) (π : Equiv.Perm (Fin N)) (Z : Config g N),
      stopTime g s a ρ M A (fun i => Z (π i)) = stopTime g s a ρ M A Z) ∧
    (∀ (M : ℝ) (Z : Config g N), InitGood g a ρ M Z → stopTime g s a ρ M A Z ≠ ⊤ →
      ∃ t : ℝ, 0 ≤ t ∧ stopTime g s a ρ M A Z = ENNReal.ofReal t ∧ survives g s t Z ∧
        StopEvent g s a ρ M A t (liveFlow g s t Z)) := by
  have hclosed (M T : ℝ) : IsClosed {p : (Icc (0:ℝ) T) × survivalDomain g s N T |
      StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)} :=
    stop_closed_on_tube_of g hg s a ρ M A N T
      (stop_Lval_tube_cont g hg s Cρ a hCρ ha ha' ρ hρ N T)
      (Rval_tube_cont g hg s a ha ha' N hN T)
  have hslice (M : ℝ) (Z : Config g N) (T : ℝ) (hs : survives g s T Z) :
      IsClosed {t : Icc (0:ℝ) T | StopEvent g s a ρ M A t.val (liveFlow g s t.val Z)} :=
    stop_closed_slice_of g s a ρ M A T Z hs (hclosed M T)
  refine ⟨fun M Z=>stop_le_lifetime g hg s a ρ M A N hN Z,
    fun M hM Z hZ=>stop_pos_of g hg s a ρ M A hN hM Z hZ (hslice M Z),
    fun M M' _ hMM Z=>stop_mono g s a ρ A M M' hMM Z,?_,?_,?_⟩
  · intro M
    exact stopTime_meas_of g hg s a ρ M A N
      (stop_init_meas_of g hg Cρ a M hCρ ρ hρ N
        (stop_Lval_cont g hg Cρ a hCρ ha ha' ρ hρ N).measurable
        (Rval_meas g hg a ha ha' N))
      (fun T _=>hclosed M T)
  · intro M π Z
    exact stopTime_perm g hg s a ha ρ M A Z π
  · intro M Z hZ hf
    exact stop_attain_of g s a ρ M A Z hZ hf (hslice M Z)

theorem exit_markov (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hCρ : 0 < Cρ)
    (hβ : 0 < β) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hA : 0 ≤ A) (ψ : ℝ → Config g N → ℝ≥0∞)
    (hψ : Measurable (fun p : ℝ × Config g N => ψ p.1 p.2))
    (E : Set (Config g N)) (c : ℝ≥0∞)
    (hE : ∀ Z ∈ E, ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
      c ≤ ∫⁻ u in Icc 0 t, ψ u (liveFlow g s u Z)) :
    c * initialLaw g β ρ N E ≤
      ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (ψ t) := by
  exact exit_markov_of g hg s β Cρ a hCρ hβ ha ha' ρ heq N hN M A T hA ψ hψ E c
    ((stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ heq.density N hN A hA).2.2.2.1 M) hE

end ThermalChaos.StopProofs
