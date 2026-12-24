module
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Chaos.Prelude.LeastLevel
public import ThermalChaos.Stop.Time.Assembly

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set Filter
open scoped ENNReal Topology

theorem ce_structure (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (A T : ℝ)
    (hA : 0 ≤ A) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    MeasurableSet (commonLevel g s a ρ A T N (n : ℝ)) ∧
    SymmetricEvent g (commonLevel g s a ρ A T N (n : ℝ)) ∧
    (∀ Z ∈ commonLevel g s a ρ A T N (n : ℝ), ENNReal.ofReal T < lifetime g s Z) ∧
    (∀ Z ∈ commonLevel g s a ρ A T N (n : ℝ), 1 ≤ leastLevel g s a ρ A T Z ∧ leastLevel g s a ρ A T Z ≤ n ∧
      ENNReal.ofReal T < stopTime g s a ρ (leastLevel g s a ρ A T Z : ℝ) A Z) := by
  obtain ⟨hbound,hpos,hmono,hm,hsym,hex⟩ := StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA
  refine ⟨measurableSet_lt measurable_const (hm _),?_,?_,?_⟩
  · intro π Z
    change ENNReal.ofReal T < stopTime g s a ρ n A Z ↔ ENNReal.ofReal T < stopTime g s a ρ n A (fun i=>Z (π i))
    rw [hsym]
  · intro Z hZ
    exact hZ.trans_le (hbound _ _)
  · intro Z hZ
    let S : Set ℕ := {m | 1 ≤ m ∧ ENNReal.ofReal T < stopTime g s a ρ (m:ℝ) A Z}
    have hnS : n ∈ S := ⟨hn,hZ⟩
    have hmem := Nat.sInf_mem ⟨n,hnS⟩
    change 1 ≤ sInf S ∧ sInf S ≤ n ∧ ENNReal.ofReal T < stopTime g s a ρ ((sInf S : ℕ) : ℝ) A Z
    exact ⟨hmem.1,Nat.sInf_le hnS,hmem.2⟩

/-- Least positive admissible level is measurable, including the empty-set value zero. -/
theorem leastLevel_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ)
    (hCρ : 0 < Cρ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (A T : ℝ) (hA : 0 ≤ A) (N : ℕ) (hN : 2 ≤ N) :
    Measurable (leastLevel g s a ρ A T (N:=N)) := by
  let G := fun j : ℕ=>commonLevel g s a ρ A T N (j:ℝ)
  have hG (j : ℕ) : MeasurableSet (G j) :=
    measurableSet_lt measurable_const ((StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).2.2.2.1 j)
  exact measurable_least_positive_level G hG

theorem ce_layer_cake (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (A T : ℝ)
    (hA : 0 ≤ A) (β : ℝ) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ Z in commonLevel g s a ρ A T N (n : ℝ), (leastLevel g s a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
      initialLaw g β ρ N (commonLevel g s a ρ A T N (n : ℝ)) +
      ∑ j ∈ Finset.Icc 1 n, initialLaw g β ρ N (commonLevel g s a ρ A T N (j : ℝ))ᶜ := by
  let G := fun j : ℕ=>commonLevel g s a ρ A T N (j:ℝ)
  have hG (j : ℕ) : MeasurableSet (G j) :=
    measurableSet_lt measurable_const ((StopProofs.stopTime_facts_proof g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).2.2.2.1 j)
  exact least_positive_level_layer_cake (initialLaw g β ρ N) G hG n hn

end ThermalChaos.ChaosProofs
