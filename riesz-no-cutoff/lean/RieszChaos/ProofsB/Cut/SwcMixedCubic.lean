module

public import RieszChaos.ProofsB.Cut.SwcDyadic
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The mixed fibre bound also supplies the pure prediction-volume bound
by letting the bare spatial radius increase. -/
theorem cut_swc_cubic_of_mixed {μ : Measure Phase} {G : Set Phase} {Y : Phase → ℝ}
    {u C : ℝ} (hC : 0 ≤ C) (ζ : Pos)
    (hm : ∀ r R : ℝ, 0 ≤ r → 0 ≤ R →
      μ ((G ∩ {z | ‖position z-ζ‖ ≤ R}) ∩ {z | Y z ≤ r}) ≤
        ENNReal.ofReal (C * min (r^3) (min (R^3) (r^3*R^3/u^3)))) :
    ∀ r : ℝ, 0 ≤ r → μ (G ∩ {z | Y z ≤ r}) ≤ ENNReal.ofReal (C*r^3) := by
  intro r hr
  let E (n : ℕ) := (G ∩ {z | ‖position z-ζ‖ ≤ (n:ℝ)}) ∩ {z | Y z ≤ r}
  have hE : Monotone E := by
    intro n m hnm z hz
    have hn : ‖position z-ζ‖ ≤ (n:ℝ) := hz.1.2
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact ⟨⟨hz.1.1,hn.trans hnm'⟩,hz.2⟩
  have heq : G ∩ {z | Y z ≤ r} = ⋃ n : ℕ, E n := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := exists_nat_ge ‖position z-ζ‖
      exact mem_iUnion.mpr ⟨n,⟨⟨hz.1,hn⟩,hz.2⟩⟩
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1.1,hn.2⟩
  rw [heq,hE.measure_iUnion]
  exact iSup_le (fun n => (hm r n hr (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)))

end RieszChaos.ProofsB
