module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace ChaosF.Proofs
open Set Filter
open scoped Topology

/-- The fine graph visit radius fits inside the contact-list threshold
d/2. This is distinct from the larger annulus threshold dPlus, which
needs its own receiver omission test. -/
theorem current_small_radius :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→20*scRf N≤scd N/2 := by
  have ht := (tendsto_rpow_neg_atTop (show 0<(131360:ℝ)*eta by norm_num [eta])).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (eventually_le_nhds (show 0<(1/40:ℝ) by norm_num)))
  refine ⟨n,?_⟩
  intro N hN h2
  have hp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : scRf N=scd N*(N:ℝ)^(-(131360*eta)) := by
    unfold scRf scd powScale
    rw [←Real.rpow_add hp]
    congr 1
    norm_num [eta]
  rw [he]
  have hsmall : (N:ℝ)^(-(131360*eta))≤1/40 := hn N hN
  have h := mul_le_mul_of_nonneg_left hsmall (show 0≤20*scd N by unfold scd powScale; positivity)
  nlinarith only [h]


end ChaosF.Proofs
