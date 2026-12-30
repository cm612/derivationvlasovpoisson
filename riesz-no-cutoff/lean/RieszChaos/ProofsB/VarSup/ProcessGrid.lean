module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped Topology

/-- Every time in the compact interval has a grid point no later than it
and at distance less than the prescribed mesh. -/
theorem varSup_process_grid {T : ℝ} (hT : 0 < T) {r : ℝ} (hr : 0 < r) :
    ∃ (d : ℕ) (g : Fin d → Set.Icc (0 : ℝ) T),
      ∀ t : Set.Icc (0 : ℝ) T, ∃ i, g i ≤ t ∧ dist (g i) t < r := by
  classical
  let I := Icc (0 : ℝ) T
  let U (c : I) := Ioo ((c : ℝ) - r / 3) ((c : ℝ) + r / 3)
  have hcover : I ⊆ ⋃ c, U c := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, by change t - r / 3 < t ∧ t < t + r / 3; constructor <;> linarith⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hcover
  let e := Fintype.equivFin F
  let left (c : I) : I :=
    ⟨max 0 ((c : ℝ) - r / 2), le_max_left _ _,
      max_le hT.le ((sub_le_self _ (by positivity)).trans c.property.2)⟩
  refine ⟨Fintype.card F, fun i => left (e.symm i), ?_⟩
  intro t
  obtain ⟨c, hc⟩ := mem_iUnion.mp (hF t.property)
  obtain ⟨hcF, ht⟩ := mem_iUnion.mp hc
  refine ⟨e ⟨c, hcF⟩, ?_⟩
  dsimp only
  rw [e.symm_apply_apply]
  change (c : ℝ) - r / 3 < (t : ℝ) ∧ (t : ℝ) < (c : ℝ) + r / 3 at ht
  have hlt : (left c : ℝ) ≤ (t : ℝ) :=
    max_le t.property.1 (by linarith [ht.1])
  refine ⟨hlt, ?_⟩
  change dist (left c : ℝ) (t : ℝ) < r
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlt)]
  have hl : (c : ℝ) - r / 2 ≤ (left c : ℝ) := le_max_right _ _
  linarith [ht.2]

/-- A compact set of continuous paths admits a common modulus of continuity. -/
theorem varSup_process_compact_modulus {E : Type} [MetricSpace E] {T : ℝ}
    (K : Set C(Set.Icc (0 : ℝ) T, E)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ s t, dist s t < r → dist (x s) (x t) < ε := by
  let I := Icc (0 : ℝ) T
  have hcompact : IsCompact (K ×ˢ (univ : Set I)) := hK.prod isCompact_univ
  have hcont : Continuous (fun p : C(I, E) × I => p.1 p.2) := continuous_eval
  have hU := hcompact.uniformContinuousOn_of_continuous hcont.continuousOn
  obtain ⟨r, hr, hm⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  refine ⟨r, hr, fun x hx s t hst => ?_⟩
  exact hm (x, s) ⟨hx, mem_univ _⟩ (x, t) ⟨hx, mem_univ _⟩
    (by simpa only [dist_prod_same_left] using hst)

end RieszChaos.ProofsB
