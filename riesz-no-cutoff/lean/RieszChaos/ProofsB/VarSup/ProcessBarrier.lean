module

public import RieszChaos.ProofsB.VarSup.ProcessData
public import RieszChaos.ProofsB.VarSup.ProcessGrid
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set
open scoped Topology

namespace RieszChaos.ProofsB

/-- Uniform closeness to a compact family on the stopped prefix excludes a hit
of a sufficiently high barrier and places the whole path in the prescribed
neighborhood. -/
theorem varSup_process_barrier {E : Type} [MetricSpace E] {T : ℝ} (hT : 0 < T)
    (l : E → ℝ) (hl : LipschitzWith 1 l)
    {K U : Set C(Icc (0 : ℝ) T, E)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : C(Icc (0 : ℝ) T, E), ∀ y ∈ K,
        (∀ t, VarSupPrefix l M x t → dist (x t) (y t) ≤ 5 * ε) →
          x ∈ U ∧ ∀ t, l (x t) < M := by
  let I := Icc (0 : ℝ) T
  let _ : Nonempty I := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hEval : Continuous (fun p : C(I, E) × I => l (p.1 p.2)) :=
    hl.continuous.comp continuous_eval
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set I))).bddAbove_image
    hEval.continuousOn
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  let M := max C 0 + 1
  let ε := min δ 1 / 10
  have hε : 0 < ε := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hεδ : 5 * ε < δ := by
    dsimp [ε]
    linarith [min_le_left δ (1 : ℝ)]
  have hε₁ : 5 * ε < 1 := by
    dsimp [ε]
    linarith [min_le_right δ (1 : ℝ)]
  refine ⟨M, by dsimp [M]; linarith [le_max_right C 0], ε, hε, ?_⟩
  intro x y hy hdist
  have hyC (t : I) : l (y t) ≤ C :=
    hC (mem_image_of_mem _ (show (y,t) ∈ K ×ˢ (univ : Set I) from ⟨hy, mem_univ _⟩))
  have hbefore (t : I) (ht : VarSupPrefix l M x t) : l (x t) < M := by
    have hh := hl.dist_le_mul_of_le (hdist t ht)
    have hle : l (x t) - l (y t) ≤ 5 * ε := by
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hh
      exact (le_abs_self _).trans hh
    dsimp [M]
    linarith [hyC t, le_max_left C 0]
  have hstay (t : I) : l (x t) < M := by
    by_contra ht
    let B : Set I := {u | M ≤ l (x u)}
    have hB : IsClosed B := isClosed_le continuous_const (hl.continuous.comp x.continuous)
    obtain ⟨u, hu, hmin⟩ := hB.isCompact.exists_isMinOn
      (show B.Nonempty from ⟨t, le_of_not_gt ht⟩) continuous_subtype_val.continuousOn
    have hprefix : VarSupPrefix l M x u := by
      intro v hv
      by_contra hn
      have hvB : v ∈ B := le_of_not_gt hn
      exact (not_le_of_gt hv) (hmin hvB)
    exact (not_le_of_gt (hbefore u hprefix)) hu
  have hpath : dist x y ≤ 5 * ε :=
    ContinuousMap.dist_le_iff_of_nonempty.mpr fun t => hdist t (fun u _ => hstay u)
  exact ⟨hthick (Metric.mem_thickening_iff.mpr ⟨y, hy, hpath.trans_lt hεδ⟩), hstay⟩

end RieszChaos.ProofsB
