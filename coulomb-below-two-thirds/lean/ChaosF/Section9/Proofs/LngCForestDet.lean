module

public import ChaosF.Section9.Proofs.LngAForestGrid
public import ChaosF.Section9.Proofs.LngAForestChain
public import ChaosF.Section9.Proofs.LngAForestTypes
public import ChaosF.Section9.Proofs.LngAForestRoot
public import ChaosF.Section9.Proofs.LngCForestTree

/-! Round the tests and auxiliary velocities of a rooted long-interval forest. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 MeasureTheory Set Classical
open scoped BigOperators

/-- A deterministic forest construction yields a witness event for two finite grids. -/
theorem lngC_fdet {N n : ℕ} {H pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hN : 2 ≤ N) (P : Pm) (D : Block N) (hf : ChaosData H pad Cf cf f)
    (hφ : ReferenceFlow H pad f D.φ) (ht : D.t₀ ∈ Icc 0 H) (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad)
    (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21) (hLv : 1 ≤ P.Lv N)
    (K : ℝ) (hK : P.Lv N ≤ K) (ν : Measure Phase)
    (lists : Finset (VisitTest × ℝ)) (hL : ForestLists P D lists)
    (S R : Finset (Fin N)) (Aux : Finset Pos) (T : Fin n → Finset (Fin N))
    (hB : IsBuilt P D lists S R Aux T) :
    ∃ σ ⊆ lngA_fgrid D.φ D.t₀ N P.m,
      (σ.card : ℝ) ≤ (N : ℝ) ^ (-(2 * P.κ)) * D.k ∧ (∀ e ∈ σ, 0 < e.2) ∧
      (N : ℝ) * (∑ e ∈ σ, cost e.1 * e.2 ^ 3) ≤ 128 * (N : ℝ) ^ (-(2 * P.κ)) ∧
      ∃ W ⊆ vc_vgrid (vc_eps N P.m) (vc_nn N P.m), W.card ≤ Aux.card ∧
        lngA_fev P.m₀ (lngA_ftree P.m₀ N (lngA_froot ν D.φ D.t₀ (K + 1) σ)) W R.card n (D.γ 0) := by
  obtain ⟨σ, hσ, hσcard, hσpos, hσcost, hround⟩ :=
    lngA_fgrid_round hf hN P D hφ ht hH1 hHpad hHg hLv lists hL
  have hε : 0 < vc_eps N P.m := vc_eps_pos hN P.m
  have hvel (v : Pos) (hv : v ∈ Aux) :
      ∃ w ∈ vc_vgrid (vc_eps N P.m) (vc_nn N P.m), ‖v - w‖ ≤ vc_eps N P.m :=
    vc_vgrid_approx hε ((hB.aux v hv).trans (by linarith [(vc_pow_facts hN P.m).2.2]))
  choose w hw using hvel
  let wf (v : Pos) := if hv : v ∈ Aux then w v hv else v
  have hwf (v : Pos) (hv : v ∈ Aux) : wf v = w v hv := dite_eq_left hv
  let W := Aux.image wf
  have hW : W ⊆ vc_vgrid (vc_eps N P.m) (vc_nn N P.m) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hwf v hv]
    exact (hw v hv).1
  refine ⟨σ, hσ, (Nat.cast_le.mpr hσcard).trans hL.card, hσpos, hσcost,
    W, hW, Finset.card_image_le, R, rfl, T, hB.disjoint.1, hB.disjoint.2, ?_⟩
  intro i
  obtain ⟨j, hj, v, hv, hp⟩ := hB.parent i
  obtain ⟨s, hs, e, he, hrange, hstart, hbox⟩ :=
    lngC_forest_tree D (T i) (hB.tree i).2.1 (hB.tree i).2.2 j hj
  refine ⟨s, hs, e, he, hrange, ?_⟩
  obtain ⟨v', hv', hpar⟩ : ∃ v' : Pos, ‖v - v'‖ ≤ vc_eps N P.m ∧
      ((∃ a, v' = (W.equivFin.symm a).1) ∨
        (∃ l ∈ R, v' = (D.γ 0 l).2) ∨ ∃ i' < i, ∃ l ∈ T i', v' = (D.γ 0 l).2) := by
    rcases hp with hAux | hparent
    · have hmem : wf v ∈ W := Finset.mem_image.mpr ⟨v, hAux, rfl⟩
      refine ⟨wf v, ?_, Or.inl ⟨W.equivFin ⟨wf v, hmem⟩, by simp⟩⟩
      rw [hwf v hAux]
      exact (hw v hAux).2
    · exact ⟨v, by simpa only [sub_self, norm_zero] using hε.le, Or.inr hparent⟩
  obtain ⟨τ, hτ, ⟨u, hu⟩, hdist⟩ := hround j v hv v' hv'
  have hK' : P.Lv N + 1 ≤ K + 1 := add_le_add hK le_rfl
  have hU : 0 ≤ τ.1.U := by
    have hgrid : τ.1 ∈ lngA_long_grid D.φ D.t₀ (sc xT N) N P.m :=
      (Finset.mem_product.mp (hσ hτ)).1
    exact (lngA_grid_ok_facts hN (lngA_long_grid_mem_ok hgrid)).2.1.le
  have hu' : τ.1.Hit D.φ D.t₀ (K + 1) u (D.γ 0 j) :=
    ⟨hu.1, hu.2.1, hu.2.2.trans (mul_le_mul_of_nonneg_right hK' hU)⟩
  have hroot : (v', D.γ 0 j) ∈ lngA_froot ν D.φ D.t₀ (K + 1) σ :=
    ⟨τ, hτ, subset_toMeasurable ν _ ⟨u, hu'⟩,
      hdist.trans (mul_le_mul_of_nonneg_right hK' (hσpos τ hτ).le)⟩
  refine ⟨v', lngA_ftree_mem (y := fun k => D.γ 0 (e k)) ?_ ?_, hpar⟩
  · simpa only [hstart] using hroot
  · intro k
    simpa only [hstart] using hbox k

end ChaosF.Proofs
