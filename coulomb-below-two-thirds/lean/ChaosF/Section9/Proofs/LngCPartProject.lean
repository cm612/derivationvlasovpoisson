module

public import ChaosF.Section9.Proofs.LngBProjection

/-! Impulse from a pair with a witnessed relative speed on a partial interval. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open Set MeasureTheory

theorem lngC_part_project {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (i j : Fin N) {X t : ℝ}
    (hX : 0 < X) (ht : t ∈ Icc 0 D.tf)
    (hi : ∀ u ∈ Icc 0 t, ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ X / 8)
    (hj : ∀ u ∈ Icc 0 t, ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ X / 8)
    (hu : ∃ u ∈ Icc 0 t, X ≤ D.w u i j) :
    (∫ u in (0 : ℝ)..t, D.F u i j) ≤ 32 * Real.pi * (charge N / D.ε) / X := by
  let W (u : ℝ) := (D.γ u i).2 - (D.γ u j).2
  have hdist (u : ℝ) (hu' : u ∈ Icc 0 t) : ‖W u - W 0‖ ≤ X / 4 := by
    have he : W u - W 0 =
        ((D.γ u i).2 - (D.γ 0 i).2) - ((D.γ u j).2 - (D.γ 0 j).2) := by dsimp [W]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hi u hu', hj u hu'])
  obtain ⟨u, hu', huX⟩ := hu
  have htri : ‖W u‖ ≤ ‖W 0‖ + ‖W u - W 0‖ := by
    rw [norm_sub_rev (W u) (W 0)]
    exact norm_le_norm_add_norm_sub _ _
  change X ≤ ‖W u‖ at huX
  have hW : 3 * X / 4 ≤ ‖W 0‖ := by linarith [hdist u hu']
  have hW0 : 0 < ‖W 0‖ := by linarith
  have hvar (v : ℝ) (hv : v ∈ Icc 0 t) : ‖W v - W 0‖ ≤ ‖W 0‖ / 2 :=
    (hdist v hv).trans (by linarith)
  have hN' : 1 ≤ N := by omega
  have h := lngB_integral_F hN' D hD i j hW0 le_rfl ht.1 ht.2 rfl hvar
  have hε : 0 < D.ε := lngB_eps_pos D.β hN'
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine h.trans ?_
  calc
    _ ≤ (16 * Real.pi * (charge N / D.ε)) / (X / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = _ := by ring

end ChaosF.Proofs
