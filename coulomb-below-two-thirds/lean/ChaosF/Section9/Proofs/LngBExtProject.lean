module

public import ChaosF.Section9.Proofs.LngBProjection
public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 9: the impulse of a fast pair in an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eH)
open S9 (xr xT)
open Set MeasureTheory

theorem lngB_ext_project {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : D.Physical T pad f) (i j : Fin N)
    (hi : ∀ u ∈ Icc 0 D.tf, ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ sc xr N / 8)
    (hj : ∀ u ∈ Icc 0 D.tf, ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc xr N / 8)
    (hu : ∃ u ∈ Icc 0 D.tf, sc xr N ≤ D.w u i j) :
    (∫ u in (0 : ℝ)..D.tf, D.F u i j) ≤ 32 * Real.pi * (charge N / D.ε) / sc xr N := by
  let D' : Block N := {D with O := ∅}
  let X := sc xr N
  let W := fun u => (D.γ u i).2 - (D.γ u j).2
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hX : 0 < X := Real.rpow_pos_of_pos hn _
  have hscale : sc eH N ≤ sc xT N :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eH, xT, eta])
  have hD' : S9.Physical D' T pad f :=
    ⟨hD.flow, hD.start, ⟨hD.range.1, hD.range.2.trans (by linarith)⟩, hD.beta, hD.cut, hD.system,
      fun k hk => (Finset.notMem_empty k hk).elim⟩
  have hdist (u : ℝ) (hu' : u ∈ Icc 0 D.tf) : ‖W u - W 0‖ ≤ X / 4 := by
    have he : W u - W 0 =
        ((D.γ u i).2 - (D.γ 0 i).2) - ((D.γ u j).2 - (D.γ 0 j).2) := by dsimp [W]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith [hi u hu', hj u hu'])
  obtain ⟨u, hu', huX⟩ := hu
  have htri : ‖W u‖ ≤ ‖W 0‖ + ‖W u - W 0‖ := by
    calc
      _ = ‖W 0 + (W u - W 0)‖ := by rw [show W 0 + (W u - W 0) = W u by abel]
      _ ≤ _ := norm_add_le _ _
  change X ≤ ‖W u‖ at huX
  have hW : 3 * X / 4 ≤ ‖W 0‖ := by linarith [hdist u hu']
  have hW0 : 0 < ‖W 0‖ := by linarith
  have hvar (v : ℝ) (hv : v ∈ Icc 0 D.tf) : ‖W v - W 0‖ ≤ ‖W 0‖ / 2 :=
    (hdist v hv).trans (by linarith)
  have hN' : 1 ≤ N := by omega
  have h := lngB_integral_F hN' D' hD' i j hW0 le_rfl hD.range.1 (le_refl D.tf) rfl hvar
  have hε : 0 < D.ε := lngB_eps_pos D.β hN'
  have hq : 0 ≤ charge N := by unfold charge; positivity
  change (∫ u in (0 : ℝ)..D.tf, D.F u i j) ≤ 16 * Real.pi * (charge N / D.ε) / ‖W 0‖ at h
  refine h.trans ?_
  calc
    _ ≤ (16 * Real.pi * (charge N / D.ε)) / (X / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ = _ := by change _ = 32 * Real.pi * (charge N / D.ε) / X; ring

#print axioms lngB_ext_project

end ChaosF.Proofs
