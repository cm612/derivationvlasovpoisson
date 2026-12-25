module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Level1.Proofs.MarkerProperties

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- Positivity of the pair marker makes each individual factor nonzero. -/
theorem pth_marker_factor_ne {F : Pred} {N : ℕ} {s : ℝ} {Z : Config N} {Em : ℝ → ℝ}
    {i j k : Fin N} (hm : 0 < F.mark s Z Em i j) (hk : k ∈ (Finset.univ.erase i).erase j) :
    1 - F.mw s Z Em i k ≠ 0 ∧ 1 - F.mw s Z Em j k ≠ 0 := by
  unfold Pred.mark at hm
  constructor
  · intro hi
    exact hm.ne' (Finset.prod_eq_zero hk (mul_eq_zero_of_left hi _))
  · intro hj
    exact hm.ne' (Finset.prod_eq_zero hk (by rw [hj, mul_zero]))

private theorem pth_marker_plateau (E : ℝ → ℝ) (hE : ∀ t, E t ∈ Icc (0 : ℝ) 1)
    (x : ℝ → Pos) {R a b u : ℝ} (hR : 0 < R) (hu : u ∈ Icc a b) (hEu : E u = 1)
    (hxu : ‖x u‖ ≤ 3 * R) (ω : ℝ → ℝ) (hω : ∀ r, 0 ≤ ω r ∧ ω r ≤ 1)
    (hω1 : ∀ r ≤ 3.2, ω r = 1) (ψ : Pos → ℝ) (hψ : IsBump (1 / 10) ψ) :
    PartF.Level1.markerW E x R ω ψ a b = 1 := by
  rw [markerW_eq]
  have he (ξ : Pos) : ψ ξ * markerSup E x R ω a b ξ = ψ ξ := by
    by_cases hξ : ‖ξ‖ ≤ 1 / 10
    · have hrad : ‖x u + R • ξ‖ ≤ 3.2 * R := by
        have hnorm := norm_add_le (x u) (R • ξ)
        rw [norm_smul, Real.norm_of_nonneg hR.le] at hnorm
        linarith [mul_le_mul_of_nonneg_left hξ hR.le]
      have harg : R⁻¹ * ‖x u + R • ξ‖ ≤ 3.2 := by
        rw [inv_mul_le_iff₀ hR]
        simpa [mul_comm] using hrad
      have htop := (markerSup_bounds hE hω x R a b ξ).2
      have hbdd : BddAbove (Set.range fun t : Icc a b => E t * ω (R⁻¹ * ‖x t + R • ξ‖)) :=
        ⟨1, by rintro _ ⟨s, rfl⟩; exact (mul_unit_bounds (hE s) (hω _)).2⟩
      have hbot : 1 ≤ markerSup E x R ω a b ξ := by
        have hp := le_ciSup (f := fun t : Icc a b => E t * ω (R⁻¹ * ‖x t + R • ξ‖)) hbdd ⟨u, hu⟩
        change E u * ω (R⁻¹ * ‖x u + R • ξ‖) ≤ markerSup E x R ω a b ξ at hp
        simpa only [hEu, hω1 _ harg, mul_one] using hp
      rw [le_antisymm htop hbot, mul_one]
    · rw [hψ.support ξ (lt_of_not_ge hξ), zero_mul]
  simp only [he]
  exact hψ.one

set_option maxHeartbeats 500000 in
/-- Every third label stays beyond three smoothing radii on the step of a positive marker. -/
theorem pth_step_marker {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (back : Bool)
    (h : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hP : P.Ok) (hok : L.Ok F Λ)
    {i j k : Fin N} (hm : 0 < S7.mk F L Z back i j) (hk : k ∈ (Finset.univ.erase i).erase j) :
    ∀ u ∈ Icc L.I.a L.I.b,
      3 * scRf N < ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k u).1‖ := by
  intro u hu
  apply lt_of_not_ge
  intro hclose
  have hprof : F.P.Ok := h.prof ▸ hP
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hu' : u ∈ Icc F.α F.θ := ⟨hok.start.trans hu.1, hu.2.trans (hok.suffix.trans hok.stop)⟩
  change 0 < F.mark (L.I.from' back) (Z (L.I.from' back)) L.Em i j at hm
  have hf := (pth_marker_factor_ne (F := F) (s := L.I.from' back) (Z := Z (L.I.from' back))
    (Em := L.Em) (i := i) (j := j) (k := k) hm hk).1
  let x : ℝ → Pos := fun t => (F.rel (L.I.from' back) (Z (L.I.from' back)) i k t).1
  have he := pth_marker_plateau L.Em hok.em_mem x hR hu' (hok.em_one u hu) hclose
    F.P.ωm hprof.ωm.2.1 hprof.ωm.2.2.1 F.P.ψm hprof.ψm
  change F.mw (L.I.from' back) (Z (L.I.from' back)) L.Em i k = 1 at he
  exact hf (sub_eq_zero.mpr he.symm)

end ChaosF.Proofs
