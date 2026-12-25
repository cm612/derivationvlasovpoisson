module

public import ChaosF.Section9.Proofs.LngAVelMass
public import Mathlib.Data.Finset.Sum

/-! # A joint catalogue of visit tests, velocity centres and radii -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open scoped ENNReal

noncomputable def lngA_vel_grid (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) :=
  (lngA_long_grid φ t₀ (sc xT N) N m).disjSum
    ((vc_vgrid (vc_eps N m) (vc_nn N m)).disjSum (vc_rgrid (vc_eps N m) 1 (vc_nn N m)))

lemma lngA_vel_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_vel_grid φ t₀ N m).card + 1 ≤ (2 * N) ^ (40 * (m+1) + 62) := by
  let b := 2 * vc_nn N m + 2
  let M := (2 * N) ^ (40 * m + 62)
  have hT := lngA_long_grid_card φ t₀ (sc xT N) N m hN
  have hB : b ^ 10 ≤ M := by
    have h := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at h
    unfold b M
    omega
  have hb : 0 < b := by unfold b; omega
  have hV : (vc_vgrid (vc_eps N m) (vc_nn N m)).card ≤ M := by
    refine (vc_vgrid_card _ _).trans ((Nat.pow_le_pow_left (show 2 * vc_nn N m + 1 ≤ b
      from Nat.le_succ _) 3).trans ((Nat.pow_le_pow_right hb (by decide : 3 ≤ 10)).trans hB))
  have hR : (vc_rgrid (vc_eps N m) 1 (vc_nn N m)).card ≤ M := by
    refine (vc_rgrid_card _ _ _).trans ?_
    exact (pow_one b).ge.trans ((Nat.pow_le_pow_right hb (by decide : 1 ≤ 10)).trans hB)
  have hp : 3 ≤ (2 * N) ^ 40 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2 * N) (by decide : 1 ≤ 40)
    rw [pow_one] at h
    omega
  rw [lngA_vel_grid, Finset.card_disjSum, Finset.card_disjSum,
    show 40 * (m+1) + 62 = 40 * m + 62 + 40 by omega, pow_add]
  exact le_trans (by unfold M at *; omega : _ ≤ M * 3) (Nat.mul_le_mul_left M hp)

def lngA_vel_set (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ)
    (s : Finset (VisitTest ⊕ Pos ⊕ ℝ)) : Set Phase :=
  {z | ∃ R ∈ s.toRight.toRight, ∃ v ∈ s.toRight.toLeft, ‖z.2 - v‖ ≤ K * R ∧
    ∃ τ ∈ s.toLeft, ∃ u, τ.Hit φ t₀ K u z}

lemma lngA_vel_union (ν : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ K R C : ℝ)
    (σ : Finset VisitTest) (W : Finset Pos)
    (hn : ∀ τ ∈ σ, 0 ≤ C * cost τ)
    (h : ∀ v ∈ W, ∀ τ ∈ σ, ν {z | ‖z.2 - v‖ ≤ K * R ∧ ∃ u, τ.Hit φ t₀ K u z} ≤
      ENNReal.ofReal (C * cost τ)) :
    ν (lngA_vel_set φ t₀ K (σ.disjSum (W.disjSum {R}))) ≤
      ENNReal.ofReal (W.card * (C * ∑ τ ∈ σ, cost τ)) := by
  let A := fun v (τ : VisitTest) => {z : Phase | ‖z.2 - v‖ ≤ K * R ∧ ∃ u, τ.Hit φ t₀ K u z}
  have hsub : lngA_vel_set φ t₀ K (σ.disjSum (W.disjSum {R})) ⊆ ⋃ v ∈ W, ⋃ τ ∈ σ, A v τ := by
    intro z hz
    simp only [lngA_vel_set, mem_setOf_eq, Finset.toRight_disjSum, Finset.toLeft_disjSum,
      Finset.mem_singleton] at hz
    obtain ⟨_,rfl,v,hv,hx,τ,hτ,hu⟩ := hz
    exact mem_iUnion₂.mpr ⟨v,hv,mem_iUnion₂.mpr ⟨τ,hτ,hx,hu⟩⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (h v hv))

end ChaosF.Proofs
