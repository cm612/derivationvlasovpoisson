module

public import ChaosF.Section9.Proofs.LngAVelApprox
public import Mathlib.Data.Finset.Sum

/-! # A joint catalogue of visit tests, meeting radii and speeds -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open scoped ENNReal

noncomputable def lngA_partner_grid (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) :=
  (lngA_long_grid φ t₀ (sc xT N) N m).disjSum
    ((vc_rgrid (vc_eps N m) 1 (vc_nn N m)).disjSum (vc_rgrid (vc_eps N m) 1 (vc_nn N m)))

lemma lngA_partner_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_partner_grid φ t₀ N m).card + 1 ≤ (2 * N) ^ (40 * (m+1) + 62) := by
  let b := 2 * vc_nn N m + 2
  let M := (2 * N) ^ (40 * m + 62)
  have hT := lngA_long_grid_card φ t₀ (sc xT N) N m hN
  have hB : b ^ 10 ≤ M := by
    have h := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at h
    unfold b M
    omega
  have hb : 0 < b := by unfold b; omega
  have hR : (vc_rgrid (vc_eps N m) 1 (vc_nn N m)).card ≤ M := by
    refine (vc_rgrid_card _ _ _).trans ?_
    exact (pow_one b).ge.trans ((Nat.pow_le_pow_right hb (by decide : 1 ≤ 10)).trans hB)
  have hp : 3 ≤ (2 * N) ^ 40 := by
    have h := Nat.pow_le_pow_right (by omega : 0 < 2 * N) (by decide : 1 ≤ 40)
    rw [pow_one] at h
    omega
  rw [lngA_partner_grid, Finset.card_disjSum, Finset.card_disjSum,
    show 40 * (m+1) + 62 = 40 * m + 62 + 40 by omega, pow_add]
  exact le_trans (by unfold M at *; omega : _ ≤ M * 3) (Nat.mul_le_mul_left M hp)


def lngA_rel (φ : ℝ → ℝ → Phase → Phase) (t₀ H r V : ℝ) : Set (Phase × Phase) :=
  {p | ∃ u ∈ Icc 0 (2 * H),
    ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ r ∧
    ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ V}

def lngA_partner_rel (φ : ℝ → ℝ → Phase → Phase) (t₀ H K : ℝ)
    (s : Finset (VisitTest ⊕ ℝ ⊕ ℝ)) : Set (Phase × Phase) :=
  {z | ∃ r ∈ s.toRight.toLeft, ∃ V ∈ s.toRight.toRight, z ∈ lngA_rel φ t₀ H (K*r) (2*K*V)}

lemma lngA_partner_rel_eq (φ : ℝ → ℝ → Phase → Phase) (t₀ H K r V : ℝ)
    (σ : Finset VisitTest) : lngA_partner_rel φ t₀ H K (σ.disjSum (({r} : Finset ℝ).disjSum {V})) =
      lngA_rel φ t₀ H (K*r) (2*K*V) := by simp [lngA_partner_rel]

lemma lngA_round_radius {N m : ℕ} (hN : 2 ≤ N) {r : ℝ}
    (hr : r ∈ Icc ((N : ℝ) ^ (-(m : ℝ))) 1) :
    ∃ R ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m), r ≤ R ∧ R ≤ 2 * r := by
  obtain ⟨_,_,_,R,hR,hR₁,hR₂,_⟩ := lngA_vel_round hN le_rfl hr ∅ (by simp)
  exact ⟨R,hR,hR₁,hR₂⟩

end ChaosF.Proofs
