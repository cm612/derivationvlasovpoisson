module

public import ChaosF.Section7.Proofs.PthOmitTube

/-! # Counting exceptional pairs and summing the remaining tube contributions -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))

noncomputable def pth_omit_mass (R : Finset ℝ) (w : Phase) (i : Fin N) :=
  ∑ r ∈ R, if pth_omit_hit F L b X w r i then (r^2)⁻¹ else 0

def pth_omit_exception (R : Finset ℝ) (w : Phase) (i j : Fin N) : Prop :=
  ∃ r ∈ R, pth_omit_sparse F L b X y κ (pth_omit_hit F L b X w r)
    (2 * N * scTau N * r^2) i j

theorem pth_omit_count (R : Finset ℝ) (w : Phase) (A : ℝ)
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hr : ∀ r ∈ R, 0 < r)
    (ht : ∀ r ∈ R, pth_omit_test F L b X y κ S (pth_omit_hit F L b X w r)
      A (2 * N * scTau N * r^2))
    (hκ : 0 ≤ κ) :
    pth_total S (pth_omit_exception F L b X y κ R w) (fun _ _ => 1) ≤
      (R.card : ℝ) * (2*A) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 < charge N := by unfold charge; positivity
  let P := fun r => pth_omit_sparse F L b X y κ (pth_omit_hit F L b X w r)
    (2 * N * scTau N * r^2)
  refine (pth_omit_cover S _ _ R P (fun _ _ _ _ _ h => h) (fun _ _ => zero_le_one)).trans ?_
  calc
    _ ≤ ∑ _r ∈ R, 2*A := by
      refine Finset.sum_le_sum fun r h => ?_
      have hr₀ := hr r h
      exact pth_omit_sparse_count F L b X y κ S (ht r h) hA (by positivity) hκ hε hq
    _ = _ := by simp [nsmul_eq_mul]

theorem pth_omit_mass_sum (R : Finset ℝ) (w : Phase) (A : ℝ)
    (hN : 2 ≤ N) (hA : 0 ≤ A) (hr : ∀ r ∈ R, 0 < r)
    (ht : ∀ r ∈ R, pth_omit_test F L b X y κ S (pth_omit_hit F L b X w r)
      A (2 * N * scTau N * r^2))
    (Q : Fin N → Fin N → Prop)
    (hQ : ∀ i j, Q i j → ¬ pth_omit_exception F L b X y κ R w i j)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S Q (fun i j => Ww F L b X y κ z (Icc L.I.b L.T') i j *
      pth_omit_mass F L b X R w i) ≤ (R.card : ℝ) * (4*A*N*scTau N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  let W := Ww F L b X y κ z (Icc L.I.b L.T')
  let H := pth_omit_hit F L b X w
  let g (r : ℝ) (i j : Fin N) := (r^2)⁻¹ * (if H r i then W i j else 0)
  calc
    _ ≤ pth_total S Q (fun i j => ∑ r ∈ R, g r i j) := by
      refine pth_total_mono S _ _ _ fun i _ j _ _ _ => ?_
      unfold pth_omit_mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      by_cases hh : H r i <;> simp [g,H,W] at hh ⊢ <;> simp [hh,mul_comm]
    _ = ∑ r ∈ R, pth_total S Q (g r) := pth_total_sum S Q R g
    _ ≤ ∑ _r ∈ R, 4*A*N*scTau N := by
      refine Finset.sum_le_sum fun r h => ?_
      have hr₀ := hr r h
      have hd := pth_omit_dense F L b X y κ S (ht r h) hA (by positivity)
        Q (fun i j hq hex => hQ i j hq ⟨r,h,hex⟩) z hz
      unfold g
      rw [pth_total_mul,pth_omit_indicator S Q (fun i _ => H r i) W]
      refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (r^2)⁻¹)).trans_eq ?_
      field_simp
      ring
    _ = _ := by simp [nsmul_eq_mul]

end ChaosF.Proofs
