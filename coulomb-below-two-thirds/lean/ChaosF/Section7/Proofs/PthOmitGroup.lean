module

public import ChaosF.Section7.Proofs.PthOmitMass

/-! # Combining all sources for one tested launch -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))
    {α : Type*} (J : Finset α) (w : α → Phase) (R : Finset ℝ)

def pth_omit_out (i j : Fin N) : Prop :=
  ∃ p ∈ J, pth_omit_exception F L b X y κ R (w p) i j

noncomputable def pth_omit_load (i : Fin N) : ℝ :=
  ∑ p ∈ J, pth_omit_mass F L b X R (w p) i

theorem pth_omit_group {Λ B : ℝ} (hN : 2 ≤ N) (h : Tubes F L b X y κ Λ S)
    (hv : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κ) (hτ₁ : scTau N ≤ 1)
    (hab : F.α ≤ F.θ) (hlen : F.θ - F.α ≤ scTau N)
    (hR : ∀ r ∈ R, scRf N ≤ r ∧ r ≤ 2)
    (hB : (∑ p ∈ J, 2 * (1 + ‖(w p).2‖) * Λ) ≤ B) :
    pth_total S (pth_omit_out F L b X y κ J w R) (fun _ _ => 1) ≤
      2 * R.card * B ∧
    ∀ (Q : Fin N → Fin N → Prop), (∀ i j, Q i j → ¬ pth_omit_out F L b X y κ J w R i j) →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), pth_total S Q (fun i j =>
        Ww F L b X y κ z (Icc L.I.b L.T') i j * pth_omit_load F L b X J w R i) ≤
          4 * R.card * N * scTau N * B := by
  let A := fun p => 2 * (1 + ‖(w p).2‖) * Λ
  have hA (p) : 0 ≤ A p := by unfold A; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hr (r) (h : r ∈ R) := hRf.trans_le (hR r h).1
  have ht (p : α) (r) (h' : r ∈ R) := pth_omit_tube F L b X y κ S hN h hv hΛ hτ hτ₁ hab
    hlen (w p) r (hR r h').1 (hR r h').2
  constructor
  · let P := fun p => pth_omit_exception F L b X y κ R (w p)
    refine (pth_omit_cover S _ _ J P (fun _ _ _ _ _ h => h) (fun _ _ => zero_le_one)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * (R.card : ℝ)))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (pth_omit_count F L b X y κ S R (w p) (A p) hN (hA p) hr (ht p) hκ).trans_eq
        (by unfold A; ring)
  · intro Q hQ z hz
    let g := fun p i j => Ww F L b X y κ z (Icc L.I.b L.T') i j *
      pth_omit_mass F L b X R (w p) i
    simp only [pth_omit_load,Finset.mul_sum]
    rw [pth_total_sum S Q J g]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB
      (by positivity : 0 ≤ 4 * (R.card : ℝ) * N * scTau N))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp =>
      (pth_omit_mass_sum F L b X y κ S R (w p) (A p) hN (hA p) hr (ht p)
        Q (fun i j hq hex => hQ i j hq ⟨p,hp,hex⟩) z hz).trans_eq (by unfold A; ring)

end ChaosF.Proofs
