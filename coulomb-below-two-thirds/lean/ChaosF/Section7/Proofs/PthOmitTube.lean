module

public import ChaosF.Section7.Proofs.PthOmitAll
public import ChaosF.Section7.Proofs.ArrOmitWindow
public import ChaosF.Section7.Proofs.ArrOmitTube

/-! # Weighted tubes along a full reference path -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))

def pth_omit_hit (w : Phase) (r : ℝ) (i : Fin N) : Prop :=
  r = 1 ∨ ∃ t ∈ Icc F.α F.θ,
    ‖(F.path (L.I.from' b) X i t).1 - (F.E.φ t (L.I.from' b) w).1‖ ≤ r

theorem pth_omit_tube {Λ : ℝ} (hN : 2 ≤ N) (h : Tubes F L b X y κ Λ S)
    (hv : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (hab : F.α ≤ F.θ) (hlen : F.θ - F.α ≤ scTau N)
    (w : Phase) (r : ℝ) (hr : scRf N ≤ r) (hr₁ : r ≤ 2) :
    pth_omit_test F L b X y κ S (pth_omit_hit F L b X w r)
      (2 * (1 + ‖w.2‖) * Λ) (2 * N * scTau N * r ^ 2) := by
  intro z hz
  let W := Ww F L b X y κ z (Icc L.I.b L.T')
  have hn (i j) : 0 ≤ W i j := by unfold W Ww charge; split <;> positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  by_cases he : r = 1
  · refine (pth_total_restrict S _ (fun _ _ => True) W (fun _ _ _ => trivial)
      (fun i _ j _ _ _ => hn i j)).trans ((pth_omit_all F L b X y κ S hN hv z hz).trans ?_)
    rw [he,one_pow,mul_one]
    refine mul_le_mul (le_mul_of_one_le_left hΛ (by linarith [norm_nonneg w.2]))
      (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity) (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨J,hJ,hwin,hcover⟩ := arr_omit_window F.α F.θ (scTau N) ‖w.2‖ hab hτ hlen (norm_nonneg _)
  let H (p : ℝ × ℝ) (i : Fin N) := ∃ t ∈ Icc p.1 p.2,
    ‖(F.path (L.I.from' b) X i t).1 - (F.E.φ t (L.I.from' b) w).1‖ ≤ r
  let B := charge N / z^2 + 2 * N * scTau N * r^2
  refine (pth_omit_cover S _ W J (fun p i _ => H p i) ?_ hn).trans ?_
  · intro i _ j _ _ hi
    obtain ⟨t,ht,ht'⟩ := Or.resolve_left hi he
    obtain ⟨p,hp,hp'⟩ := hcover t ht
    exact ⟨p,hp,t,hp',ht'⟩
  · calc
      _ ≤ ∑ _p ∈ J, Λ * B := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨ha,had,hd,hw⟩ := hwin p hp
        rw [pth_omit_target S W (H p)]
        exact arr_omit_tube F L b X y κ Λ S h hΛ hτ hτ₁ w r p.1 p.2 ha had hd hw hr hr₁ z hz
      _ = (J.card : ℝ) * (Λ * B) := by simp [nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hJ (by unfold B; positivity : 0 ≤ Λ * B)).trans_eq
        (mul_assoc _ _ _).symm

end ChaosF.Proofs
