module

public import ChaosF.Section7.Proofs.PthCompareSelect
public import ChaosF.Section7.Proofs.PthComparePoint
public import ChaosF.Section7.Proofs.PthComparePositive

/-! # The five displacement terms and the coefficient error on one shell -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf D d M : ℝ}
  {Q : Fin N → Fin N → Prop}

private lemma pth_row_add (S : Finset (Fin N)) (R : Fin N → Fin N → Prop)
    (W X Y E G I J : Fin N → Fin N → ℝ) (A t : ℝ) (ha : 0 ≤ A)
    (hx : pth_total S R (fun i j => W i j * X i j) ≤ t)
    (hy : pth_total S R (fun i j => W i j * Y i j) ≤ t)
    (he : pth_total S R (fun i j => W i j * E i j) ≤ t)
    (hg : pth_total S R (fun i j => W i j * G i j) ≤ t)
    (hi : pth_total S R (fun i j => W i j * I i j) ≤ t)
    (hj : pth_total S R J ≤ t) :
    pth_total S R (fun i j => W i j *
      (X i j + Y i j + A * E i j + A * G i j + 2 * I i j) + J i j) ≤ (5 + 2 * A) * t := by
  simp only [mul_add, mul_left_comm (W _ _) A, mul_left_comm (W _ _) (2:ℝ),
    pth_total_add, pth_total_mul]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left he ha,mul_le_mul_of_nonneg_left hg ha,hi,hj]

noncomputable def pth_coef_cost (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (κ : ℝ) (b : Bool) (z : ℝ) (i j : Fin N) :=
  Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j /
    min 1 (spd F L b (Z (L.I.from' b)) i j) * (dvv F L Z i + dvv F L Z j)

theorem pth_compare_row
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : L.Ok F D) (hZ : F.E.Solution Z) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T'))
    (hh : 0 ≤ L.I.h) (hl : 0 ≤ L.ℓ) (hd : d ≤ c) (ha : 0 ≤ Λ)
    (h : pth_comparison F L Z U κ K c' Λ c S₀ S) (hs : pth_selection F L Z U κ K c' d M S Q)
    (b : Bool) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S (Kept F L Z K c' S Q) (fun i j => pth_work_weight F L Z U i j κ z b) ≤
      (5 + 2*Λ)*tiny L d := by
  let R := Kept F L Z K c' S Q
  let W := pth_W F L Z U κ b z
  let J := pth_coef_cost F L Z U κ b z
  have hn := (hF b).two
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < N by omega)) _
  have hz₀ := hε.trans_le hz.1
  have hp := pth_compare_positive F L Z U S P Bs T pad Cf cf D hF ho hZ hU κ b z
  have hcoef : pth_total S R J ≤ tiny L d := by
    obtain ⟨_,_,_,_,hd',hc⟩ := h.coef_change
    refine (pth_total_restrict S R (fun _ _ => True) J (fun _ _ _ => trivial) ?_).trans ?_
    · intro i _ j _ _ _
      have hi := (hp i j).2.2.2.2.2
      have hj := (hp j i).2.2.2.2.2
      have hw : 0 ≤ spd F L b (Z (L.I.from' b)) i j := norm_nonneg _
      unfold J pth_coef_cost Uw charge
      split <;> positivity
    · rw [pth_total_all]
      exact (hc b z hz).trans (pth_tiny_mono hn hh (hd.trans hd'))
  refine (pth_total_mono S R _ (fun i j => W i j * pth_x_cost F L Z U S κ Λ b z i j + J i j)
    ?_).trans ?_
  · intro i hi j hj hij hk
    have hw : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
    have hpij := (hp i j).2.2
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pth_compare_point h ho.order ho.suffix hl hZ b z i hi j hj hij ⟨id,hk.2⟩ hpij.1 hpij.2.1)
      hw) (le_refl (J i j))
  · exact pth_row_add S R W (pth_x_omit_suf F L Z U S b z) (pth_x_omit_step F L Z S b z)
      (pth_x_prop F L Z S b z) (pth_x_err F L Z U S b z) (pth_direct_sup F L Z U b κ z)
      J Λ (tiny L d) ha
      (pth_restrict_sum hs.suf hn hh b z hz (fun i j => (hp i j).1))
      (pth_restrict_sum hs.step hn hh b z hz (fun i j => (hp i j).2.1))
      (pth_restrict_sum hs.prop hn hh b z hz (fun i j => (hp i j).2.2.1))
      (pth_restrict_sum hs.err hn hh b z hz (fun i j => (hp i j).2.2.2.1))
      (pth_restrict_sum hs.dir hn hh b z hz (fun i j => (hp i j).2.2.2.2.1)) hcoef

end ChaosF.Proofs
