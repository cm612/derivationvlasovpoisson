module

public import ChaosF.Section7.Proofs.PthCompareRow
public import ChaosF.Section7.Proofs.PthCompareCard

/-! # Summing over the restart directions and dyadic shells -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf D d M : ℝ}
  {Q : Fin N → Fin N → Prop}

theorem pth_compare_work
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (ho : L.Ok F D) (hZ : F.E.Solution Z) (hU : ∀ i, ContinuousOn (U i) (Icc L.I.b L.T'))
    (hh : 0 ≤ L.I.h) (hl : 0 ≤ L.ℓ) (hd : d ≤ c) (ha : 0 ≤ Λ)
    (h : pth_comparison F L Z U κ K c' Λ c S₀ S) (hs : pth_selection F L Z U κ K c' d M S Q) :
    pth_total S (Kept F L Z K c' S Q)
      (fun i j => |pairWork F L Z U false i j - pairWork F L Z U true i j|) ≤
        Λ * ((8 * logScale N) * (2 * ((5 + 2*Λ) * tiny L d))) := by
  let R := Kept F L Z K c' S Q
  let V := fun (z : ℝ) (b : Bool) i j => pth_work_weight F L Z U i j κ z b
  let Y := fun (z : ℝ) i j => ∑ b, V z b i j
  let H := (5 + 2*Λ)*tiny L d
  have ht : 0 ≤ tiny L d := by unfold tiny likelihoodScale; positivity
  have hh₀ : 0 ≤ H := by unfold H; positivity
  have hn := (hF false).two
  have hβ := (hF false).env.beta
  have hy (z) (hz : z ∈ shells F.E N) : pth_total S R (Y z) ≤ 2*H := by
    have hb (b) : pth_total S R (V z b) ≤ H :=
      pth_compare_row hF ho hZ hU hh hl hd ha h hs b z (pth_work_shell_range F hn hβ z hz)
    unfold Y
    rw [pth_total_sum S R _ (V z), Fintype.sum_bool, two_mul]
    exact add_le_add (hb _) (hb _)
  obtain ⟨A,_,hA,hA',_,hw⟩ := h.work_diff
  refine (pth_total_mono S R _ (fun i j => A * ∑ z ∈ shells F.E N, Y z i j)
    (fun i hi j hj hij hk => hw i hi j hj hij ⟨id,hk.2⟩)).trans ?_
  rw [pth_total_mul, pth_total_sum S R _ Y]
  have hc := pth_compare_card F hn hβ
  have hs' : (∑ z ∈ shells F.E N, pth_total S R (Y z)) ≤ 8*logScale N * (2*H) := by
    refine (Finset.sum_le_sum hy).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hlog := st_logScale_one hn
  exact (mul_le_mul_of_nonneg_left hs' hA).trans
    (mul_le_mul_of_nonneg_right hA' (mul_nonneg ((Nat.cast_nonneg _).trans hc) (by positivity)))

end ChaosF.Proofs
