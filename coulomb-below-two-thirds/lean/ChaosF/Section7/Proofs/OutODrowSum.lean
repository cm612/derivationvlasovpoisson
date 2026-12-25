module

public import ChaosF.Section7.Proofs.OutOGFirst
public import ChaosF.Section7.Proofs.OutORows
public import ChaosF.Section7.Proofs.OutOScale

/-! # Recovering both full derivative rows from their partial prices -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

noncomputable def out_o_budget {N : ℕ} (L : Restart N) :=
  N * scTau N^3 * L.sq / scLam N + scTau N^2

theorem out_o_drow_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z : ℝ) (S : Finset (Fin N))
    {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf A B : ℝ}
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ A, L.Ok F A)
    (houter : L.Outer) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hc : out_o_YControl F L b Z y κ S (out_o_drow F L b) A)
    (hg : out_o_sum F L b Z y κ z S (out_o_Grep F L b Z) ≤ B * scTau N^2) :
    out_o_sum F L b Z y κ z S (fun i _ k => Drow F L b Z i + Drow F L b Z k) ≤
      A*(N*scTau N^3*L.sq/scLam N) + B*scTau N^2 := by
  obtain ⟨_,hok⟩ := ho
  have hI : L.I.InTime F.E.T :=
    ⟨h.ok.start.trans hok.start,hok.order,hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  let U (i _ k : Fin N) := Drow F L b Z i + Drow F L b Z k
  let V := out_o_Grep F L b Z
  let p (i j k : Fin N) := scLam N * (U i j k + (-1) * V i j k)
  let D := out_o_sum F L b Z y κ z S
  have hp : D p ≤ A*(N*scTau N^3*L.sq) := by
    apply hc z hz
    intro i _ j hj k hk J K hd hu
    unfold p U V
    rw [neg_one_mul,← sub_eq_add_neg]
    exact out_o_drow_point F L b Z h.env hI (out_o_G_rr h.two L houter) i j k
      (Finset.mem_erase.mp hj).1.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
      (Finset.mem_erase.mp hk).1.symm J K hd hu
  have he : D p = scLam N * (D U + (-1) * D V) := by
    unfold p D
    rw [out_o_sum_mul,out_o_sum_add,out_o_sum_mul]
  have hl : 0 < scLam N := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (show 0 < N by have := h.two; omega)) _
  rw [he,← le_div_iff₀' hl] at hp
  change D V ≤ B * scTau N^2 at hg
  change D U ≤ _
  rw [← mul_div_assoc]
  linarith only [hp,hg]

theorem out_o_drow_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ _ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_sum F L b Z (ypos F L b Z) κ z S
          (fun i _ k => Drow F L b Z i + Drow F L b Z k) ≤ A * out_o_budget L := by
  have hc := out_o_drow_control P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have hg := out_o_grep P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect hc hg) 1 1 0 0 (by norm_num) ?_
  intro N _ F L b Z Λ A B _ S₀ S h ho _ _ hab _ hdata houter z hz
  obtain ⟨⟨Y,hy,_,_,h₁⟩,M,hm,_,_,h₂⟩ := hdata
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hl : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply le_trans (out_o_drow_sum F L b Z _ κ z S h ho houter hz (h₁ houter) (h₂ houter z hz))
  rw [out_o_budget,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hy.2.trans hab) (by positivity))
    (mul_le_mul_of_nonneg_right (hm.2.trans hab) (sq_nonneg _))

end ChaosF.Proofs
