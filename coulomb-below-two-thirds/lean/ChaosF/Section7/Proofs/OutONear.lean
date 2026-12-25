module

public import ChaosF.Section7.Proofs.OutONearSum
public import ChaosF.Section7.Proofs.OutOScale

/-! # The near clause of the outer tests -/

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set Classical

theorem out_o_near_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ _ _ S₀ S => L.Outer →
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), scTau L.nn * ∑ i ∈ S,
        ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E b (Z i) (Z j)),
          Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j *
            ∑ k ∈ (S.erase i).erase j, Tw F L b Z (Icc L.I.b L.T') i k *
              out_o_near_term F L b Z S₀ Λ i j k ≤ tiny L eta := by
  have hc := out_o_near_control P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have hf := arr_repeat_first P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  have hs := out_o_repeat_second P hP Bs T pad Cf cf κ (a+1+1) hκ (by linarith)
  intro Cl ml Ct mt
  obtain ⟨C,c,hC,hc',m,n,hgood⟩ := arr_collect hc (arr_collect hf hs) Cl ml Ct mt
  let K := (3+|Ct|)*C
  obtain ⟨n',hsc⟩ := out_o_scale K (mt+m) (by unfold K; positivity)
  refine ⟨C,c,hC,hc',m,n+n',?_⟩
  intro F N L b hn h hok
  obtain ⟨G,hG,hret⟩ := hgood F N L b (by omega) h hok
  refine ⟨G,hG,?_⟩
  intro Z hZ S₀ hp hr
  obtain ⟨O,hO,ht⟩ := hret Z hZ S₀ hp hr
  refine ⟨O,hO,?_⟩
  intro S hS houter z hz
  obtain ⟨⟨A,hA,_,_,hcontrol⟩,D,hD,_,_,⟨B,hB,_,_,hfirst⟩,R,hR,_,_,hsecond⟩ := ht S hS
  rw [← out_o_sum_filt]
  have hsum := out_o_near_sum F L b Z S₀ S κ z (Ct*logScale N^mt) (ypos F L b Z) h ⟨_,hok⟩ hz
    (hcontrol houter) (hfirst z hz) (hsecond z hz)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hLam : 0 ≤ scLam N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hl := st_logScale_one h.two
  have hmt : 1 ≤ logScale N^mt := one_le_pow₀ hl
  have hlt : 0 ≤ logScale N^mt := by positivity
  have hle : 3 ≤ (3+|Ct|)*logScale N^mt :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_mul_of_one_le_right (by positivity) hmt)
  have hie : max 1 (Ct*logScale N^mt) ≤ (3+|Ct|)*logScale N^mt :=
    max_le (by linarith) (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Ct]) hlt)
  refine le_trans (mul_le_mul_of_nonneg_left hsum hτ) (le_trans ?_ (hsc (by omega) L houter))
  apply mul_le_mul_of_nonneg_left _ hτ
  rw [mul_add,show K*logScale N^(mt+m) = ((3+|Ct|)*logScale N^mt)*(C*logScale N^m)
    by unfold K; rw [pow_add]; ring]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul hie hA.2 hA.1.le (by linarith)) (by positivity)
  · have hlow := mul_le_mul_of_nonneg_right hle hD.1.le
    have hd := mul_le_mul_of_nonneg_left hD.2 (show 0 ≤ (3+|Ct|)*logScale N^mt by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith only [hlow,hd,hB.2,hR.2]) (sq_nonneg _)

end ChaosF.Proofs
