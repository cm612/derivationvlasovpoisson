module
public import ChaosF.Section7.Proofs.CurShiftFrozenShellCap
public import ChaosF.Section7.Proofs.CurShiftMultDegree
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped NNReal RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

noncomputable def curFinePrice (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r : ℝ) (frozen : Bool) (p : Config N×(Fin N→Pos)) (i j : Fin N) : ℝ :=
  if curShiftFine F L χ B r frozen p i j then charge N/r^2 else 0

noncomputable def curFineWorkPrice (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (B r : ℝ) (p : Config N×(Fin N→Pos)) (i j : Fin N) : ℝ :=
  if curShiftFine F L χ B r true p i j then charge N/r else 0

noncomputable def curMultCount (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  ∑ k∈(Finset.univ.erase i).erase j,if 1≤gz 2 N*F.Lrow s Z i k then 1 else 0

set_option maxHeartbeats 650000 in
theorem cur_shift_pair_combined {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Lip : ℝ≥0) (hLip : LipschitzWith Lip χ)
    (hP : F.P.Ok) (hε : 0<F.E.ε N) (hr : 0<rCur L) (hεr : F.E.ε N≤rCur L/16)
    (hRr : 32*scRf N≤rCur L) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hερ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N) (hspace : 3*scRf N≤scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4) (hsv : 2*Cf*scTau N≤scBf N/8)
    (A : ℝ) (hA : 0≤A)
    (hk : ∀ x y : Pos,y≠0→‖y‖≤‖x‖→‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖≤
      A*‖x-y‖*pth_work_profile (F.E.ε N) ‖y‖*((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (B : ℝ) (hh : 0<L.I.h) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (p : Config N×(Fin N→Pos)) (hξ : ∀ k,‖p.2 k‖≤1) (i j : Fin N)
    (hdens : 0<F.mult L.I.a (shift p.1 p.2) i j→
      F.den L.I.a (shift p.1 p.2) i j=1 ∧ F.den L.I.a (shift p.1 p.2) j i=1)
    (hi : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 i j t‖+L.I.h*‖deriv (Tcur F L χ p.1 i j) t‖≤B)
    (hj : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 j i t‖+L.I.h*‖deriv (Tcur F L χ p.1 j i) t‖≤B) :
    let Z := shift p.1 p.2
    let J := Icc L.I.a L.I.b
    let D := curShiftD F L χ Lip Cf p.1 Z i j+curShiftD F L χ Lip Cf p.1 Z j i
    let W := ∑ r∈shells F.E N,∑ f : Bool,curFinePrice F L χ B r f p i j
    let U := ∑ r∈shells F.E N,curFineWorkPrice F L χ B r p i j
    |F.mult L.I.a Z i j*F.work L.I.a Z J i j-F.workAt L.I.a Z (ycur F L χ p.1 Z i j) J i j|≤
      448*A*Cf*D*W+
      224*(2+max 0 (Bs 0))*Cf*U*(curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i) := by
  classical
  intro Z J D W U
  have hz : 0≤D := by
    have ha : L.I.a∈J := ⟨le_rfl,hL.order⟩
    have H₁ := cur_shift_position_error L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hε hr hεr hRr hexp p.1 p.2 hξ i j L.I.a ha
    have H₂ := cur_shift_position_error L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hε hr hεr hRr hexp p.1 p.2 hξ j i L.I.a ha
    exact add_nonneg ((norm_nonneg _).trans H₁) ((norm_nonneg _).trans H₂)
  have hW : 0≤W := by unfold W curFinePrice; exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>by split_ifs <;> positivity [show 0≤charge N by unfold charge; positivity]
  let m := F.mult L.I.a Z i j
  let w := F.work L.I.a Z J i j
  let wf := F.workAt L.I.a Z (ycur F L χ p.1 Z i j) J i j
  let C := 224*(2+max 0 (Bs 0))*Cf
  have hC : 0≤C := by unfold C; positivity [hF.env.data.C_pos]
  have hm := cap_mult_unit L.I.a Z hP i j
  have hcount : 0≤curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i := by
    unfold curMultCount
    exact add_nonneg (Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num) (Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num)
  have hmult : 1-m≤curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i := by
    by_cases h : m=1
    · rw [h,sub_self]; exact hcount
    · obtain ⟨k,hk,hbad⟩ := cur_shift_mult_bad L.I.a Z hP i j h
      have hp (a b : Fin N) (k : Fin N) (hk : k∈(Finset.univ.erase a).erase b) (hf : 1≤gz 2 N*F.Lrow L.I.a Z a k) :
          1≤curMultCount F L.I.a Z a b := by
        unfold curMultCount
        have H := Finset.single_le_sum (f:=fun l=>if 1≤gz 2 N*F.Lrow L.I.a Z a l then (1:ℝ) else 0)
          (fun _ _=>by split_ifs <;> norm_num) hk
        rwa [if_pos hf] at H
      have hb : 1≤curMultCount F L.I.a Z i j+curMultCount F L.I.a Z j i := by
        rcases hbad with hf|hf
        · exact (hp i j k hk hf).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num))
        · have hk' : k∈(Finset.univ.erase j).erase i := by simpa [Finset.mem_erase,and_comm,and_left_comm] using hk
          exact (hp j i k hk' hf).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _=>by split_ifs <;> norm_num))
      exact (by linarith [hm.1] : 1-m≤1).trans hb
  have hcap : |wf|≤C*U := cur_frozen_shell_cap L P Bs T pad Cf cf Λ hF hL hP χ hχ hε hερ hρR hspace hsv hh B hB hBv p i j hi hj
  have hdiff : m*|w-wf|≤448*A*Cf*D*W := by
    by_cases hpos : 0<m
    swap
    · have he : m=0 := le_antisymm (le_of_not_gt hpos) hm.1
      rw [he,zero_mul]
      positivity [hF.env.data.C_pos]
    obtain ⟨hd1,hd2⟩ := hdens hpos
    have hY (t : ℝ) (ht : t∈J) :
        ‖Tcur F L χ p.1 i j t-Tcur F L χ p.1 j i t‖≤scRf N ∧
        ‖deriv (Tcur F L χ p.1 i j) t-deriv (Tcur F L χ p.1 j i) t‖≤scBf N/8 := by
      have H₁ := hi t ht
      have H₂ := hj t ht
      have H₃ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ p.1 i j) t))
      have H₄ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ p.1 j i) t))
      refine ⟨(norm_sub_le _ _).trans (by linarith),?_⟩
      apply le_of_mul_le_mul_left _ hh
      exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh.le).trans (by nlinarith [norm_nonneg (Tcur F L χ p.1 i j t),norm_nonneg (Tcur F L χ p.1 j i t)])
    have H := cur_shift_pair L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hP hε hr hεr hRr hexp hερ hρR hspace hs hsv A hA hk p.1 p.2 hξ i j hd1 hd2 hY
    have hWe : curShiftW F L χ p.1 Z i j=W := by
      unfold curShiftW W curFinePrice
      by_cases hfast : scBf N<‖(F.rel L.I.a Z i j F.α).2‖
      · rw [if_pos hfast]
        apply Finset.sum_congr rfl
        intro r _
        rw [Fintype.sum_bool]
        have he0 : curShiftFine F L χ B r false p i j↔∃ t∈J,‖(F.dz L.I.a Z i j t).1‖≤2*r := by
          unfold curShiftFine; exact ⟨fun H=>H.2,fun H=>⟨hfast,H⟩⟩
        have he1 : curShiftFine F L χ B r true p i j↔∃ t∈J,‖ycur F L χ p.1 Z i j t‖≤2*r := by
          unfold curShiftFine; exact ⟨fun H=>H.2.2.2,fun H=>⟨hfast,hi,hj,H⟩⟩
        simp only [he0,he1,add_comm,J]
      · have hnot (r : ℝ) (f : Bool) : ¬curShiftFine F L χ B r f p i j := fun H=>hfast H.1
        simp [hfast,hnot]
    change |w-wf|≤448*A*Cf*D*curShiftW F L χ p.1 Z i j at H
    rw [hWe] at H
    exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans H
  change |m*w-wf|≤_
  calc
    _ ≤ |m*(w-wf)|+|(m-1)*wf| := by
      have H := abs_add_le (m*(w-wf)) ((m-1)*wf)
      rwa [show m*(w-wf)+(m-1)*wf=m*w-wf by ring] at H
    _ = m*|w-wf|+(1-m)*|wf| := by rw [abs_mul,abs_mul,abs_of_nonneg hm.1,abs_of_nonpos (sub_nonpos.mpr hm.2),neg_sub]
    _ ≤ _ := add_le_add hdiff ((mul_le_mul hmult hcap (abs_nonneg _) hcount).trans_eq (by unfold C; ring))

end ChaosF.Proofs
