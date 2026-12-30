module

public import ChaosF.Section7.Proofs.HatPropExtBound
public import ChaosF.Section7.Proofs.HatPropExtEvent
public import ChaosF.Section7.Proofs.HatTestsAssembly
public import ChaosF.Section7.Proofs.ArrHatAdjProof
public import ChaosF.Section7.Proofs.ArrRaise
public import ChaosF.Section7.Proofs.ArrCollect

/-! # External field in the propagation sums -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

set_option maxHeartbeats 800000 in
theorem w2_hat_prop_ext (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propExt κ χ) := by
  apply arr_hat_assemble hP ha
  intro Cl ml Ct mt C₀ m₀ hC₀
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨R,hR,n,hpoint⟩ := arr_ext_point P Bs T pad Cf cf χ hχ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  obtain ⟨nV,hV⟩ := arr_visit_speed P Bs T pad Cf cf
  obtain ⟨C,_,hC,_,mc,nc,he⟩ := w2_hat_ext_event P hP Bs T pad Cf cf κ (a+1+1) χ hχ hκ
    (by linarith) Cl ml Ct mt
  obtain ⟨D,hD,md,nd,hadj⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+1+1) (by linarith)
  let B := 1+C+D+C₀
  let m := mc+md+m₀
  let K₁ := (768*R+1)*(1+B)^3+B
  refine ⟨K₁,1,by dsimp [K₁,B]; positivity,one_pos,3*m,n+n'+nV+nc+nd+3,?_⟩
  intro F N L hn h hout
  let b := false
  have ho : ∃ T, L.Ok F T := ⟨_,hout.1⟩
  have hlog := st_logScale_one h.two
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp (he F N L (by omega) h hout)
    (hadj F N L (by omega) h ⟨_,hout⟩)) ?_
  intro Zh ξ HH
  dsimp only
  intro S₀ hprice hrow
  let Z := shift Zh ξ
  let Y₀ := arr_hat_y F L χ Zh Z
  obtain ⟨Oe,hOe,hE⟩ := HH.1 S₀ hprice hrow
  obtain ⟨Oa,hOa,ha'⟩ := HH.2
  let U₀ := logScale N^m
  have hU₀ : 1 ≤ U₀ := one_le_pow₀ hlog
  have hUpos : 0 < U₀ := by linarith
  have hm (c : ℝ) (k : ℕ) (hc : 0 ≤ c) (hk : k ≤ m) : c*logScale N^k ≤ c*U₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hk) hc
  have hCC := hm C mc hC.le (by dsimp [m]; omega)
  have hDD := hm D md hD.le (by dsimp [m]; omega)
  have hC₀₀ := hm C₀ m₀ hC₀.le (by dsimp [m]; omega)
  have hpow : logScale N^(3*m) = U₀^3 := by rw [show 3*m = m*3 by ring,pow_mul]
  refine ⟨Oe ∪ Oa,?_ ,?_⟩
  · have hsum : (C*logScale N^mc+D*logScale N^md) ≤ K₁*logScale N^(3*m) := by
      rw [hpow]
      have hBd : C+D ≤ B := by dsimp [B]; linarith
      have hK : B ≤ K₁ := by
        dsimp [K₁]
        exact le_add_of_nonneg_left (by dsimp [B]; positivity)
      have hw : U₀ ≤ U₀^3 := le_self_pow₀ hU₀ (by decide : 3 ≠ 0)
      have h₁ : C*logScale N^mc+D*logScale N^md ≤ B*U₀ := by
        exact (add_le_add hCC hDD).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hBd hUpos.le)
      exact h₁.trans (mul_le_mul hK hw hUpos.le (hK.trans' (hBd.trans' (by positivity))))
    have hc : ((Oe ∪ Oa).card:ℝ) ≤ (Oe.card:ℝ)+Oa.card := by exact_mod_cast Finset.card_union_le Oe Oa
    refine (hc.trans (add_le_add hOe hOa)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hp)
  intro S S' hSS₀ hav hSS' hCo Λ₁ hΛ z hz
  have hS₁ : S ⊆ S₀ \ Oe := fun i hi => Finset.mem_sdiff.mpr
    ⟨hSS₀ hi,fun h => hav i hi (Finset.mem_union_left _ h)⟩
  obtain ⟨Ce,hCe,X,hX,Bad,Del,hfix,hsmall⟩ := hE S hS₁
  let A := C₀*logScale N^m₀
  have hA : 0 < A := by dsimp [A]; positivity
  have hAdj (i) (hi : i ∈ S) (j) (hj : j ∈ S)
      (hf : Fine F L false Z Y₀ κ z (Icc L.I.b L.T') i j) :
      j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j :=
    ha' z hz.2 i (fun h => hav i hi (Finset.mem_union_right _ h))
      j (fun h => hav j hj (Finset.mem_union_right _ h)) hf
  have hSpd := hV F N L false (by omega) h Z S' S A hSS' hCo
  have hρ' := (hρ N (by omega) h.two).2.2.1
  have hI : L.I.InTime F.E.T := by
    obtain ⟨_,hl⟩ := ho
    exact ⟨h.ok.start.trans hl.start,hl.order,hl.suffix.trans (hl.stop.trans h.ok.stop),hl.len⟩
  have hh : 0 < L.I.h := lt_of_lt_of_le (by
    have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    exact inv_pos.mpr hn') (arr_ext_scales L h.two ho).1
  have hg (c : arr_ExtColour N) (i j k : Fin N) :
      0 ≤ arr_ext_part_cost F L b χ Z (arr_ext_J c) i j k :=
    arr_ext_cost_nn F L b ((arr_ext_meas h.two h.env hI hh b χ hχ (arr_ext_J c)).2.2 Z) _ _
  let W := Ww F L b Z Y₀ κ z (Icc L.I.b L.T')
  let f (c : arr_ExtColour N) (i j k : Fin N) :=
    R * w2_hat_ext_part_sum F L b χ Z Y₀ S κ z c (Del c) i j k
  let x (i j k : Fin N) := W i j * (Tw F L b Z (Icc F.α F.θ) i k *
    (extA F L χ b Z i + extA F L χ b Z k))
  let U := (N:ℝ)*scTau N^3*L.sq
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (show 0 ≤ scTau N from Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) (Real.sqrt_nonneg _)
  have hy' := hA
  have hc := hCe.1
  have hx := hX.1
  let K := 1+Ce*X*(2*(A+1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hf (c : arr_ExtColour N) (i j k : Fin N) : 0 ≤ f c i j k := by
    apply mul_nonneg hR.le
    unfold w2_hat_ext_part_sum arr_ext_part
    split
    · exact mul_nonneg (w2_hat_ext_W_nn ..) (hg c i j k)
    · exact le_rfl
  have hb (c) (hgood : ¬ Bad c) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k) ≤ R*(K*U) := by
    unfold f
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (w2_hat_ext_bound F L b χ Z Y₀ S κ z A Ce X hz S' hSS' hCo hAdj hSpd h ho hk.le
      hρ' hy' hc hx c (Del c) (hg c) (hfix c hgood)) hR.le
  simp_rw [Finset.mul_sum]
  refine (arr_ext_recover (by omega) S Bad Del hsmall x f (R*(K*U)) (by positivity) hf hb ?_).trans ?_
  · intro i hi j hj k hkk c hmatch h₁ h₂ h₃ d h₄ h₅ h₆
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hkk
    have hki := (Finset.mem_erase.mp hk').1
    have hmatch' := (arr_ext_match_mem hki.symm hkj.symm hmatch).2.2.2
    unfold f
    rw [w2_hat_ext_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch hi hj' h₁ h₂ h₃,
      w2_hat_ext_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch' hi hj' h₄ h₅ h₆]
    exact hpoint F N L b (by omega) h ho Z i j k hji.symm hki.symm hkj.symm c hmatch _
      (w2_hat_ext_W_nn ..)
  · have hBU (x : ℝ) (hx : x ≤ B) : x*U₀ ≤ B*U₀ := mul_le_mul_of_nonneg_right hx hUpos.le
    have hCB : C ≤ B := by dsimp [B]; linarith only [hD.le,hC₀.le]
    have hAB : C₀ ≤ B := by dsimp [B]; linarith only [hC.le,hD.le]
    have hc₁ : Ce ≤ B*U₀ := hCe.2.trans (hCC.trans (hBU C hCB))
    have hx₁ : X ≤ B*U₀ := hX.2.trans (hCC.trans (hBU C hCB))
    have hA₁ : A ≤ B*U₀ := hC₀₀.trans (hBU C₀ hAB)
    have hB₀ : 0 ≤ B := hC.le.trans hCB
    have hpos : 0 ≤ (1+B)*U₀ := by positivity
    have hKbound : K ≤ 3*((1+B)*U₀)^3 := by
      have hbase : 1 ≤ (1+B)*U₀ := one_le_mul_of_one_le_of_one_le (by linarith only [hB₀]) hU₀
      have hpower : 1 ≤ ((1+B)*U₀)^3 := one_le_pow₀ hbase
      have hUle : B*U₀ ≤ (1+B)*U₀ :=
        mul_le_mul_of_nonneg_right (by linarith only []) hUpos.le
      have h1 : A+1 ≤ (1+B)*U₀ := by
        rw [add_mul,one_mul,add_comm U₀]
        exact add_le_add hA₁ hU₀
      have h2 : Ce ≤ (1+B)*U₀ := hc₁.trans hUle
      have h3 : X ≤ (1+B)*U₀ := hx₁.trans hUle
      calc K ≤ ((1+B)*U₀)^3+((1+B)*U₀)*((1+B)*U₀)*(2*((1+B)*U₀)) := by
            unfold K
            exact add_le_add hpower
              (mul_le_mul (mul_le_mul h2 h3 hX.1.le (by positivity))
                (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity) (by positivity))
        _ = _ := by ring
    change 256*(R*(K*U)) ≤ Λ₁*U
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hΛ hU)
    rw [hpow]
    have hh : 768*R*(1+B)^3 ≤ K₁ := by
      dsimp [K₁]
      have hh₀ : 0 ≤ (1+B)^3 := pow_nonneg (by linarith only [hB₀]) _
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hh₀).trans
        (le_add_of_nonneg_right hB₀)
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKbound hU) hR.le) (by norm_num))
      (by rw [show 256*(R*(3*((1+B)*U₀)^3*U)) = (768*R*(1+B)^3)*U₀^3*U by ring];
          gcongr)

end ChaosF.Proofs
