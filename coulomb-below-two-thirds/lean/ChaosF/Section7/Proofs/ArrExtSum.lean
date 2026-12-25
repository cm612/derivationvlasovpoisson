module

public import ChaosF.Section7.Proofs.ArrExtBound
public import ChaosF.Section7.Proofs.ArrRaise
public import ChaosF.Section7.Proofs.ArrCollect

/-! # External field in the propagation sums -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_ext_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k * (extA F L χ back Z i + extA F L χ back Z k) ≤ Λ₁ * (L.nn * scTau L.nn ^ 3 * L.sq) := by
  have hk := zero_lt_one.trans_le hκ
  obtain ⟨R,hR,n,hpoint⟩ := arr_ext_point P Bs T pad Cf cf χ hχ
  obtain ⟨n',hρ⟩ := arr_probe_scales Cf κ hk Bs
  have ht := arr_tube_data P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  have he := arr_ext_event P hP Bs T pad Cf cf κ (a+1) χ hχ hk (by linarith)
  refine arr_raise (arr_collect (a:=a) ht he) (768*R) 3 0 (n+n'+3) (by positivity) ?_
  intro N hn F L b Z Λ A B _ S₀ S h ho _ hA _ hpoly hdata z hz
  obtain ⟨⟨Y,hy,_,_,htube⟩,M,hm,_,_,C,hC,X,hX,Bad,D,hfix,hsmall⟩ := hdata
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
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let f (c : arr_ExtColour N) (i j k : Fin N) :=
    R * arr_ext_part_sum F L b χ Z S κ z c (D c) i j k
  let x (i j k : Fin N) := W i j * (Tw F L b Z (Icc F.α F.θ) i k *
    (extA F L χ b Z i + extA F L χ b Z k))
  let U := (N:ℝ)*scTau N^3*L.sq
  have hU : 0 ≤ U :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      (show 0 ≤ scTau N from Real.rpow_nonneg (Nat.cast_nonneg _) _) _)) (Real.sqrt_nonneg _)
  have hy' := hy.1
  have hc := hC.1
  have hx := hX.1
  let K := 1+C*X*(2*(Y+1))
  have hK : 0 ≤ K := by unfold K; positivity
  have hf (c : arr_ExtColour N) (i j k : Fin N) : 0 ≤ f c i j k := by
    apply mul_nonneg hR.le
    unfold arr_ext_part_sum arr_ext_part
    split
    · exact mul_nonneg (arr_ext_W_nn ..) (hg c i j k)
    · exact le_rfl
  have hb (c) (hgood : ¬ Bad c) :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k) ≤ R*(K*U) := by
    unfold f
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (arr_ext_bound F L b χ Z S κ z Y C X hz htube h ho hk.le
      hρ' hy' hc hx c (D c) (hg c) (hfix c hgood)) hR.le
  simp_rw [Finset.mul_sum]
  refine (arr_ext_recover (by omega) S Bad D hsmall x f (R*(K*U)) (by positivity) hf hb ?_).trans ?_
  · intro i hi j hj k hkk c hmatch h₁ h₂ h₃ d h₄ h₅ h₆
    obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hkk
    have hki := (Finset.mem_erase.mp hk').1
    have hmatch' := (arr_ext_match_mem hki.symm hkj.symm hmatch).2.2.2
    unfold f
    rw [arr_ext_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch hi hj' h₁ h₂ h₃,
      arr_ext_part_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hki.symm hkj.symm hmatch' hi hj' h₄ h₅ h₆]
    exact hpoint F N L b (by omega) h ho Z i j k hji.symm hki.symm hkj.symm c hmatch _
      (arr_ext_W_nn ..)
  · have hcoeff : K ≤ 3*(1+A)^3 := by
      have hC' : C ≤ 1+A := by linarith [hC.2,hm.2]
      have hX' : X ≤ 1+A := by linarith [hX.2,hm.2]
      have hY' : Y+1 ≤ 1+A := by linarith [hy.2]
      calc
        K ≤ (1+A)^3+(1+A)*(1+A)*(2*(1+A)) := by
          unfold K
          exact add_le_add (one_le_pow₀ (by linarith)) (by gcongr)
        _ = _ := by ring
    rw [pow_zero,mul_one] at hpoly
    change 256*(R*(K*U)) ≤ B*U
    calc
      _ ≤ 256*(R*(3*(1+A)^3*U)) := by gcongr
      _ = 768*R*(1+A)^3*U := by ring
      _ ≤ B*U := mul_le_mul_of_nonneg_right hpoly hU

end ChaosF.Proofs
