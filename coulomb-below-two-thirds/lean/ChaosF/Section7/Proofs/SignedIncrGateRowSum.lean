module

public import ChaosF.Section7.Proofs.SignedIncrGateSuffix
public import ChaosF.Section6.Proofs.GuardRows

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- Individual bounds on the active gate pay for the capped coarse
entries. On uncapped entries the original coarse weights pay directly. -/
theorem signed_incr_capped_row_compare (x u v a b : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hab : a ≤ b)
    (hsmall : x ≤ 2/a) (hbase : x ≤ 1000*(u+v)) :
    x ≤ (1000/a)*(min 1 (b*u)+min 1 (b*v)) := by
  have hb : 0 < b := ha.trans_le hab
  have hm₁ : 0 ≤ min 1 (b*u) := le_min zero_le_one (by positivity)
  have hm₂ : 0 ≤ min 1 (b*v) := le_min zero_le_one (by positivity)
  by_cases hu' : 1 ≤ b*u
  · rw [min_eq_left hu']
    exact hsmall.trans ((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 1000) ha.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  by_cases hv' : 1 ≤ b*v
  · rw [min_eq_left hv']
    exact hsmall.trans ((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 1000) ha.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  rw [min_eq_right (le_of_not_ge hu'),min_eq_right (le_of_not_ge hv')]
  refine hbase.trans ?_
  have hba : 1 ≤ b/a := (le_div_iff₀ ha).2 (by simpa using hab)
  calc
    _ ≤ (1000*(u+v))*(b/a) := le_mul_of_one_le_right (by positivity) hba
    _ = _ := by ring

/-- The actual row sum on the positive multiplier gate is small even
without the stronger selected-pair hypothesis. -/
theorem signed_incr_gate_Lrow_sum {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S) (i j : Fin N) (hi : i∈S)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (hR : 0<scRf N) (hτ : 0<scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hm : 0 < F.mult s (shift Zh ξ) i j) :
    (∑ k∈(Finset.univ.erase i).erase j,F.Lrow s (shift Zh ξ) i k) ≤
      (1000/gz 2 N)*Λ := by
  have hn : 0<N := lt_of_lt_of_le (by decide : 0<2) h.two
  have hN₁ : 1≤N := (by decide : 1≤2).trans h.two
  have h2 := guard_gz_pos N hn 2
  have h3 := guard_gz_pos N hn 3
  have h4 := guard_gz_pos N hn 4
  have h23 := guard_gz_ge N hN₁ (by norm_num : (2:ℝ)≤3)
  have h34 := guard_gz_ge N hN₁ (by norm_num : (3:ℝ)≤4)
  let B := fun k => F.Bw s Zh (Icc F.α F.θ) i k
  let D := fun k => F.Cw s Zh (Icc F.α F.θ) i k/scRf N
  let J := (Finset.univ.erase i).erase j
  have hB (k : Fin N) : 0≤B k := guard_B_nonneg s Zh _ i k hR hτ
  have hC (k : Fin N) : 0≤D k := div_nonneg (guard_C_nonneg s Zh _ i k hR hτ) hR.le
  have hpt (k : Fin N) (hk : k∈J) :
      F.Lrow s (shift Zh ξ) i k ≤ (1000/gz 2 N)*(F.bplus s Zh i k+F.drow s Zh i k) := by
    have hi := (signed_incr_mult_row s (shift Zh ξ) hP hn i j k hk hm).1.le
    have hb := guard_Lrow_bound s Zh ξ P Bs T pad Cf cf h hP hexp hξ i k hR hτ hf hy hu
    have hb' : F.Lrow s (shift Zh ξ) i k ≤ 1000*(B k+D k) := hb.trans_eq (by unfold B D; ring)
    have hh := signed_incr_capped_row_compare _ _ _ _ _ (hB k) (hC k) h2 h23 hi hb'
    have hbump : min 1 (gz 3 N*B k) ≤ F.bplus s Zh i k := by
      unfold Pred.bplus B
      exact min_le_min_left _ (mul_le_mul_of_nonneg_right h34 (hB k))
    change F.Lrow s (shift Zh ξ) i k ≤ (1000/gz 2 N)*
      (F.bplus s Zh i k+min 1 (gz 3 N*F.Cw s Zh (Icc F.α F.θ) i k/scRf N))
    refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add hbump ?_) (by positivity))
    unfold D
    rw [←mul_div_assoc]
  calc
    _ ≤ ∑ k∈J,(1000/gz 2 N)*(F.bplus s Zh i k+F.drow s Zh i k) :=
      Finset.sum_le_sum hpt
    _ = (1000/gz 2 N)*∑ k∈J,(F.bplus s Zh i k+F.drow s Zh i k) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun k _ _ => ?_)).trans ?_
      · exact add_nonneg (le_min zero_le_one (mul_nonneg h4.le (hB k)))
          (le_min zero_le_one (div_nonneg (mul_nonneg h3.le
            (guard_C_nonneg s Zh _ i k hR hτ)) hR.le))
      · refine (Finset.sum_le_sum (fun k _ => ?_)).trans (hS.rows i hi)
        have hc : 0 ≤ F.crow s Zh i k := by
          unfold Pred.crow
          exact le_min zero_le_one (mul_nonneg (guard_gz_pos N hn 16).le
            (add_nonneg (pow_nonneg (hB k) _) (div_nonneg (pow_nonneg
              (guard_C_nonneg s Zh _ i k hR hτ) _) (pow_nonneg hR.le _))))
        linarith

end ChaosF.S7
