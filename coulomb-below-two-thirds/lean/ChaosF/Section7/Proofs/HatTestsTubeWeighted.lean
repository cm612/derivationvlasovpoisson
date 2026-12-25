module

public import ChaosF.Section7.Proofs.HatTestsTubeSmall
public import ChaosF.Section7.Proofs.HatTestsVisitSums
public import ChaosF.Section6.Proofs.CurrentOffGoodAnd

/-! # The exact translated Tubes.weighted clause -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

/-- Above unit radius, the global visit mass is already smaller
than the requested large-radius term. -/
theorem hat_tests_tube_large {F : Pred} {N : ℕ} (L : Restart N)
    (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ z Λ : ℝ) (hz : 0 < z) (hΛ : 0 ≤ Λ) (R : Fin N → Prop)
    (hm : ∑ i ∈ S, ∑ j ∈ S.erase i,
        Uw F L false Z y κ z (Icc L.I.b L.T') i j / min 1 (spd F L false Z i j) ≤
        Λ*(N*scTau N*z)) :
    ∑ i ∈ S.filter R, ∑ j ∈ S.erase i, Ww F L false Z y κ z (Icc L.I.b L.T') i j ≤ Λ*(N*scTau N) := by
  let U := Uw F L false Z y κ z (Icc L.I.b L.T')
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  have hU (i j : Fin N) : 0 ≤ U i j := by
    unfold U Uw
    split_ifs <;> first | positivity [hz.le] | (unfold charge; positivity)
  have hU' (i j : Fin N) : U i j ≤ U i j/min 1 (spd F L false Z i j) := by
    by_cases hf : Fine F L false Z y κ z (Icc L.I.b L.T') i j
    · have hB : 0 < scBf N := by
        by_cases hN : 0 < N
        · have hn : 0 < (N:ℝ) := by exact_mod_cast hN
          exact Real.rpow_pos_of_pos hn _
        · have hne := hf.1
          have hn : N = 0 := by omega
          subst N
          exact Fin.elim0 i
      have hs : 0 < spd F L false Z i j := (div_pos hB (by norm_num)).trans_le hf.2.1
      exact (le_div_iff₀ (lt_min one_pos hs)).mpr (mul_le_of_le_one_right (hU i j) (min_le_left _ _))
    · simp [U,Uw,hf]
  have hW (i j : Fin N) : W i j = U i j / z := by
    unfold W U Ww Uw
    split_ifs <;> first | rw [div_div, pow_two] | exact (zero_div z).symm
  change ∑ i ∈ S.filter R, ∑ j ∈ S.erase i, W i j ≤ _
  simp_rw [hW, ← Finset.sum_div]
  apply (div_le_iff₀ hz).mpr
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => Finset.sum_nonneg (fun j _ => hU i j))).trans ?_
  exact ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hU' i j))).trans hm).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem hat_tests_tube_weighted (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let y := fun i j t => ypos F L false Z i j t +
          if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧ ∀ S ⊆ Oᶜ,
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (w : Phase) (r u a b : ℝ),
            F.α ≤ a → a ≤ b → b ≤ F.θ → (b-a)*(1+‖w.2‖) ≤ scTau N →
            scRf N ≤ r → r/scTau N ≤ u →
            ∑ i ∈ S.filter (Hits F L false Z w r u a b), ∑ j ∈ S.erase i,
              Ww F L false Z y κ z (Icc L.I.b L.T') i j ≤
              (C*logScale N^m)*(charge N/z^2 +
                if r ≤ scTau N then N*scTau N^2*r^2*min 1 (u^4) else N*scTau N*r^3) := by
  obtain ⟨A,hA,m,N₁,hsmall⟩ := hat_tests_tube_small P hP Bs T pad Cf cf κ (a+1) Cl ml hκ (by linarith) χ hχ
  obtain ⟨B,hB,n,N₂,hbig⟩ := hat_tests_visit_sums P hP Bs T pad Cf cf κ (a+1) Cl ml hκ (by linarith) χ hχ
  refine ⟨A+B,add_pos hA hB,max m n,N₁+N₂,?_⟩
  intro F N L hn h hOut
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)) (by norm_num [eta])
  have hl := st_logScale_one h.two
  let l := logScale N
  have hl0 : 0 ≤ l := by exact zero_le_one.trans hl
  let C := (A+B)*l^(max m n)
  have hC : 0 ≤ C := by unfold C; positivity [show 0 ≤ l by linarith]
  have hA' : A*l^m ≤ A*l^(max m n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_left _ _)) hA.le
  have hB' : B*l^n ≤ B*l^(max m n) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right _ _)) hB.le
  have hsum : A*l^m + B*l^n ≤ C := by
    unfold C
    rw [add_mul]
    exact add_le_add hA' hB'
  have hA_C : A*l^m ≤ C := (le_add_of_nonneg_right (by positivity : 0 ≤ B*l^n)).trans hsum
  have hB_C : B*l^n ≤ C := (le_add_of_nonneg_left (by positivity : 0 ≤ A*l^m)).trans hsum
  obtain ⟨G,hG,hout,Gh,hGh,hGhp,hcond⟩ :=
    current_offgood_and hp (hsmall F N L (by omega) h hOut) (hbig F N L (by omega) h hOut)
  refine ⟨G,hG,?_,Gh,hGh,hGhp,hcond⟩
  rintro ⟨Zh,ξ⟩ hp'
  have hpairs := hout (Zh,ξ) hp' 
  obtain ⟨⟨O₁,hO₁,hsmall'⟩,O₂,hO₂,hbig'⟩ := hpairs
  refine ⟨O₁ ∪ O₂,?_ ,?_⟩
  · have hcard : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card:ℝ) + O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    refine (hcard.trans (add_le_add hO₁ hO₂)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsum (by linarith)
  · intro S hS z hz w r u a b ha' hab hb' hlen hr hu
    have hS₁ : S ⊆ O₁ᶜ := fun i hi => Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp (hS hi))
      (Finset.mem_union_left _ h))
    have hS₂ : S ⊆ O₂ᶜ := fun i hi => Finset.mem_compl.mpr (fun h => (Finset.mem_compl.mp (hS hi))
      (Finset.mem_union_right _ h))
    have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hV : 0 ≤ arr_tube_vol N r u :=
      arr_tube_vol_nonneg (N := N) ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hr) u
    have hterm : 0 ≤ charge N/z^2 + N*scTau N*arr_tube_vol N r u := by unfold charge; positivity
    have heq : N*scTau N*arr_tube_vol N r u =
        if r ≤ scTau N then N*scTau N^2*r^2*min 1 (u^4) else N*scTau N*r^3 := by
      unfold arr_tube_vol
      split_ifs <;> ring
    rw [← heq]
    by_cases hlarge : r ≤ 1
    · exact (hsmall' S hS₁ z hz w r u a b ha' hab hb' hlen hr hlarge hu).trans
        (mul_le_mul_of_nonneg_right hA_C hterm)
    · let Z := shift Zh ξ
      let y := fun i j t => ypos F L false Z i j t +
        if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
      have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
      have hz₀ : 0 < z := (Real.rpow_pos_of_pos hn₀ _ : 0 < F.E.ε N).trans_le hz.1
      have H := hat_tests_tube_large L Z y S κ z (B*l^n) hz₀ (by positivity)
        (Hits F L false Z w r u a b) ((hbig' S hS₂).1 z hz)
      refine H.trans ((mul_le_mul_of_nonneg_right hB_C (by positivity)).trans ?_)
      have hτ₁ : scTau N ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)) (by norm_num [eta])
      have hvl : 1 ≤ arr_tube_vol N r u := by
        unfold arr_tube_vol
        rw [ite_eq_right (not_le_of_gt (hτ₁.trans_lt (lt_of_not_ge hlarge)))]
        exact one_le_pow₀ (le_of_lt (lt_of_not_ge hlarge))
      apply mul_le_mul_of_nonneg_left _ hC
      exact (le_mul_of_one_le_right (by positivity) hvl).trans
        (le_add_of_nonneg_left (by unfold charge; positivity))

end ChaosF.Proofs
