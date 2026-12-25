module

public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutLongSmall
public import ChaosF.Section7.Proofs.OutSmallDisp
public import ChaosF.Section7.Proofs.OutSmallScale

/-! # Exterior displacement at a small pair -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S7

private lemma out_small_exterior_length {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hI : I.Scales) (hd : I.d = scd1 N) : I.h = sch1 N ∨ I.h = scHm N := by
  rcases hI with hinner | houter | haux
  · have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hlt : scd1 N < scd N :=
      Real.rpow_lt_rpow_of_exponent_lt hn (by norm_num [eta])
    exact ((hd.symm.trans hinner.2).not_lt hlt).elim
  · exact Or.inl houter.1
  · exact Or.inr haux.1

/-- The exterior displacement at an isolated small-pair label is at most
`N^(-40η)` times the pair radius. -/
theorem out_small_pair_exterior : out_Input_small_pair_exterior := by
  classical
  intro χ hχ T pad Cf cf Cl c₀ hc₀ ml m₁
  let C' := max 1 Cl
  have hC' : 1 ≤ C' := le_max_left _ _
  have hCl' : Cl ≤ C' := le_max_right _ _
  obtain ⟨C, hC, m, Nd, hdisp⟩ := out_small_disp χ hχ T pad Cf cf C' c₀ hc₀ hC' ml m₁
  obtain ⟨Ns, hscale⟩ := out_small_scale C hC m
  refine ⟨Nd + Ns, ?_⟩
  intro E hE hET N hN hN2 I hI hd ht hP Z hZ S hlist b htest hfar i hi j hj hij hpair hiso t htt
  obtain ⟨hh, _, hdpos, _, _⟩ := miss_step_scales I hN2 hI
  have hL := mid_logScale_one_le N hN2
  let X := Z (I.from' b)
  have hmem : i ∈ S.filter (fun k => ‖(X k).1 - (X i).1‖ ≤ logScale N ^ 3 * I.h ∧
      ∃ l ∈ S, l ≠ k ∧ Small E I b (X k) (X l)) := by
    refine mem_filter.mpr ⟨hi, ?_, j, hj, hij.symm, hpair⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) hh.le
  have hΛ : 0 < Cl * logScale N ^ ml :=
    (Nat.cast_pos.mpr (card_pos.mpr ⟨i, hmem⟩)).trans_le (htest.ball (X i).1)
  have hP0 : 0 ≤ I.P := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans hlist.list.missing) hΛ
  have hmono : Cl * logScale N ^ ml ≤ C' * logScale N ^ ml :=
    mul_le_mul_of_nonneg_right hCl' (pow_nonneg (zero_le_one.trans hL) _)
  have hP' := hP.trans (mul_le_mul_of_nonneg_right hmono (out_long_pp hh))
  have hlist' := out_long_contact_mono I E Z S m₁ le_rfl hmono hP0 hh.le hdpos hlist
  have htest' := out_long_small_mono E I b X S S _ _ Finset.Subset.rfl hmono hh.le htest
  have hr : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ) := by
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (by
      rw [likelihoodScale_eq]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
  have hfar' u hu k := (hfar u hu k).trans (mul_le_mul_of_nonneg_right hCl' hr)
  have hδ := hdisp E hE hET N (by omega) hN2 I hI hd ht hP' Z hZ S hlist' b htest'
    hfar' i hi j hj hij hpair hiso t htt
  have hv : E.ε N ≤ I.pr E b (X i) (X j) := by
    unfold Step.pr
    refine le_csInf ⟨_, I.a, left_mem_Icc.mpr ht.order, rfl⟩ ?_
    rintro _ ⟨v, _, rfl⟩
    exact le_max_left _ _
  have hs := hscale N (by omega) hN2 E hE.beta.1 hE.beta.2 I.h (I.pr E b (X i) (X j))
    (out_small_exterior_length hN2 I hI hd) hv
  exact hδ.trans (by simpa only [Uof, hd] using hs)

end ChaosF.Proofs
