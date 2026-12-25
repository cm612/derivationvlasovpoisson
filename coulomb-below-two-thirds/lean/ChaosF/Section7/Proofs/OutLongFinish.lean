module

public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutLongSelect
public import ChaosF.Section7.Proofs.OutLongSquare
public import ChaosF.Section7.Proofs.OutLongExtDisp
public import ChaosF.Section7.Proofs.OutInnerPoint

/-! # From the two component removals to the frozen longer-step list -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical S7

theorem out_long_finish (hpair : out_Input_small_pair_exterior)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf c B : ℝ)
    (hc : 0 < c) (hB : 1 ≤ B) (m m₁ : ℕ) :
    ∃ C : ℝ, B ≤ C ∧ ∃ k N₀ : ℕ, m ≤ k ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      0 ≤ I.P → I.P ≤ B*logScale N^m*pPlus I.h N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₁ S₀,
      out_LongCut I E χ Z ((N:ℝ)^(-c)*I.d) B (B*logScale N^m) m₁ S₁ S₀ →
      LongLists I E χ Z (min (c/2) eta) (C*logScale N^k) m₁ S₁ S₀ := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨B,le_rfl,m,0,le_rfl,fun E hE => (hCf hE.data.C_pos).elim⟩
  let c' := min (c/2) eta
  have hc' : 0 < c' := lt_min (by positivity) (by norm_num [eta])
  obtain ⟨A,hA,j,n₁,hdisp⟩ := out_long_ext_disp χ hχ T pad Cf cf B c hc m m₁
  obtain ⟨n₂,hpair⟩ := hpair χ hχ T pad Cf cf B c hc m m₁
  obtain ⟨n₃,hrel⟩ := out_long_compare χ hχ T pad Cf cf B m m₁ c A hc hA j
  obtain ⟨D,hD,l,n₄,hsq⟩ := out_long_square χ hχ T pad Cf cf B m m₁ c A hc hA j
  obtain ⟨M,hM,r,n₅,hmiss⟩ := miss_sum_proof χ hχ T pad Cf cf B m m₁
  obtain ⟨K,hK,n₆,hpoint⟩ := out_inner_point χ hχ pad Cf cf hCf
  obtain ⟨n₇,hsmall⟩ := cap_small_power c' (1/8) hc' (by norm_num)
  let C := B + D + M + K*(1+B+B)
  let k := m+l+r
  have hB0 := zero_lt_one.trans_le hB
  have hK' : 0 ≤ K*(1+B+B) := by positivity
  have hBC : B ≤ C := by unfold C; linarith
  have hC := hB0.trans_le hBC
  refine ⟨C,hBC,k,n₁+n₂+n₃+n₄+n₅+n₆+n₇,by unfold k; omega,?_⟩
  intro E hE he N hn hN I hs hd ht hP hp Z hZ S₁ S₀ h
  have htE : I.InTime E.T := he.symm ▸ ht
  obtain ⟨hh,_,hd₀,_,_⟩ := miss_step_scales I hN hs
  have hL := mid_logScale_one_le N hN
  have hL0 := zero_le_one.trans hL
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have ha : 0 ≤ a0 I.d N := by unfold a0 scD likelihoodScale; positivity
  have htest := h.test S₁ subset_rfl
  have htgt := h.test S₀ h.sub
  have hunit : 1 ≤ B*logScale N^m := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hL)
  have hdisp' (b : Bool) (i : Fin N) (hi : i ∈ S₀) :=
    hdisp E hE he N (by omega) hN I hs hd ht Z hZ S₁ h.src b i (h.sub hi)
      ((htest b).sharp i (h.sub hi)) ((h.row b i hi).trans (le_mul_of_one_le_left (by positivity) hunit))
  have hpair' (b : Bool) (i : Fin N) (hi : i ∈ S₀) (j : Fin N) (hj : j ∈ S₀) (hij : i ≠ j)
      (hij' : Small E I b (Z (I.from' b) i) (Z (I.from' b) j)) :=
    hpair E hE he N (by omega) hN I hs hd ht hp Z hZ S₁ h.src b (htest b).small (htest b).centred
      i (h.sub hi) j (h.sub hj) hij hij' (h.iso b i hi j hj hij hij')
  have hrel' (b : Bool) := hrel E hE he N (by omega) hN I hs hd ht Z hZ S₀ h.tgt b
    (htgt b).prices (hdisp' b) (hpair' b)
  have mono {A : ℝ} {t : ℕ} (hA : A ≤ C) (ht : t ≤ k) : A*logScale N^t ≤ C*logScale N^k :=
    mul_le_mul hA (pow_le_pow_right₀ hL ht) (by positivity) hC.le
  have hBC' := mono hBC (show m ≤ k by unfold k; omega)
  have h₁ (b : Bool) := out_long_on_mono I E χ b _ hE htE hN hh hBC hBC' (htest b)
  have h₀ (b : Bool) := out_long_on_mono I E χ b _ hE htE hN hh hBC hBC' (htgt b)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcc : c' ≤ c := (min_le_left _ _).trans (by linarith)
  have heps := Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hcc)
  have hδ := mul_le_mul_of_nonneg_right heps hd₀.le
  have hsc := hsmall N (by omega)
  have herr : (N:ℝ)^(-c)*I.d ≤ I.d/8 :=
    (mul_le_mul_of_nonneg_right (heps.trans hsc) hd₀.le).trans_eq (by ring)
  refine ⟨out_long_contact_mono I E Z S₁ m₁ hδ hBC' hP hh.le hd₀ h.src, h.sub,
    fun b => (h₁ b).small, h.iso, ?_, ?_, fun ho b => (h₀ b).gap ho, fun ho b => (h₀ b).capr ho⟩
  · refine ⟨out_long_contact_mono I E Z S₀ m₁ hδ hBC' hP hh.le hd₀ h.tgt,
      fun b => (h₀ b).prices, ?_, ?_, fun b => (h₀ b).cap, hrel', ?_⟩
    · intro b
      obtain ⟨s,hs',hb⟩ := hsq E hE he N (by omega) hN I hs hd ht hp Z hZ S₀ h.tgt b
        (htgt b).prices (htgt b).ext (hdisp' b) (hpair' b)
      exact ⟨s,hs',hb.trans (mul_le_mul_of_nonneg_right
        (mono (by unfold C; linarith) (by unfold k; omega)) hh.le)⟩
    · intro b
      exact (hmiss E hE he N (by omega) hN I hs ht Z hZ _ S₀ herr h.tgt b).trans
        (mul_le_mul_of_nonneg_right (mono (by unfold C; linarith) (by unfold k; omega)) (by positivity))
    · intro b i hi u hu
      have hk : K*(1+B*logScale N^m+B*logScale N^m) ≤ C*logScale N^k := by
        refine le_trans ?_ (mono (show K*(1+B+B) ≤ C by unfold C; linarith) (show m ≤ k by unfold k; omega))
        rw [mul_assoc K, add_mul (1+B) B, add_mul 1 B, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_left
          (add_le_add_left (one_le_pow₀ hL) _) _) hK.le
      refine (hpoint N (by omega) hN I E hE hs htE Z hZ b S₁ S₀ h.sub _ _ _ m₁
        (by positivity) (by positivity) (by positivity) herr h.src h.tgt (htgt b).prices
        ?_ i hi (h.row b i hi) u hu ((htgt b).sharp i hi u hu)).trans
        (mul_le_mul_of_nonneg_right hk (add_nonneg (by positivity)
          (sum_nonneg fun j _ => (contact_price_positive I E hE htE hN hh b _ _).2.2)))
      intro i hi j hj hij v hv
      refine (hrel' b i hi j hj hij v hv).trans ?_
      rw [div_eq_inv_mul (max _ _) (2:ℝ)]
      apply mul_le_mul_of_nonneg_right (hsc.trans (show (1:ℝ)/8 ≤ (2:ℝ)⁻¹ by norm_num))
      exact (norm_nonneg _).trans (le_max_right _ _)
  · intro ho b i hi his
    exact (h₁ b).far ho i (h.sub hi) (fun l hl u hu => (his l hl u hu).2 b)

end ChaosF.Proofs
