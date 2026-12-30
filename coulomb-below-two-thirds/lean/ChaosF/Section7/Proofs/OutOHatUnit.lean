module

public import ChaosF.Section7.Proofs.OutOUnitSum
public import ChaosF.Section7.Proofs.OutOHatPairs
public import ChaosF.Section7.Proofs.OutOHatPalette

/-! # The unit-weight sum for the translated testing array -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S6 S7 Classical

private def out_o_hat_UnitPalette {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ C K : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ (B : arr_ExtColour N → Prop) (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬ B c →
      out_o_hat_Test F L false Z y (arr_ext_K c) (D c) κ C
        (fun w => ∑ k ∈ arr_ext_K c, arr_rep_tw F L false (w 0) (Z k))
        ((N : ℝ)^2*(K*logScale N^11*(scTau N^3*scRf N^2)))) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c then (1 : ℝ) else 0) ≤
        (Fintype.card (arr_ExtColour N) : ℝ) / 256

private theorem out_o_hat_unit_palette (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ C _ _ S =>
      ∃ C₀ ∈ Ioc 0 C, out_o_hat_UnitPalette F L Z y κ C₀ K S := by
  obtain ⟨K, hK, np, hprice⟩ := out_o_unit_price P hP Bs T pad Cf cf
  obtain ⟨C, hC, m, nt, htest⟩ := out_o_hat_ext_test P hP Bs T pad Cf cf κ (a+2048) χ hχ hκ (by linarith)
  obtain ⟨_, _, nd, hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨K, hK, ?_⟩
  intro Cl ml Ct mt
  refine ⟨1024*C, 1, by positivity, one_pos, m, np+nt+nd, ?_⟩
  intro F N L hn h hok
  obtain ⟨hhat,hprob,_⟩ := hdens F N L.I.a (by omega) h
  have hp := (tut_log_le_p N (by have := h.two; omega)).2
  have hlog := st_logScale_one h.two
  let price (c : arr_ExtColour N) (Z : Config N) (w : Fin 2 → Phase) :=
    ∑ k ∈ arr_ext_K c, arr_rep_tw F L false (w 0) (Z k)
  let mass := (N : ℝ)^2*(K*logScale N^11*(scTau N^3*scRf N^2))
  let test (c : arr_ExtColour N) (Zh : Config N) (ξ : Fin N → Pos) (D : Finset (Fin N)) :=
    let Z := shift Zh ξ
    out_o_hat_Test F L false Z (arr_hat_y F L χ Zh Z) (arr_ext_K c) D κ (C*logScale N^m) (price c Z) mass
  have hG (c : arr_ExtColour N) : F.OffGood N L.I.a (a+2048) fun Zh ξ =>
      ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧ test c Zh ξ D :=
    htest F N L (by omega) h ⟨_,hok⟩ (arr_ext_K c) _ _
      (hprice F N L false (by omega) h ⟨_,hok.1⟩ (arr_ext_K c))
  refine arr_hat_mono (out_o_hat_palette a hp hhat hprob _ (by positivity) test hG) ?_
  intro Zh ξ hZ Z S₀ _ _
  obtain ⟨O, hO, B, D, hgood, hsmall⟩ := hZ
  refine ⟨O, hO.trans_eq (by ring), ?_⟩
  intro S hS
  refine ⟨C*logScale N^m, ⟨by positivity, ?_⟩, B, D, hgood, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact fun i hi j hj k hk => hsmall i (mem_sdiff.mp (hS hi)).2
      j (mem_sdiff.mp (hS hj)).2 k (mem_sdiff.mp (hS hk)).2

private lemma out_o_hat_unit_colour {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (S : Finset (Fin N))
    (κ A C K : ℝ) (hn : 3 ≤ N) (hA : 0 < A) (hC : 0 < C) (hK : 0 < K)
    (h : F.Setup (L.I.from' false) P Bs T pad Cf cf N) (ho : ∃ B, L.Ok F B)
    (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hd : OutOHatData F L Z y κ A S) (hp : out_o_hat_UnitPalette F L Z y κ C K S) :
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
        Tw F L false Z (Icc F.α F.θ) i k ≤
      256*(1+C*(K*logScale N^11)*(2*(A+1)))*(N*scTau N^3) := by
  intro z hz
  obtain ⟨B, D, htest, hsmall⟩ := hp
  let W := Ww F L false Z y κ z (Icc L.I.b L.T')
  let G (i _j k : Fin N) := arr_rep_tw F L false (Z i) (Z k)
  let X := K*logScale N^11
  let U (c : arr_ExtColour N) := S \ (D c ∪ arr_ext_K c)
  let f (c : arr_ExtColour N) := arr_ext_part (U c) (arr_ext_K c) W G
  have hlog := st_logScale_one h.two
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : charge N ≤ 1 := inv_le_one_of_one_le₀ hn₁
  have hW (i j : Fin N) : 0 ≤ W i j := by
    unfold W Ww
    split_ifs <;> first | exact le_rfl | (unfold charge; positivity)
  have hG (i j k : Fin N) : 0 ≤ G i j k := arr_ext_tw_nn F L false (Z i) (Z k)
  have hf (c : arr_ExtColour N) (i j k : Fin N) : 0 ≤ f c i j k := by
    unfold f arr_ext_part
    split_ifs
    · exact mul_nonneg (hW i j) (hG i j k)
    · exact le_rfl
  have hU (c : arr_ExtColour N) : U c ⊆ S := Finset.sdiff_subset
  have hUav (c : arr_ExtColour N) (i : Fin N) (hi : i ∈ U c) :
      i ∉ D c ∧ i ∉ arr_ext_K c := by
    have hh := (mem_sdiff.mp hi).2
    exact ⟨fun hD => hh (mem_union_left _ hD), fun hK => hh (mem_union_right _ hK)⟩
  let M := (1+C*X*(2*(A+1)))*(N*scTau N^3)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 ≤ M := by unfold M X; positivity
  have hbound (c : arr_ExtColour N) (hc : ¬ B c) :
      ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ (S.erase i).erase j, f c i j k ≤ M := by
    let g (w : Fin 2 → Phase) := ∑ k ∈ arr_ext_K c, arr_rep_tw F L false (w 0) (Z k)
    have hcap (w : Fin 2 → Phase) : g w ≤ (N : ℝ)^6 := by
      have hcard : ((arr_ext_K c).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ (arr_ext_K c)).trans_eq (Fintype.card_fin N)
      calc
        _ ≤ ∑ _k ∈ arr_ext_K c, (1 : ℝ) := sum_le_sum fun _ _ => min_le_left _ _
        _ = ((arr_ext_K c).card : ℝ) := by simp
        _ ≤ (N : ℝ) := hcard
        _ ≤ (N : ℝ)^6 := by
          simpa only [pow_one] using pow_le_pow_right₀ hn₁ (show 1 ≤ (6 : ℕ) by decide)
    have hc' : out_o_hat_Test F L false Z y (arr_ext_K c) (D c) κ C g
        ((N : ℝ)^2*(X*(scTau N^3*scRf N^2*1))) := by
      simpa only [mul_one, X, mul_assoc] using htest c hc
    have hpair := out_o_hat_pairs_gen F L Z y S κ z A C X hz hd h ho hκ hρ hA hC
      (by unfold X; positivity) 1 hs (arr_ext_K c) (D c) g hc' hcap (U c) (hU c) (hUav c)
    have hsum (i j : Fin N) : (∑ k ∈ arr_ext_K c, G i j k) ≤ g (fun d => Z (![i,j] d)) := le_rfl
    exact (arr_ext_reduce S (U c) (arr_ext_K c) (hU c) W G hW hG _ hsum).trans
      (by simpa only [W, M, mul_one] using hpair)
  have hcover (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S.erase i)
      (k : Fin N) (hk : k ∈ (S.erase i).erase j) (c : arr_ExtColour N)
      (hc : arr_ext_match i j k c) (hiD : i ∉ D c) (hjD : j ∉ D c) (_ : k ∉ D c)
      (d := arr_ext_flip i j k c) (_ : i ∉ D d) (_ : j ∉ D d) (_ : k ∉ D d) :
      W i j * G i j k ≤ f c i j k + f d i j k := by
    obtain ⟨hki, _⟩ := mem_erase.mp (mem_erase.mp hk).2
    obtain ⟨hni, hnj, hkK, _⟩ := arr_ext_match_mem hki.symm (mem_erase.mp hk).1.symm hc
    have hiK : i ∉ arr_ext_K c := fun h => hni (mem_union_right _ h)
    have hjK : j ∉ arr_ext_K c := fun h => hnj (mem_union_right _ h)
    have hiU : i ∈ U c := mem_sdiff.mpr ⟨hi, fun hu => (mem_union.mp hu).elim hiD hiK⟩
    have hjU : j ∈ U c := mem_sdiff.mpr ⟨(mem_erase.mp hj).2, fun hu => (mem_union.mp hu).elim hjD hjK⟩
    have hmem : i ∈ U c ∧ j ∈ U c ∧ k ∈ arr_ext_K c := ⟨hiU,hjU,hkK⟩
    have heq : f c i j k = W i j * G i j k := by simp only [f, arr_ext_part, ite_eq_left hmem]
    rw [heq]
    exact le_add_of_nonneg_right (hf d i j k)
  have hrec := arr_ext_recover hn S B D hsmall (fun i j k => W i j * G i j k) f M hM hf hbound
    (fun i hi j hj k hk c hc hiD hjD hkD hif hjf hkf =>
      hcover i hi j hj k hk c hc hiD hjD hkD _ hif hjf hkf)
  simp only [Finset.mul_sum]
  have hG_eq (i j k : Fin N) : G i j k = Tw F L false Z (Icc F.α F.θ) i k := rfl
  simpa only [W, hG_eq, M, X, mul_assoc] using hrec

/-- Unit-weight fine-visit and suffix-row sum on the translated law. -/
theorem out_o_hat_unit (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L false Z y κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L false Z (Icc L.I.b L.T') i k ≤ Λ*(L.nn*scTau L.nn^3) := by
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨K, hK, hpalette⟩ := out_o_hat_unit_palette P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  obtain ⟨np, hsc⟩ := arr_probe_scales Cf κ hκ₀ Bs
  have hdata := out_o_hat_data P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  refine out_o_hat_raise (out_o_hat_collect hdata hpalette) (256*(1+2*K)) 2 11 (np+3) (by positivity) ?_
  intro N hN F L Z y Λ C C' c S₀ S h ho _ hC hCC' hpoly hQ
  obtain ⟨⟨A,hA,_,_,hD⟩,⟨B,hB,_,_,A',hA',hPal⟩⟩ := hQ
  have hBC : A' ≤ C := hA'.2.trans hB.2
  have hρ := (hsc N (by omega) h.two).2.2.1
  have hlog := st_logScale_one h.two
  have hlogPow : 1 ≤ logScale N^11 := one_le_pow₀ hlog
  have h1C : 1 ≤ 1+C := by linarith
  have hbase : C*(A+1) ≤ (1+C)^2 := by
    have h := mul_le_mul (show C ≤ 1+C by linarith) (show A+1 ≤ 1+C by linarith [hA.2])
      (show 0 ≤ A+1 by linarith [hA.1]) (show 0 ≤ 1+C by linarith)
    simpa only [pow_two] using h
  have hbase₁ : 1 ≤ (1+C)^2*logScale N^11 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1C) hlogPow
  have hconst : 256*(1+A'*(K*logScale N^11)*(2*(A+1))) ≤ C' := by
    refine le_trans ?_ hpoly
    have hh := mul_le_mul_of_nonneg_right hBC (show 0 ≤ A+1 by linarith [hA.1])
    have hbase' := hh.trans hbase
    have h' := mul_le_mul_of_nonneg_right hbase' (show 0 ≤ 2*K*logScale N^11 by positivity)
    nlinarith only [h',hbase₁]
  have ho' : ∃ B, L.Ok F B := ⟨_,ho.choose_spec.1⟩
  intro z hz
  have hh := out_o_hat_unit_colour F L Z y S κ A A' K (by omega) hA.1 hA'.1 hK h ho' hκ₀.le hρ hD hPal z hz
  have hmono : ∀ i j : Fin N, 0 ≤ Ww F L false Z y κ z (Icc L.I.b L.T') i j := by
    intro i j
    unfold Ww
    split_ifs <;> first | exact le_rfl | (unfold charge; positivity)
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => out_o_unit_tw_le (b:=false) Z h ho' i k) (hmono i j))).trans ?_
  exact hh.trans (mul_le_mul_of_nonneg_right hconst (by unfold scTau powScale; positivity))

end ChaosF.Proofs
