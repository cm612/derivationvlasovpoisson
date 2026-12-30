module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOUnit
public import ChaosF.Section7.Proofs.ArrExtReduce
public import ChaosF.Section7.Proofs.ArrExtTest
public import ChaosF.Section7.Proofs.ArrCollect
public import ChaosF.Section7.Proofs.ArrRaise

/-! # Colour averaging for the constant-displacement term -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset MeasureTheory S6 S7 Classical

private def out_o_UnitPalette {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (Z : Config N)
    (κ C K : ℝ) (S : Finset (Fin N)) : Prop :=
  ∃ (B : arr_ExtColour N → Prop) (D : arr_ExtColour N → Finset (Fin N)),
    (∀ c, ¬ B c →
      arr_ExtTest F L b Z (arr_ext_K c) (D c) κ C
        (fun w => ∑ k ∈ arr_ext_K c, arr_rep_tw F L b (w 0) (Z k))
        ((N : ℝ)^2*(K*logScale N^11*(scTau N^3*scRf N^2)))) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      (∑ c, if B c ∨ i ∈ D c ∨ j ∈ D c ∨ k ∈ D c then (1 : ℝ) else 0) ≤
        (Fintype.card (arr_ExtColour N) : ℝ) / 256

private theorem out_o_unit_palette (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ OnArray P Bs T pad Cf cf a fun F L b Z _ C _ _ S =>
      ∃ C₀ ∈ Ioc 0 C, out_o_UnitPalette F L b Z κ C₀ K S := by
  obtain ⟨K, hK, np, hprice⟩ := out_o_unit_price P hP Bs T pad Cf cf
  obtain ⟨C, hC, m, nt, htest⟩ := arr_ext_test P hP Bs T pad Cf cf κ (a+1024) hκ (by linarith)
  refine ⟨K, hK, ?_⟩
  intro Cl ml Ct mt
  refine ⟨1024*C, 1, by positivity, one_pos, m, np+nt, ?_⟩
  intro F N L b hn h hok
  let μ := productLaw F.E.f (L.I.from' b) N
  have hs : L.I.from' b ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1], by linarith [h.ok.stop,h.mem.2]⟩
  letI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) :=
    (dns_markLaw_facts h.env.data.toDensData _ hs).1
  letI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' b)))
    infer_instance
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn₁ (by norm_num [eta])
  have hlog := st_logScale_one h.two
  let P' (c : arr_ExtColour N) (Z : Config N) (D : Finset (Fin N)) :=
    arr_ExtTest F L b Z (arr_ext_K c) D κ (C*logScale N^m)
      (fun w => ∑ k ∈ arr_ext_K c, arr_rep_tw F L b (w 0) (Z k))
      ((N : ℝ)^2*(K*logScale N^11*(scTau N^3*scRf N^2)))
  have hG (c : arr_ExtColour N) : ∃ G : Set (Config N), SampleGood (a+1024) 1 μ G ∧
      ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C*logScale N^m*likelihoodScale N ∧ P' c Z D :=
    htest F N L b (by omega) h ⟨_,hok⟩ (arr_ext_K c) _ _
      (hprice F N L b (by omega) h ⟨_,hok⟩ (arr_ext_K c))
  obtain ⟨G, hGs, hGt⟩ := arr_ext_palette μ a hp (C*logScale N^m*likelihoodScale N)
    (by positivity) P' hG
  refine ⟨G,hGs,?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨O, hO, B, D, hgood, hsmall⟩ := hGt Z hZ
  refine ⟨O, hO.trans_eq (by ring), ?_⟩
  intro S hS
  refine ⟨C*logScale N^m, ⟨by positivity, ?_⟩, B, D, hgood, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact fun i hi j hj k hk => hsmall i (mem_sdiff.mp (hS hi)).2
      j (mem_sdiff.mp (hS hj)).2 k (mem_sdiff.mp (hS hk)).2

private lemma out_o_unit_colour {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (F : Pred) (L : Restart N) (b : Bool) (Z : Config N) (S : Finset (Fin N))
    (κ A C K : ℝ) (hn : 3 ≤ N) (hA : 0 < A) (hC : 0 < C) (hK : 0 < K)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ B, L.Ok F B)
    (hκ : 0 ≤ κ) (hρ : κ*scRho N ≤ scRf N)
    (hd : arr_TubeData F L b Z κ A S) (hp : out_o_UnitPalette F L b Z κ C K S) :
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i,
      Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
        Tw F L b Z (Icc F.α F.θ) i k ≤
      256*(1+C*(K*logScale N^11)*(2*(A+1)))*(N*scTau N^3) := by
  intro z hz
  obtain ⟨B, D, htest, hsmall⟩ := hp
  let W := Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T')
  let G (i _j k : Fin N) := arr_rep_tw F L b (Z i) (Z k)
  let X := K*logScale N^11
  let U (c : arr_ExtColour N) := S \ (D c ∪ arr_ext_K c)
  let f (c : arr_ExtColour N) := arr_ext_part (U c) (arr_ext_K c) W G
  have hlog := st_logScale_one h.two
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : charge N ≤ 1 := inv_le_one_of_one_le₀ hn₁
  have hW (i j : Fin N) : 0 ≤ W i j := by
    unfold W Ww
    split_ifs <;> first | exact le_rfl | (unfold charge; positivity)
  have hG (i j k : Fin N) : 0 ≤ G i j k := arr_ext_tw_nn F L b (Z i) (Z k)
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
    let g (w : Fin 2 → Phase) := ∑ k ∈ arr_ext_K c, arr_rep_tw F L b (w 0) (Z k)
    have hcap (w : Fin 2 → Phase) : g w ≤ (N : ℝ)^6 := by
      have hcard : ((arr_ext_K c).card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ (arr_ext_K c)).trans_eq (Fintype.card_fin N)
      calc
        _ ≤ ∑ _k ∈ arr_ext_K c, (1 : ℝ) := sum_le_sum fun _ _ => min_le_left _ _
        _ = ((arr_ext_K c).card : ℝ) := by simp
        _ ≤ (N : ℝ) := hcard
        _ ≤ (N : ℝ)^6 := by
          simpa only [pow_one] using pow_le_pow_right₀ hn₁ (show 1 ≤ (6 : ℕ) by decide)
    have hc' : arr_ExtTest F L b Z (arr_ext_K c) (D c) κ C g
        ((N : ℝ)^2*(X*(scTau N^3*scRf N^2*1))) := by
      simpa only [mul_one, X, mul_assoc] using htest c hc
    have hpair := arr_ext_pairs_gen F L b Z S κ z A C X hz hd h ho hκ hρ hA hC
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
  have hG_eq (i j k : Fin N) : G i j k = Tw F L b Z (Icc F.α F.θ) i k := rfl
  simpa only [W, hG_eq, M, X, mul_assoc] using hrec

lemma out_o_unit_tw_le {N : ℕ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    {F : Pred} {L : Restart N} {b : Bool} (Z : Config N)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : ∃ B, L.Ok F B) (i k : Fin N) :
    Tw F L b Z (Icc L.I.b L.T') i k ≤ Tw F L b Z (Icc F.α F.θ) i k := by
  obtain ⟨_, hL⟩ := ho
  let s := L.I.from' b
  let I := Icc F.α F.θ
  let d (t : ℝ) := ‖(F.rel s Z i k t).1‖
  have hwin (t : ℝ) (ht : t ∈ I) : t ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [ht.1,h.ok.start], by linarith [ht.2,h.ok.stop]⟩
  have hφ (x : Phase) : ContinuousOn (fun t => F.E.φ t s x) I := fun t ht =>
    (h.env.flow.deriv s (hwin s h.mem) t (hwin t ht) x).continuousAt.continuousWithinAt
  have hd : ContinuousOn d I := ((hφ (Z i)).fst.sub (hφ (Z k)).fst).norm
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  let f (t : ℝ) := ((scRf N + d t)^3)⁻¹
  have hf : ContinuousOn f I := ((continuousOn_const.add hd).pow 3).inv₀
    (fun t _ => (pow_pos (add_pos_of_pos_of_nonneg hR (norm_nonneg _)) _).ne')
  have hfi : IntegrableOn f I := hf.integrableOn_compact isCompact_Icc
  have hsub : Icc L.I.b L.T' ⊆ I := Icc_subset_Icc (hL.start.trans hL.order) hL.stop
  have hf₀ (t : ℝ) : 0 ≤ f t :=
    inv_nonneg.mpr (pow_nonneg (add_nonneg hR.le (norm_nonneg _)) _)
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (setIntegral_mono_set hfi
    (ae_of_all _ hf₀) (Filter.Eventually.of_forall hsub)) ?_)
  unfold charge scTau powScale
  positivity

theorem out_o_unit (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S =>
      ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∑ i ∈ S, ∑ j ∈ S.erase i,
        Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j,
          Tw F L b Z (Icc L.I.b L.T') i k ≤ Λ*(L.nn*scTau L.nn^3) := by
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  obtain ⟨K, hK, hpalette⟩ := out_o_unit_palette P hP Bs T pad Cf cf κ (a+1) hκ₀ (by linarith)
  obtain ⟨np, hsc⟩ := arr_probe_scales Cf κ hκ₀ Bs
  have hdata := arr_tube_data P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_raise (arr_collect hdata hpalette) (256*(1+2*K)) 2 11 (np+3) (by positivity) ?_
  intro N hN F L b Z Λ C C' c S₀ S h ho _ hC hCC' hpoly hQ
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
  intro z hz
  have hh := out_o_unit_colour F L b Z S κ A A' K (by omega) hA.1 hA'.1 hK h ho hκ₀.le hρ hD hPal z hz
  have hmono : ∀ i j : Fin N, 0 ≤ Ww F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j := by
    intro i j
    unfold Ww
    split_ifs <;> first | exact le_rfl | (unfold charge; positivity)
  refine (sum_le_sum (fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => out_o_unit_tw_le Z h ho i k) (hmono i j))).trans ?_
  exact hh.trans (mul_le_mul_of_nonneg_right hconst (by unfold scTau powScale; positivity))

end ChaosF.Proofs
