module

public import ChaosF.Section7.Proofs.OutOFixed
public import ChaosF.Section7.Proofs.OutOHatProbe
public import ChaosF.Section7.Proofs.OutOHatMass
public import ChaosF.Section7.Proofs.ArrHatFinal

/-! # Conditional prices for translated receivers -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem out_o_hat_ext_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → (∃ C, OutRestart P F L C) →
      ∀ (J : Finset (Fin N)) (g : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ),
      arr_ExtPrice F L false J g M →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
            out_o_hat_Test F L false Z (arr_hat_y F L χ Zh Z) J O κ (A*logScale N^m) (g Z) M := by
  have hc := out_o_hat_class_of_mass P hP Bs T pad Cf cf κ χ hκ
    (out_o_hat_mass P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ)
  obtain ⟨A,hA,m,n,ht⟩ := out_o_hat_test P hP Bs T pad Cf cf κ a χ hc (zero_lt_one.trans_le hκ) ha
  refine ⟨A,hA,m,n,?_⟩
  intro F N L hn h ho J g M hg
  obtain ⟨hm,hg,hd,hs,hb⟩ := hg
  exact ht F N L hn h ho J g g M ⟨hm,hg,hd,hb⟩ (fun X w ξ _ => (hs X w ξ).symm.le)

def out_o_hat_Fixed {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (A : Phase → ℝ)
    (κ C X : ℝ) (J K : Finset (Fin N)) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos) (D : Finset (Fin N)) : Prop :=
  ∃ g : (Fin 2 → Phase) → ℝ,
    out_o_hat_Test F L b Z y (J ∪ K) D κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*L.sq))) ∧
    (∀ w, g w ≤ (N:ℝ)^6) ∧
    ∀ w, (∑ k ∈ K \ D, arr_rep_tw F L b (w 0) (Z k) * (A (w 0) + A (Z k))) ≤ g w

theorem out_o_hat_fixed (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (E : ℝ) (hE : 0<E) (hκ : 1 ≤ κ) (ha : 0 < a) :
    ∃ C D B : ℝ, 0 < C ∧ 0 < D ∧ 0 < B ∧ ∃ m n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N), n ≤ N →
      F.Setup (L.I.from' false) P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (J K : Finset (Fin N)), Disjoint J K →
      ∀ A : Config N → Phase → ℝ, Measurable (Function.uncurry A) →
      (∀ X Y, (∀ i∈J, X i = Y i) → A X = A Y) →
      (∀ Z x, 0 ≤ A Z x ∧ A Z x ≤ (N:ℝ)^3) →
      SampleGood (2*(a+1)+1) 1 (productLaw F.E.f (L.I.from' false) N)
        {Z | (∫⁻ x, ENNReal.ofReal (A Z x) ∂RepulsiveChaos.markLaw F.E.f (L.I.from' false)) ≤
          ENNReal.ofReal (E*logScale N^3*L.sq)} →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (C*logScale N^m+D)*likelihoodScale N ∧
          out_o_hat_Fixed F L false (A Z) κ (C*logScale N^m) (D*(B*logScale N^14)) J K Z
            (arr_hat_y F L χ Zh Z) O := by
  obtain ⟨C,hC,m,n₁,hTest⟩ := out_o_hat_ext_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  obtain ⟨D,hD,hSel⟩ := arr_ext_select (2*(a+1)+1) (by linarith)
  obtain ⟨B,hB,n₃,hMass⟩ := arr_ext_mass P hP Bs T pad Cf cf E hE
  obtain ⟨n₄,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨C,D,B,hC,hD,hB,m,n₁+n₃+n₄+100,?_⟩
  intro F N L hn h ho J K hJK A ha' hdep hcap hG
  have hok : ∃ R, L.Ok F R := ⟨_,ho.choose_spec.1⟩
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' false)
  let ν := productLaw F.E.f (L.I.from' false) N
  haveI : IsProbabilityMeasure μ := (hμ F N _ h).2.2.2
  have hp := (tut_log_le_p N (by omega)).2
  have ht := (hpad F N _ (by omega) h).1
  have hTw := arr_ext_tw_meas (L:=L) (b:=false) (coarseBC_meas _ P Bs T pad Cf cf h ht).1
  obtain ⟨hqh,h1,h2,h3,h4,_⟩ := arr_ext_scales L h.two hok
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hh := hq.trans_le hqh
  have hnn : ∀ Z x, 0 ≤ A Z x := fun Z x => (hcap Z x).1
  let M := B*logScale N^14*(scTau N^3*scRf N^2*L.sq)
  have hM : 0 < M := by
    have hl := zero_lt_one.trans_le (st_logScale_one h.two)
    have ht' : 0 < scTau N := Real.rpow_pos_of_pos hn' _
    have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
    have hs : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
    unfold M
    positivity
  obtain ⟨H,hH,htH⟩ := hSel N h.two μ J K hJK (fun Z => arr_ext_P F L false (A Z)) M hM
    (arr_ext_P_meas F L false A hTw ha') (fun X Y he => by rw [show A X = A Y from hdep X Y he])
  let U := D*M
  have hU : 0 < U := mul_pos hD hM
  have hprice := arr_ext_price_good F L false A K M U hTw ha' hnn hU.le J hdep
  have hg := hTest F N L (by omega) h ho _ _ _ (out_o_price_min hprice)
  have hf := arr_hat_lift (a:=a+1) hP h (tasm_sampleGood_inter (2*(a+1)) hp ν _ H hG hH)
  refine arr_hat_mono (arr_hat_inter hp hg hf) ?_
  intro Zh ξ hZ
  let Z := shift Zh ξ
  obtain ⟨O,hO,hc⟩ := hZ.1
  have hmass := hMass F N L false (by omega) h hok (A Z) ha'.of_uncurry_left (hnn Z) hZ.2.1
  obtain ⟨hcard,htot⟩ := htH Z hZ.2.2 hmass
  let S := arr_ext_keep F L false A K M Z
  have hguard : arr_ext_total F L false A K M Z ≤ ENNReal.ofReal U := htot
  refine ⟨O ∪ (K \ S),?_,(fun w => min ((N:ℝ)^6) (arr_ext_price F L false A K M U Z w)),?_,?_,?_⟩
  · rw [add_mul]
    exact (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add hO hcard)
  · rw [mul_assoc D]
    intro z hz W hw
    exact hc z hz W (fun e he i => ⟨fun hi => (hw e he i).1 (Finset.mem_union_left _ hi),
      (hw e he i).2⟩)
  · exact fun _ => min_le_left _ _
  intro w
  apply le_min
  · exact out_o_price_cap (by omega) F L false Z (K \ (O ∪ (K \ S))) (A Z) (hcap Z) w
  rw [arr_ext_price_eq,ite_eq_left hguard]
  refine le_trans (Finset.sum_le_sum fun k _ => out_o_cost_le F L false (A Z) (Z k) w) ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    exact by_contra fun hn => hk' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hn⟩))
  · exact fun k _ _ => arr_ext_cost_nn F L false (hnn Z) _ _

end ChaosF.Proofs
