module

public import ChaosF.Section7.Proofs.ArrExtGuard
public import ChaosF.Section7.Proofs.ArrExtCap
public import ChaosF.Section7.Proofs.ArrExtMass
public import ChaosF.Section7.Proofs.ArrExtAverage
public import ChaosF.Section7.Proofs.ArrExtSelect
public import ChaosF.Section7.Proofs.ArrExtTest
public import ChaosF.Section7.Proofs.TasmScale

/-! # The event for a single pair of prescribed colours -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

def arr_ExtFixed {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (χ : ℝ → ℝ)
    (κ C X : ℝ) (J K : Finset (Fin N)) (Z : Config N) (D : Finset (Fin N)) : Prop :=
  ∃ g : (Fin 2 → Phase) → ℝ,
    arr_ExtTest F L b Z (J ∪ K) D κ C g ((N:ℝ)^2*(X*(scTau N^3*scRf N^2*L.sq))) ∧
    (∀ w, g w ≤ (N:ℝ)^6) ∧
    ∀ w, (∑ k ∈ K \ D, arr_ext_cost F L b (arr_ext_A F.E L.I b χ J Z) (Z k) w) ≤ g w

theorem arr_ext_A_congr {N : ℕ} (E : Env) (I : Step N) (b : Bool) (χ : ℝ → ℝ)
    (J : Finset (Fin N)) (X Y : Config N) (h : ∀ i ∈ J, X i = Y i) :
    arr_ext_A E I b χ J X = arr_ext_A E I b χ J Y := by
  funext x
  unfold arr_ext_A
  congr 1
  apply Set.image_congr
  intro t _
  congr 1
  unfold arr_weighted_Z
  apply intervalIntegral.integral_congr
  intro u _
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

theorem arr_ext_fixed (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C D B : ℝ, 0 < C ∧ 0 < D ∧ 0 < B ∧ ∃ m n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ R, L.Ok F R) →
      ∀ (J K : Finset (Fin N)), Disjoint J K → ∃ G : Set (Config N),
        SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ (C*logScale N^m+D)*likelihoodScale N ∧
          arr_ExtFixed F L b χ κ (C*logScale N^m) (D*(B*logScale N^14)) J K Z O := by
  obtain ⟨C,hC,m,n₁,hTest⟩ := arr_ext_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  obtain ⟨D,hD,hSel⟩ := arr_ext_select (a+1+1) (by linarith)
  obtain ⟨E,hE,n₂,hAv⟩ := arr_ext_average χ hχ T pad Cf cf (a+1+1) (by linarith)
  obtain ⟨B,hB,n₃,hMass⟩ := arr_ext_mass P hP Bs T pad Cf cf E hE
  obtain ⟨n₄,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨C,D,B,hC,hD,hB,m,n₁+n₂+n₃+n₄+100,?_⟩
  intro F N L b hn h ho J K hJK
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  let ν := productLaw F.E.f (L.I.from' b) N
  haveI : IsProbabilityMeasure μ := (hμ F N _ h).2.2.2
  have hp := (tut_log_le_p N (by omega)).2
  have ht := (hpad F N _ (by omega) h).1
  have hTw := arr_ext_tw_meas (L:=L) (b:=b) (coarseBC_meas _ P Bs T pad Cf cf h ht).1
  obtain ⟨hqh,h1,h2,h3,h4,_⟩ := arr_ext_scales L h.two ho
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < charge N := inv_pos.mpr hn'
  have hh := hq.trans_le hqh
  have hI : L.I.InTime F.E.T := by
    obtain ⟨_,hl⟩ := ho
    exact ⟨h.ok.start.trans hl.start,hl.order,hl.suffix.trans (hl.stop.trans h.ok.stop),hl.len⟩
  let A := arr_ext_A F.E L.I b χ J
  obtain ⟨hm,⟨R,hr⟩,hnn⟩ := arr_ext_meas h.two h.env hI hh b χ hχ J
  have ha' : Measurable (Function.uncurry A) := hm
  have hdep := arr_ext_A_congr F.E L.I b χ J
  let M := B*logScale N^14*(scTau N^3*scRf N^2*L.sq)
  have hM : 0 < M := by
    have hl := zero_lt_one.trans_le (st_logScale_one h.two)
    have ht' : 0 < scTau N := Real.rpow_pos_of_pos hn' _
    have hR : 0 < scRf N := Real.rpow_pos_of_pos hn' _
    have hs : 0 < L.sq := Real.sqrt_pos.2 (mul_pos hq hh)
    unfold M
    positivity
  have hG := hAv (N:=N) (by omega) h.two F.E L.I h.env h.time hI hqh h1 h2 h3 h4 b J
  obtain ⟨H,hH,htH⟩ := hSel N h.two μ J K hJK (fun Z => arr_ext_P F L b (A Z)) M hM
    (arr_ext_P_meas F L b A hTw ha') (fun X Y he => by rw [show A X = A Y from hdep X Y he])
  let U := D*M
  have hU : 0 < U := mul_pos hD hM
  have hprice := arr_ext_price_good F L b A K M U hTw ha' hnn hU.le J hdep
  obtain ⟨G,hg,hg'⟩ := hTest F N L b (by omega) h ho _ _ _ hprice
  refine ⟨_,tasm_sampleGood_inter a hp ν G _ hg
    (tasm_sampleGood_inter (a+1) hp ν _ H hG hH),?_⟩
  intro Z hZ
  obtain ⟨O,hO,hc⟩ := hg' Z hZ.1
  have hInt : Integrable (A Z) μ :=
    Integrable.of_bound (ha'.of_uncurry_left (x:=Z)).aestronglyMeasurable R
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hr Z x)
  have hmass := hMass F N L b (by omega) h ho (A Z) ha'.of_uncurry_left (hnn Z) (by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hnn Z))]
    exact ENNReal.ofReal_le_ofReal hZ.2.1)
  obtain ⟨hcard,htot⟩ := htH Z hZ.2.2 hmass
  let S := arr_ext_keep F L b A K M Z
  have hguard : arr_ext_total F L b A K M Z ≤ ENNReal.ofReal U := htot
  refine ⟨O ∪ (K \ S),?_,arr_ext_price F L b A K M U Z,?_,?_,?_⟩
  · rw [add_mul]
    exact (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
      (by rw [Nat.cast_add]; exact add_le_add hO hcard)
  · rw [mul_assoc D]
    intro z hz W hw
    exact hc z hz W (fun e he i => ⟨fun hi => (hw e he i).1 (Finset.mem_union_left _ hi),
      (hw e he i).2⟩)
  · intro w
    rw [arr_ext_price_eq,ite_eq_left hguard]
    exact arr_ext_cap (by omega) L h.env hI ho b χ hχ J S Z w
  intro w
  rw [arr_ext_price_eq,ite_eq_left hguard]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_sdiff.mp hk
    exact by_contra fun hn => hk' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hk,hn⟩))
  · exact fun k _ _ => arr_ext_cost_nn F L b (hnn Z) _ _

end ChaosF.Proofs
