module
public import ChaosF.Section4.Proofs.InlF
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section4.Proofs.ContactSpeedGrid
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.RegularBlockSlot
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section3.WorkBounds

/-! # Existence of the lists on inner steps (`S4.inner_lists`), from the two price tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
/-- The frozen `S4.inner_lists`, with the two open nodes `near_prices`, `inner_prices` as hypotheses. -/
theorem inner_lists_of (hNear : ContactNearPricesInput) (hInnerP : ContactInnerPricesInput)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ S : Finset (Fin N), S4.InnerLists (R.inner E Z te j) E χ Z (C * logScale N ^ m) m₁ S₀ S := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨Cc,hCc,mc,m₁,mt1,n₁,hContact⟩ := contact_lists_proof T pad Cf cf (a+2) (by linarith) r hr Work.signed_scalar_unif
  obtain ⟨Cs,hCs,n₂,hSpeed⟩ := contact_speed_grid_tests T pad Cf cf (a+2) (by linarith)
  obtain ⟨C₁,C₂,C₃,C₄,h1,h2,h3,h4,k₁,k₂,k₃,k₄,n₃,hTests⟩ := inl_tests hNear hInnerP χ hχ T pad Cf cf (a+1) (by linarith)
  have hCR : 0≤r.CR := zero_le_one.trans hr.1
  let B0 : ℝ := Cc+C₁+C₂+C₃+C₄+r.CR+Cs+1
  let M : ℕ := mc+k₁+k₂+k₃+k₄
  have hB0 : 1≤B0 := by
    have : 0≤Cc+C₁+C₂+C₃+C₄+r.CR+Cs := by positivity
    show 1≤Cc+C₁+C₂+C₃+C₄+r.CR+Cs+1
    linarith
  obtain ⟨C,hC,m,n₄,hDet⟩ := inl_det χ hχ T pad Cf cf m₁ B0 hB0 M
  obtain ⟨n₅,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C,hC,m,m₁,max (max (max mt1 12+1) 16) (max (max mt1 12+1) 16)+1,
    max 2 (max n₁ (max n₂ (max n₃ (max n₄ n₅)))),?_⟩
  intro E hE hET N hN hN2
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hAB := tested_and_proof hN2 (a:=a+1) (a':=a+2) (by linarith)
    (hContact E hE hET N (by omega) hN2) (hSpeed E hE hET N (by omega) hN2) hp1
  have hAll := tested_and_proof hN2 (a:=a) (a':=a+1) le_rfl hAB (hTests E hE hET N (by omega) hN2) hp1
  obtain ⟨𝒯,G,hcard,htest,hQ⟩ := hAll
  refine ⟨𝒯,G,hcard.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1≤N by omega))
    (Nat.add_le_add_right (le_max_left _ _) 1)),htest,fun te hte Z hZ hpass R hR j hj => ?_⟩
  obtain ⟨⟨hC1,hC2⟩,hC3⟩ := hQ te hte Z hZ hpass
  have hte' : te∈obsMesh T N := hET ▸ hte
  have htei : te∈Icc 0 T := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  obtain ⟨_,_,_,hBig,_,hlen,_,hbo,hoi⟩ := hpart N (by omega)
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hBlen : 0 < blockLen T N := (by unfold scBigH powScale; positivity : 0<scBigH N/2).trans_le hBig.1
  have hparts : blockLen T N=(↑(nOuter T N*nInner T N):ℝ)*innerLen T N := by
    rw [hbo,hoi]; push_cast; ring
  set I := R.inner E Z te j with hIdef
  have hI : I.Inner := ⟨rfl,rfl⟩
  have hcanon := fdiff_canon_time T hlen0 hlen.2 te htei j hj
  have ht : I.InTime T := by
    have e1 : I.a=startOf (innerLen T N) j := by rw [←hET]; rfl
    have e2 : I.b=endOf (innerLen T N) te j := by rw [←hET]; rfl
    refine ⟨?_,?_,?_,?_⟩
    · rw [e1]; exact hcanon.start
    · rw [e1,e2]; exact hcanon.order
    · rw [e2]; exact hcanon.stop
    · rw [e1,e2]; exact hcanon.length
  have hL1 : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have : (2:ℝ)≤N := by exact_mod_cast hN2
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0≤logScale N := zero_le_one.trans hL1
  have hp0 : 0≤likelihoodScale N := zero_le_one.trans hp1
  have hmono (K : ℝ) (k : ℕ) (h : K≤B0) (hk : k≤M) : K*logScale N^k≤B0*logScale N^M :=
    mul_le_mul h (pow_le_pow_right₀ hL1 hk) (pow_nonneg hL0 _) (zero_le_one.trans hB0)
  have hsum : 0≤Cc ∧ 0≤C₁ ∧ 0≤C₂ ∧ 0≤C₃ ∧ 0≤C₄ ∧ 0≤r.CR ∧ 0≤Cs := ⟨hCc.le,h1.le,h2.le,h3.le,h4.le,hCR,hCs.le⟩
  have hB0def : B0=Cc+C₁+C₂+C₃+C₄+r.CR+Cs+1 := rfl
  have hCcB : Cc*logScale N^mc≤B0*logScale N^M :=
    hmono Cc mc (by linarith [hsum.2.1,hsum.2.2.1,hsum.2.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.1,hsum.2.2.2.2.2.2]) (by omega)
  obtain ⟨hC1a,_,hTouched,Sc,hSc⟩ := hC1 R hR j hj
  -- the fixed set
  have hJ : (I.J.card:ℝ)≤B0*logScale N^M*likelihoodScale N := by
    obtain ⟨hl,_⟩ := regular_block_slot E.T N te j (by rwa [hET]) (by rwa [hET]) (by rwa [hET]) (by rwa [hET])
    obtain ⟨hReady,_,hUcard,_,_⟩ := hR _ hl
    refine hUcard.trans (hReady.k_up.trans (mul_le_mul_of_nonneg_right ?_ hp0))
    have h := hmono r.CR 0 (by linarith [hsum.1,hsum.2.1,hsum.2.2.1,hsum.2.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.2]) (Nat.zero_le _)
    simpa only [pow_zero,mul_one] using h
  have hPp : likelihoodScale N≤I.P := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hPle : I.P≤2*(B0*logScale N^M)*pPlus (scH N) N := by
    have hpp : likelihoodScale N≤pPlus (scH N) N := by
      refine le_mul_of_one_le_right hp0 ?_
      unfold muPlus hc
      have hh : 0≤scH N := by unfold scH powScale; positivity
      have : 0≤scH N/min (scH N) (scD N*scW N^(-(2/3:ℝ))) :=
        div_nonneg hh (le_min hh (mul_nonneg (by unfold scD; positivity)
          (Real.rpow_nonneg (by unfold scW powScale; positivity) _)))
      linarith
    have hpp0 : 0≤pPlus (scH N) N := hp0.trans hpp
    have hΛ1 : 1≤B0*logScale N^M := one_le_mul_of_one_le_of_one_le hB0 (one_le_pow₀ hL1)
    have h := hTouched.trans (mul_le_mul_of_nonneg_right hCcB hpp0)
    have h' := le_mul_of_one_le_left hpp0 hΛ1
    change likelihoodScale N+((I.touched Z).card:ℝ)≤_
    linear_combination h+hpp+h'
  have hδ : Step.regErr Cc N≤Step.regErr (B0*logScale N^M) N := by
    have h0 : 0≤scH N := by unfold scH powScale; positivity
    have h0' : 0≤scds N := by unfold scds powScale; positivity
    have h1 : Cc≤Cc*logScale N^mc := le_mul_of_one_le_right hCc.le (one_le_pow₀ hL1)
    exact mul_le_mul_of_nonneg_right (h1.trans hCcB) (mul_nonneg h0 (add_nonneg h0 h0'))
  have hErr : ∀ i∉I.J, ∀ u∈Icc I.a I.b, ∀ back, ‖(Z u i).1-(I.ref E Z back u i).1‖≤Step.regErr (B0*logScale N^M) N :=
    fun i hi u hu back => (hC1a i hi u hu back).1.trans hδ
  have hP0 : 0≤I.P := hp0.trans hPp
  have hq : 0≤charge N := by unfold charge; positivity
  have hh0 : 0≤I.h := by change 0≤scH N; unfold scH powScale; positivity
  have hd0 : 0<I.d := by
    change 0<scd N
    have : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    unfold scd powScale; positivity
  have hList : ∃ S, I.IsContactList E Z (Step.regErr (B0*logScale N^M) N) (B0*logScale N^M) m₁ S := by
    have h := contact_list_restrict I E Z _ _ _ hCcB m₁ Sc Sc subset_rfl hSc hSc.list.closed
      (hSc.list.missing.trans (mul_le_mul_of_nonneg_right hCcB hP0)) hq hh0 hd0
      (hSc.omitted.trans (mul_le_mul_of_nonneg_right hCcB hP0))
    exact ⟨Sc,{ h with error := fun i hi u hu back => (h.error i hi u hu back).trans hδ }⟩
  have hFast : ∀ u∈Icc I.a I.b, ∑ i∈univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤B0*logScale N^M*likelihoodScale N := by
    intro u hu
    have hu0 : u∈Icc 0 te := ⟨ht.start.trans hu.1,hu.2.trans (by
      have e2 : I.b=endOf (innerLen T N) te j := by rw [←hET]; rfl
      rw [e2]; exact min_le_right _ _)⟩
    refine (hC2 u hu0).trans (mul_le_mul_of_nonneg_right ?_ hp0)
    have h := hmono Cs 0 (by linarith [hsum.1,hsum.2.1,hsum.2.2.1,hsum.2.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.1]) (Nat.zero_le _)
    simpa only [pow_zero,mul_one] using h
  have hData : ∀ back, InlData I E χ back (Z (I.from' back)) B0 M B0 M B0 M B0 M := by
    intro back
    have hh : 0<I.h := by
      change 0<scH N
      have : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
      unfold scH powScale; positivity
    refine inl_data_mono I E χ back _ hE (hET.symm ▸ ht) hN2 hh C₁ k₁ C₂ k₂ C₃ k₃ C₄ k₄ B0 M ?_ ?_ ?_ ?_ (hC3 R j hj back)
    · exact hmono C₁ k₁ (by linarith [hsum.1,hsum.2.2.1,hsum.2.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.1,hsum.2.2.2.2.2.2]) (by omega)
    · exact hmono C₂ k₂ (by linarith [hsum.1,hsum.2.1,hsum.2.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.1,hsum.2.2.2.2.2.2]) (by omega)
    · exact hmono C₃ k₃ (by linarith [hsum.1,hsum.2.1,hsum.2.2.1,hsum.2.2.2.2.1,hsum.2.2.2.2.2.1,hsum.2.2.2.2.2.2]) (by omega)
    · exact hmono C₄ k₄ (by linarith [hsum.1,hsum.2.1,hsum.2.2.1,hsum.2.2.2.1,hsum.2.2.2.2.2.1,hsum.2.2.2.2.2.2]) (by omega)
  exact hDet E hE hET N (by omega) hN2 I hI ht Z hZ hJ hPp hPle hErr hList hFast hData
end ChaosF.Proofs
