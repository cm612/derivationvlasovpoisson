module

public import ChaosF.Section7.Proofs.HatStrongBoundaryFine
public import ChaosF.Section7.Proofs.HatStrongPairDegree

/-! # Ordinary boundary counts apply on the short translated boundary clock -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

private theorem w2_hat_boundary_normalize {N : ℕ} {P : Prof} {F : Pred} (L : Restart N)
    (hN : 2 ≤ N) (ho : ∃ R, OutRestart P F L R) :
    OutRestart P F {L with I := {L.I with P := likelihoodScale N}} 1 := by
  obtain ⟨R, hOk, hOuter, hEm, hT⟩ := ho
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < L.I.h := by rw [hOuter.1]; exact Real.rpow_pos_of_pos hN0 _
  have hp : likelihoodScale N ≤ pPlus L.I.h N := by
    unfold pPlus muPlus
    apply le_mul_of_one_le_right (by unfold likelihoodScale; positivity)
    have hc0 : 0 ≤ hc L.I.h N := by
      unfold hc
      exact le_min hh.le (by unfold scD scW powScale; positivity)
    linarith [div_nonneg hh.le hc0]
  refine ⟨⟨hOk.level, hOk.start, hOk.order, hOk.len, hOk.suffix, hOk.stop, hOk.suffix_len,
    ⟨le_rfl, ?_⟩, hOk.em_mem, hOk.em_one, hOk.em_zero, hOk.em_meas⟩, hOuter, hEm, hT⟩
  simpa only [one_mul] using hp

set_option maxHeartbeats 800000 in
theorem w2_hat_strong_boundary (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 0 ≤ κ) (ha : 0 < a) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) :
    w2_hat_StrongBoundary P Bs T pad Cf cf κ a χ := by
  let b := a+1
  have hb : 0 < b := by dsimp [b]; linarith
  obtain ⟨C,hC,m,N₁,H⟩ := stg_boundary P hP Bs T pad Cf cf (κ+1) (by linarith) (2*b) (by positivity)
  obtain ⟨D,hD,n,N₂,HC⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl b hb
  obtain ⟨N₃,Hfine⟩ := w2_hat_strong_boundary_eventual P hP Bs T pad Cf cf κ D 1 n 0 hκ χ hχ
  obtain ⟨_,_,N₄,Hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  let A := C+D*(2:ℝ)^n
  let k := max m n
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,k,N₁+N₂+N₃+N₄+3,?_⟩
  rintro F N L hn h ⟨Λ,hOut⟩
  have hL := hOut.1
  obtain ⟨G,hG,hG'⟩ := H F N L false (by omega) h ⟨_,hL⟩
    ⟨hL.start,(hL.order.trans hL.suffix).trans hL.stop⟩ hL.order hL.suffix hL.stop
  have hGoff := arr_hat_lift (a := b) hP h hG
  obtain ⟨Gh,hGh,hGh'⟩ := HC F N L.I.a (by omega) h
  obtain ⟨_,hprob,hunit,_⟩ := Hdens F N L.I.a (by omega) h
  let U : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖ ≤ 1}
  have hU : MeasurableSet U := by
    have he : U = ⋂ k : Fin N, {ξ | ‖ξ k‖ ≤ 1} := by ext ξ; simp [U]
    rw [he]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k).norm measurable_const
  have hOff : F.OffGood N L.I.a b (fun Zh ξ => Zh ∈ Gh ∧ ξ ∈ U) := by
    refine ⟨Gh ×ˢ U,hGh.1.prod hU,fun _ h => h,Gh,hGh.1,?_,?_⟩
    · simpa only [one_mul] using hGh.2
    · intro Zh hZh
      let (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := hprob _
      have h := op_unit_ae (ν := fun i => F.offLaw N L.I.a (Zh i)) (fun i => hunit (Zh i))
      have he : {ξ | (Zh,ξ) ∉ Gh ×ˢ U} = {ξ | ¬ ∀ i, ‖ξ i‖ ≤ 1} := by
        ext ξ
        simp [U,hZh]
      rw [he,ae_iff.mp h]
      exact zero_le
  have hp := (tut_log_le_p N (by omega)).2
  refine arr_hat_mono (arr_hat_inter hp hGoff hOff) ?_
  intro Zh ξ hw
  let Z := shift Zh ξ
  have hξ : ∀ i, ‖ξ i‖ ≤ 1 := hw.2.2
  obtain ⟨O,hO,hcount⟩ := hG' Z hw.1
  obtain ⟨S,hS⟩ := hGh' Zh hw.2.1
  let L' : Restart N := {L with I := {L.I with P := likelihoodScale N}}
  have hOut' : OutRestart P F L' (1*logScale N^(0:ℕ)) := by
    simpa only [pow_zero,mul_one] using w2_hat_boundary_normalize L h.two ⟨_,hOut⟩
  have hnormal (i j : Fin N) (t : ℝ) :
      arr_hat_y F L' χ Zh Z i j t = arr_hat_y F L χ Zh Z i j t := rfl
  have hlog := tcl_log_ge_one N (by omega)
  have hlo := zero_le_one.trans hlog
  obtain ⟨hl,_,hl2⟩ := tasm_logScale N (by omega)
  dsimp only
  refine ⟨O ∪ Sᶜ,?_,?_⟩
  · have hcard : ((O ∪ Sᶜ).card:ℝ) ≤ (O.card:ℝ)+Sᶜ.card := by exact_mod_cast Finset.card_union_le O Sᶜ
    refine (hcard.trans (add_le_add hO hS.missing)).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hp)
    unfold A
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) hC.le) ?_
    calc
      _ ≤ D*(2*Real.log N)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hl) hl2 _) hD.le
      _ = (D*(2:ℝ)^n)*Real.log N^n := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) (by positivity)
  · intro r hr u hu z hz M hM hCo d hdeg
    refine (hcount r hr u hu z hz M (fun τ hτ => ?_) hCo d hdeg).trans ?_
    · obtain ⟨hinj,hdel,hlo,hhi,hpr,hf⟩ := hM τ hτ
      refine ⟨hinj,fun i hm => hdel i (Finset.mem_union_left _ hm),hlo,hhi,hpr,?_⟩
      have hm (i) : τ i ∈ S := by
        by_contra h
        exact hdel i (Finset.mem_union_right _ (Finset.mem_compl.mpr h))
      exact Hfine F N L' (by omega) h hOut' Zh ξ hξ S hS _ (hm 0) _ (hm 1) r hr z hz hpr hf
    · have he : 0 ≤ r := (stg_rdir_pos N (by omega)).le.trans hr.1
      have hz₀ : 0 ≤ z := (stg_eps_pos F N (by omega)).le.trans hz.1
      have hu₀ : 0 ≤ u := (div_nonneg (stg_bf_pos N (by omega)).le (by norm_num)).trans hu.1
      have hmin : 0 ≤ min r z := le_min he hz₀
      have hac : C ≤ A := le_add_of_nonneg_right (by positivity)
      gcongr

end ChaosF.Proofs
