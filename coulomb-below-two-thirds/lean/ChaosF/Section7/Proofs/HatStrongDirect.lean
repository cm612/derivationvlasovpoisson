module

public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.StgBoundary
public import ChaosF.Section7.Proofs.StgParFar
public import ChaosF.Section7.Proofs.StgBudget

public import ChaosF.Section7.Proofs.StgDirect
public import ChaosF.Section7.Proofs.HatStrongBoundary
public import ChaosF.Section7.Proofs.HatStrongFar
public import ChaosF.Section7.Proofs.ArrHatBase

/-! # Direct strong-edge clause on the translated law -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

theorem w2_hat_strong_pair_pr {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf κ z Λ : ℝ) (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hτpad : scTau N ≤ pad / 2) (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (hsm : 32 * Cf * scTau N ≤ scBf N) (hlog : 10 ≤ Real.log N)
    (i j : Fin N) (hi : ‖(Z i).2‖ ≤ logScale N ^ 2) (hj : ‖(Z j).2‖ ≤ logScale N ^ 2)
    (hf : ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i j t).1‖ ≤ 20*scRf N) (hN3 : 3 ≤ N) :
    0 < L.I.pr F.E back (Z i) (Z j) ∧ L.I.pr F.E back (Z i) (Z j) ≤ (N : ℝ) ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hsb : L.I.from' back ≤ L.I.b := by
    unfold Step.from'
    split_ifs
    exacts [le_rfl, hL.order]
  have hab := hL.order
  have hε : 0 < F.E.ε N := by
    change 0 < coreRadius F.E.β N
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  have hR1 : scRf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hρ1 : scRho N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hbf1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have ha1 : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  obtain ⟨t, ht, hx⟩ := hf
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) := fun _ hu => ⟨hu.1, by linarith [hu.2, hS.ok.length]⟩
  have hrel : ∀ v : ℝ, (F.rel (L.I.from' back) Z i j v).1 =
      (F.E.φ v (L.I.from' back) (Z i)).1 - (F.E.φ v (L.I.from' back) (Z j)).1 := fun _ => rfl
  rw [hrel] at hx
  -- drift of the positions
  have hV : ∀ w : Phase, ‖w.2‖ ≤ logScale N ^ 2 →
      ‖(F.E.φ L.I.a (L.I.from' back) w).1 - (F.E.φ t (L.I.from' back) w).1‖ ≤
        (logScale N ^ 2 + Cf * scTau N) * 1 := by
    intro w hw
    have h1 := tasm_pos_drift (L.I.from' back) P Bs T pad Cf cf hS w hτpad (logScale N ^ 2 + Cf * scTau N)
      (by linarith) t L.I.a (hwin ht) (hwin ha1)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have h2 := hwin ht
      have h3 := hwin ha1
      exact (abs_le.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩).trans hτ1
    · have := mul_nonneg hS.env.data.C_pos.le hτ
      positivity
  have hdist : ‖(F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1‖ ≤
      20 + 2 * (logScale N ^ 2 + 1) := by
    have e : (F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1 =
        ((F.E.φ t (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z j)).1) +
        (((F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ t (L.I.from' back) (Z i)).1) -
        ((F.E.φ L.I.a (L.I.from' back) (Z j)).1 - (F.E.φ t (L.I.from' back) (Z j)).1)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_sub_le _ _).trans (add_le_add (hV (Z i) hi) (hV (Z j) hj))
    have h2 : Cf * scTau N ≤ 1 := by linarith
    linarith
  have hL0 : 0 ≤ logScale N := zero_le_one.trans (tasm_logScale N hN3).1
  have hLN : logScale N ≤ (N : ℝ) := by
    change Real.log (2 * (N : ℝ)) ≤ _
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N / 2 by positivity)
    have e : Real.log (2 * (N : ℝ)) = Real.log (N / 2) + Real.log 4 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h4 : Real.log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    linarith
  have hN10 : (100 : ℝ) ≤ N := by
    have h1 := (Real.le_log_iff_exp_le hN0).1 hlog
    have h2 : (100 : ℝ) ≤ Real.exp 10 := by
      have h3 := Real.pow_div_factorial_le_exp (x := 10) (by norm_num) 3
      norm_num [Nat.factorial] at h3
      linarith
    linarith
  have hbdd : BddBelow ((fun u => max (F.E.ε N) ‖(L.I.path F.E back u (Z i)).1 -
      (L.I.path F.E back u (Z j)).1‖) '' Icc L.I.a L.I.b) := by
    refine ⟨F.E.ε N, ?_⟩
    rintro v ⟨u, -, rfl⟩
    exact le_max_left _ _
  refine ⟨?_, ?_⟩
  · refine hε.trans_le (le_csInf ((nonempty_Icc.2 hab).image _) ?_)
    rintro v ⟨u, -, rfl⟩
    exact le_max_left _ _
  · refine (csInf_le hbdd ⟨L.I.a, left_mem_Icc.2 hab, rfl⟩).trans (max_le ?_ ?_)
    · exact (hz.1.trans (hz.2.trans hρ1)).trans (one_le_pow₀ hN1)
    · change ‖(F.E.φ L.I.a (L.I.from' back) (Z i)).1 - (F.E.φ L.I.a (L.I.from' back) (Z j)).1‖ ≤ _
      refine hdist.trans ?_
      have h1 : logScale N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hL0 hLN 2
      have h2 : 100 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
        rw [show (N : ℝ) ^ 3 = N * N ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hN10 (sq_nonneg _)
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
      linarith

set_option maxHeartbeats 800000 in
/-- Clause `direct` on one array. -/
theorem w2_hat_strong_direct_base (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z Y Λ Λ₁ c S₀ S => stg_direct F L false Z Y κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨Cn, hCn, mn, N₁, hbd⟩ := w2_hat_strong_boundary P hP Bs T pad Cf cf κ (a+3) (zero_le_one.trans hκ) (by linarith) χ hχ
  obtain ⟨Cz, hCz, mz, N₃, hfar⟩ := w2_hat_strong_far P hP Bs T pad Cf cf κ hκ (a+3) (by linarith) 4 196 2 χ hχ
  obtain ⟨Cj,hCj,mj,N₄,hnear⟩ := w2_hat_strong_near P hP Bs T pad Cf cf κ χ hχ hκ (a+3) (by linarith)
  obtain ⟨Ca,hCa,ma,N₅,hadj⟩ := arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ (a+1+1+1) (by linarith)
  obtain ⟨N₂, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨W0, hW0d⟩ : ∃ W0 : ℝ, W0 = 196 * (512 * (Cn + Cz) * (2 * (C₀ + 1))) := ⟨_, rfl⟩
  have hW00 : 0 < W0 := by rw [hW0d]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = mn + mz + mj + ma + (6 + m₀) := ⟨_, rfl⟩
  refine ⟨Cn + Cz + Cj + Ca + W0, 1, by positivity, one_pos, m,
    N₁ + N₂ + N₃ + N₄ + N₅ + 3, fun F N L hN hS hout => ?_⟩
  let back := false
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  obtain ⟨hτpad, hsm, hlog, hκρ⟩ := hsc F N _ (by omega) hS
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hab := hL.order
  have ha1 : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 < charge N := by rw [hq]; positivity
  obtain ⟨Rd, hRd⟩ : ∃ Rd : ℝ, Rd = scRdir N := ⟨_, rfl⟩
  have hRd0 : 0 < Rd := by rw [hRd, stg_scRdir_eq N hN0]; positivity
  have hRdR : Rd ≤ scRf N := by
    rw [hRd, stg_scRdir_eq N hN0, stg_scRf_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  -- the classes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKlog : (K : ℝ) ≤ 14 * Real.log N := by
    rw [hK]
    refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
    norm_num
  have hKL : (K : ℝ) ≤ 14 * logScale N := by linarith
  have hN14 : (14 : ℝ) ≤ N := by
    have h1 := (Real.le_log_iff_exp_le hN0).1 hlog
    have h2 := Real.add_one_le_exp (10 : ℝ)
    have h4 := Real.pow_div_factorial_le_exp (x := 10) (by norm_num) 3
    norm_num [Nat.factorial] at h4
    linarith
  obtain ⟨uu, huu⟩ : ∃ uu : Fin K × Fin K → ℝ, uu = fun e => scBf N / 4 * 2 ^ (e.1 : ℕ) := ⟨_, rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy : Fin K × Fin K → ℝ, yy = fun e => Rd * 2 ^ ((e.2 : ℕ) + 1) := ⟨_, rfl⟩
  have huulo : ∀ e, scBf N / 4 ≤ uu e := fun e => by
    rw [huu]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have huu0 : ∀ e, 0 < uu e := fun e => lt_of_lt_of_le (by positivity) (huulo e)
  have hyylo : ∀ e, Rd ≤ yy e := fun e => by
    rw [hyy]
    exact le_mul_of_one_le_right hRd0.le (one_le_pow₀ (by norm_num))
  have hyy0 : ∀ e, 0 < yy e := fun e => hRd0.trans_le (hyylo e)
  have hcard : (Fintype.card (Fin K × Fin K) : ℝ) ≤ 196 * Real.log N ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have := mul_le_mul hKlog hKlog (Nat.cast_nonneg K) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have hcardN : (Fintype.card (Fin K × Fin K) : ℝ) ≤ (N : ℝ) ^ 4 := by
    refine hcard.trans ?_
    have h1 := Real.log_le_self hN0.le
    have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
    have h4 : (196 : ℝ) ≤ (N : ℝ) ^ 2 :=
      (show (196 : ℝ) ≤ 14 ^ 2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN14 2)
    rw [show (N : ℝ) ^ 4 = N ^ 2 * N ^ 2 by ring]
    exact mul_le_mul h4 h2 (sq_nonneg _) (sq_nonneg _)
  have H1 := hbd F N L (by omega) hS ⟨_,hout⟩
  have H2 := hfar F N L (by omega) hS ⟨_,hout⟩ (Fin K × Fin K) hcardN hcard uu yy huulo
  have H3 := hnear F N L (by omega) hS ⟨_,hout⟩
  have H4 := hadj F N L (by omega) hS ⟨_,hout⟩
  have e : a+2+1 = a+3 := by ring
  have e' : a+1+1 = a+2 := by ring
  have e'' : a+1+1+1 = a+3 := by ring
  refine arr_hat_mono (arr_hat_inter (a := a+1) hp1
    (e' ▸ arr_hat_inter (a := a+2) hp1 (e ▸ H1) (e ▸ H2))
    (e' ▸ arr_hat_inter (a := a+2) hp1 (e ▸ H3) ((e''.trans e.symm) ▸ H4))) ?_
  intro Zh ξ H
  let Z := shift Zh ξ
  let Y₀ := arr_hat_y F L χ Zh Z
  obtain ⟨O₁,hO₁,hcount₁⟩ := H.1.1
  obtain ⟨O₂,hO₂,hcount₂⟩ := H.1.2
  obtain ⟨Oj,hOj,hNear⟩ := H.2.1
  obtain ⟨Oa,hOa,hAdj⟩ := H.2.2
  dsimp only
  intro S₀ hpr _
  refine ⟨(O₁ ∪ O₂) ∪ (Oj ∪ Oa),?_,fun S S' hSS₀ hSO hSS hCo Λ₁ hΛ₁ => ?_⟩
  · have h01 : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card : ℝ)+O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have h23 : ((Oj ∪ Oa).card : ℝ) ≤ (Oj.card : ℝ)+Oa.card := by exact_mod_cast Finset.card_union_le Oj Oa
    have hu : (((O₁ ∪ O₂) ∪ (Oj ∪ Oa)).card : ℝ) ≤ ((O₁ ∪ O₂).card : ℝ)+ (Oj ∪ Oa).card := by
      exact_mod_cast Finset.card_union_le (O₁ ∪ O₂) (Oj ∪ Oa)
    have hb (D : ℝ) (hD : 0 ≤ D) (k : ℕ) (hk : k ≤ m) :
        D*logScale N^k*likelihoodScale N ≤ D*logScale N^m*likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hk) hD) hp0
    have hb₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlogL mn) hCn.le) hp0
    have h1 := (hO₁.trans hb₁).trans (hb Cn hCn.le mn (by omega))
    have h2 := hO₂.trans (hb Cz hCz.le mz (by omega))
    have h3 := hOj.trans (hb Cj hCj.le mj (by omega))
    have h4 := hOa.trans (hb Ca hCa.le ma (by omega))
    nlinarith only [hu,h01,h23,h1,h2,h3,h4,show 0 ≤ W0*logScale N^m*likelihoodScale N by positivity]
  have hkeepj (i : Fin N) (hi : i ∈ S) : i ∉ Oj := fun he =>
    hSO i hi (Finset.mem_union_right _ (Finset.mem_union_left _ he))
  have hkeepa (i : Fin N) (hi : i ∈ S) : i ∉ Oa := fun he =>
    hSO i hi (Finset.mem_union_right _ (Finset.mem_union_right _ he))
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hz'I : z' ∈ Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz, hz'ρ⟩
  have hspeed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hpr.speed i (hSS₀ hi)
  have hh : 0 < L.I.h := by
    have hsH : 0 < scH N := Real.rpow_pos_of_pos hN0 _
    rcases hL.level with ⟨hh, -, -, -⟩ | ⟨hh, -, -, -⟩
    · rw [hh]
      exact Real.rpow_pos_of_pos hN0 _
    · rw [hh]
      exact hsH
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Fin K × Fin K → Finset (Fin 2 → Fin N), 𝒯 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ yy e ∧
      Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := ⟨_, rfl⟩
  have hmem : ∀ e, ∀ τ ∈ 𝒯 e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ yy e ∧
      Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := fun e τ hτ => by
    rw [h𝒯] at hτ
    exact (Finset.mem_filter.1 hτ).2
  obtain ⟨V, hV⟩ : ∃ V : Fin K × Fin K → ℝ, V = fun e => 4 * (charge N / z' ^ 2) *
      (4 * (charge N / yy e ^ 2) * min L.I.h (yy e / uu e) * (L.I.h + yy e / uu e)) := ⟨_, rfl⟩
  have hV0 : ∀ e, 0 ≤ V e := fun e => by
    have h1 := hyy0 e
    have h2 := huu0 e
    have h4 : 0 ≤ min L.I.h (yy e / uu e) := le_min hh.le (div_pos h1 h2).le
    have h5 : 0 ≤ L.I.h + yy e / uu e := add_nonneg hh.le (div_pos h1 h2).le
    rw [hV]
    dsimp only
    positivity
  obtain ⟨Wt, hWt⟩ : ∃ Wt : Fin N → Fin N → ℝ, Wt = fun i j =>
      charge N / L.I.pr F.E back (Z i) (Z j) ^ 2 *
        min L.I.h (L.I.pr F.E back (Z i) (Z j) / spd F L back Z i j) *
        (L.I.h + min (scTau N) (L.I.pr F.E back (Z i) (Z j) / spd F L back Z i j)) := ⟨_, rfl⟩
  have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (if scRdir N ≤ L.I.pr F.E back (Z i) (Z j) then
        Ww F L back Z Y₀ κ z (Icc L.I.b L.T') i j * Wt i j else 0) ≤
      ∑ e : Fin K × Fin K, V e * ((𝒯 e).card : ℝ) := by
    refine stg_pair_sum S
      (fun i j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j) ∧
        Fine F L back Z Y₀ κ z' (Icc L.I.b L.T') i j) _ 𝒯 V hV0
      (fun i hi j hj hne hp => ?_) (fun i hi j hj hne hp => ?_)
    · obtain ⟨hp, hf⟩ := hp
      obtain ⟨hsp1, hsp2, hsp3⟩ := stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3
      obtain ⟨hpr0, hprN⟩ := w2_hat_strong_pair_pr F L back Z P Bs T pad Cf cf κ z' _ hS hL hτpad hκ0.le hκρ hz'I hsm
        hlog i j (hspeed i hi) (hspeed j hj)
        (by obtain ⟨t,ht,hx⟩ := hNear z' hz'ρ i (hkeepj _ hi) j (hkeepj _ hj) hf
            exact ⟨t,⟨hL.start.trans (hL.order.trans ht.1),ht.2.trans hL.stop⟩,hx⟩) h3
      have hN5 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 5 := by
        rw [← Real.rpow_add hN0, ← Real.rpow_natCast (N : ℝ) 5]
        norm_num
      have h6N : 0 ≤ (N : ℝ) ^ (6 : ℝ) := Real.rpow_nonneg hN0.le _
      have h35 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
      have hlo : scBf N / 4 ≤ spd F L back Z i j := by linarith
      have hup : spd F L back Z i j ≤ scBf N / 4 * (N : ℝ) ^ (6 : ℝ) := by
        refine hsp2.trans ?_
        have h1 := Real.log_le_self hN0.le
        have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 h1 2
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ scBf N := by
          have e : scBf N = (N : ℝ) ^ ((-90000 : ℝ) * eta) := by
            rw [scBf, stg_powScale_eq]
            norm_num
          rw [e]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 h6N
        rw [hN5] at h5
        have h7 : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
          rw [show (N : ℝ) ^ 5 = N ^ 3 * N ^ 2 by ring]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (show (16 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
        linarith
      have hrup : L.I.pr F.E back (Z i) (Z j) ≤ Rd * (N : ℝ) ^ (6 : ℝ) := by
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ Rd := by
          rw [hRd, stg_scRdir_eq N hN0]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 h6N
        rw [hN5] at h5
        exact hprN.trans (h35.trans h5)
      obtain ⟨e₁, he₁, h11, h12⟩ := tasm_dyadic N h3 6 (scBf N / 4) (spd F L back Z i j) (by positivity) hlo hup
      obtain ⟨e₂, he₂, h21, h22⟩ := tasm_dyadic N h3 6 Rd (L.I.pr F.E back (Z i) (Z j)) hRd0 (hRd ▸ hp) hrup
      rw [← hK] at he₁ he₂
      obtain ⟨e, he⟩ : ∃ e : Fin K × Fin K, e = (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) := ⟨_, rfl⟩
      have hue : uu e = scBf N / 4 * 2 ^ e₁ := by rw [huu, he]
      have hye : yy e = Rd * 2 ^ (e₂ + 1) := by rw [hyy, he]
      have h2u : spd F L back Z i j ≤ 2 * uu e := by
        rw [hue]
        exact h12.trans (le_of_eq (by rw [pow_succ]; ring))
      have h1u : uu e ≤ spd F L back Z i j := hue ▸ h11
      have hry : L.I.pr F.E back (Z i) (Z j) ≤ yy e := hye ▸ h22
      have h2r : yy e ≤ 2 * L.I.pr F.E back (Z i) (Z j) := by
        rw [hye]
        refine le_trans (le_of_eq (by rw [pow_succ]; ring)) (mul_le_mul_of_nonneg_left h21 zero_le_two)
      have hij : i ≠ j := hf.1
      refine ⟨e, ?_, ?_⟩
      · rw [h𝒯]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hi, hj, h1u, h2u, hry, hf⟩
        intro x y' hxy
        fin_cases x <;> fin_cases y' <;> first
          | rfl
          | exact absurd hxy hij
          | exact absurd hxy.symm hij
      · rw [ite_eq_left hp]
        obtain ⟨r, hr⟩ : ∃ r : ℝ, r = L.I.pr F.E back (Z i) (Z j) := ⟨_, rfl⟩
        obtain ⟨u, hu⟩ : ∃ u : ℝ, u = spd F L back Z i j := ⟨_, rfl⟩
        rw [← hr] at hpr0 hry h2r
        rw [← hu] at h1u
        have hWe : Wt i j = charge N / r ^ 2 * min L.I.h (r / u) * (L.I.h + min (scTau N) (r / u)) := by
          rw [hWt, hr, hu]
        have hu0 : 0 < u := (huu0 e).trans_le h1u
        have hτ0 : 0 ≤ scTau N := Real.rpow_nonneg hN0.le _
        have hru : r / u ≤ yy e / uu e := div_le_div₀ (hyy0 e).le hry (huu0 e) h1u
        have hru0 : 0 ≤ r / u := (div_pos hpr0 hu0).le
        have hm0 : 0 ≤ min L.I.h (r / u) := le_min hh.le hru0
        have hWt0 : 0 ≤ Wt i j := by
          rw [hWe]
          have : 0 ≤ L.I.h + min (scTau N) (r / u) := add_nonneg hh.le (le_min hτ0 hru0)
          positivity
        have hWw : Ww F L back Z Y₀ κ z (Icc L.I.b L.T') i j ≤ 4 * (charge N / z' ^ 2) := by
          unfold Ww
          split_ifs
          · have h1 : z' ^ 2 ≤ 4 * z ^ 2 := by
              have := pow_le_pow_left₀ hz'0.le hz'z 2
              linarith
            rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hz0 2) (pow_pos hz'0 2)]
            have := mul_le_mul_of_nonneg_left h1 hq0.le
            linarith
          · positivity
        have hW1 : Wt i j ≤ 4 * (charge N / yy e ^ 2) * min L.I.h (yy e / uu e) * (L.I.h + yy e / uu e) := by
          rw [hWe]
          have h1 : charge N / r ^ 2 ≤ 4 * (charge N / yy e ^ 2) := by
            have h2 : yy e ^ 2 ≤ 4 * r ^ 2 := by
              have := pow_le_pow_left₀ (hyy0 e).le h2r 2
              linarith
            rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hpr0 2) (pow_pos (hyy0 e) 2)]
            have := mul_le_mul_of_nonneg_left h2 hq0.le
            linarith
          have h2 : min L.I.h (r / u) ≤ min L.I.h (yy e / uu e) := min_le_min le_rfl hru
          have h4 : L.I.h + min (scTau N) (r / u) ≤ L.I.h + yy e / uu e :=
            add_le_add le_rfl ((min_le_right _ _).trans hru)
          have h5 : 0 ≤ 4 * (charge N / yy e ^ 2) := by positivity
          have h6 : 0 ≤ min L.I.h (yy e / uu e) := le_min hh.le (hru0.trans hru)
          exact mul_le_mul (mul_le_mul h1 h2 hm0 h5) h4 (add_nonneg hh.le (le_min hτ0 hru0)) (mul_nonneg h5 h6)
        rw [hV]
        exact mul_le_mul hWw hW1 hWt0 (by positivity)
    · split_ifs with h
      · unfold Ww
        rw [ite_eq_right, zero_mul]
        exact fun hf => hp ⟨h, (tut_shell_fine F N L back Z κ hκ0.le Y₀ z z' hz0
          (Icc L.I.b L.T') hzz hz'z i j).1 hf⟩
      · rfl
  suffices hmain : ∑ e : Fin K × Fin K, V e * ((𝒯 e).card : ℝ) ≤ Λ₁ * L.I.h by
    refine le_trans (le_of_eq ?_) (hsum.trans hmain)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, hWt]
  -- each class
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  have hdle : ((2 * d : ℕ) : ℝ) ≤ 2 * (C₀ + 1) * logScale N ^ m₀ := by
    have h3'' := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le (pow_nonneg hL0 m₀))).le
    have h4'' : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
    have : (d : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by rw [hd]; linarith
    push_cast
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 512 * (Cn + Cz) * (2 * (C₀ + 1) * logScale N ^ m₀) * logScale N ^ 4 * L.I.h :=
    ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    have := pow_nonneg hL0 m₀
    have := hh.le
    positivity
  have hclass : ∀ e ∈ (Finset.univ : Finset (Fin K × Fin K)), V e * ((𝒯 e).card : ℝ) ≤ W := by
    intro e _
    rcases Finset.eq_empty_or_nonempty (𝒯 e) with h | ⟨τ₀, hτ₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact hW0
    obtain ⟨-, h00, h01, hu1, hu2, -, hf0⟩ := hmem e τ₀ hτ₀
    have hu4 : uu e ≤ 4 * Real.log N ^ 2 := hu1.trans (stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS
      hτpad hsm hlog _ _ _ _ (hspeed _ h00) (hspeed _ h01) hf0 h3).2.1
    have hu0 := huu0 e
    have hy0 := hyy0 e
    have hdeg : ∀ 𝒮 : Finset (Fin 2 → Fin N), 𝒮 ⊆ 𝒯 e → ∀ v, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 2 * d :=
      fun 𝒮 h𝒮 v => hd ▸ w2_hat_strong_pair_degree F L back Z Y₀ κ z' C₀ m₀ S S' hSS hCo 𝒮 (fun τ hτ => by
          obtain ⟨-, h0, h1, -, -, -, h6⟩ := hmem e τ (h𝒮 hτ)
          exact ⟨h0, h1, h6⟩) (fun i hi j hj hf => hAdj z' hz'ρ i (hkeepa _ hi) j (hkeepa _ hj) hf) v
    have hlab : ∀ τ ∈ 𝒯 e, ∀ i : Fin 2, τ i ∉ O₁ ∧ τ i ∉ O₂ := fun τ hτ i => by
      obtain ⟨-, h0, h1, -⟩ := hmem e τ hτ
      have hx : ∀ x ∈ S, x ∉ O₁ ∧ x ∉ O₂ := fun x hx =>
        ⟨fun h => hSO x hx (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
          fun h => hSO x hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact hx _ h0
      · exact hx _ h1
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 2 * yy e * z' ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ) := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    -- near pairs
    obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset (Fin 2 → Fin N), 𝒜 = (𝒯 e).filter fun τ =>
        L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ scRf N := ⟨_, rfl⟩
    obtain ⟨ℬ, hℬ⟩ : ∃ ℬ : Finset (Fin 2 → Fin N), ℬ = (𝒯 e).filter fun τ =>
        ¬ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ scRf N := ⟨_, rfl⟩
    have hsplit : (𝒯 e).card = 𝒜.card + ℬ.card := by
      rw [h𝒜, hℬ, Finset.card_filter_add_card_filter_not]
    have h𝒜T : 𝒜 ⊆ 𝒯 e := h𝒜 ▸ Finset.filter_subset _ _
    have hℬT : ℬ ⊆ 𝒯 e := hℬ ▸ Finset.filter_subset _ _
    have hA : (𝒜.card : ℝ) ≤ Cn * Y := by
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = min (yy e) (scRf N) := ⟨_, rfl⟩
      have hyI : y ∈ Icc (scRdir N) (scRf N) := by
        rw [← hRd, hy]
        exact ⟨le_min (hyylo e) hRdR, min_le_right _ _⟩
      have hy0' : 0 ≤ y := le_trans (hRd ▸ hRd0.le) hyI.1
      have hyle : y ≤ yy e := hy ▸ min_le_left _ _
      have hc := hcount₁ y hyI (uu e) ⟨huulo e, hu4⟩ z' hz'I 𝒜 (fun τ hτ => by
          have hτT := h𝒜T hτ
          obtain ⟨hinj, h0, h1, h2, h4, h5, h6⟩ := hmem e τ hτT
          rw [h𝒜] at hτ
          refine ⟨hinj, fun i => (hlab τ hτT i).1, h2, h4, ?_, h6⟩
          rw [hy]
          exact le_min h5 (Finset.mem_filter.1 hτ).2)
        ⟨_, S', hCo, fun τ hτ i => by
          obtain ⟨-, h0, h1, -⟩ := hmem e τ (h𝒜T hτ)
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · exact hSS h0
          · exact hSS h1⟩
        (2 * d) (hdeg 𝒜 h𝒜T)
      refine hc.trans ?_
      have h1 : y * z' * min y z' ≤ yy e * z' ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_right hyle hz'0.le) (min_le_right y z')
          (le_min hy0' hz'0.le) (mul_nonneg hy0.le hz'0.le)
        exact this.trans (le_of_eq (by ring))
      have h2 : 0 ≤ Cn * (N : ℝ) ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ) := by positivity
      have e1 : Cn * (N : ℝ) ^ 2 * y * z' * min y z' * uu e ^ 3 * ((2 * d : ℕ) : ℝ) =
          (Cn * (N : ℝ) ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ)) * (y * z' * min y z') := by ring
      have e2 : Cn * Y = (Cn * (N : ℝ) ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ)) * (yy e * z' ^ 2) := by rw [hY]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h1 h2
    have hB : (ℬ.card : ℝ) ≤ Cz * Y := by
      rcases Finset.eq_empty_or_nonempty ℬ with h | ⟨τ₁, hτ₁⟩
      · rw [h, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg hCz.le hY0
      have hRy : scRf N ≤ yy e := by
        have h5 := (hmem e τ₁ (hℬT hτ₁)).2.2.2.2.2.1
        rw [hℬ] at hτ₁
        have := not_le.1 (Finset.mem_filter.1 hτ₁).2
        linarith
      have hc := hcount₂ e z' hz' hz'ρ ℬ (fun τ hτ i => (hlab τ (hℬT hτ) i).2) (fun τ hτ => by
          have hτT := hℬT hτ
          obtain ⟨hinj, h0, h1, h2, h4, h5, h6⟩ := hmem e τ hτT
          rw [hℬ] at hτ
          have hv := (stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ _ _ (hspeed _ h0)
            (hspeed _ h1) h6 h3).2.2 _ (huulo e) h2 h4
          exact ⟨hinj, h6, hv.1, hv.2, (not_le.1 (Finset.mem_filter.1 hτ).2).le, h5⟩)
        (2 * d) (hdeg ℬ hℬT)
      rw [max_eq_left hRy] at hc
      refine hc.trans (le_of_eq ?_)
      rw [hY]
      ring
    have hT : ((𝒯 e).card : ℝ) ≤ (Cn + Cz) * Y := by
      rw [hsplit]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_left hT (hV0 e)).trans ?_
    have e1 : V e * ((Cn + Cz) * Y) = (16 * (Cn + Cz) * ((2 * d : ℕ) : ℝ) / yy e) *
        (uu e ^ 3 * (min L.I.h (yy e / uu e) * (L.I.h + yy e / uu e))) := by
      rw [hV, hY, hq]
      dsimp only
      have := hy0.ne'
      have := hu0.ne'
      have := hz'0.ne'
      field_simp
      ring
    rw [e1]
    refine (mul_le_mul_of_nonneg_left (stg_direct_arith (uu e) (yy e) L.I.h hu0 hy0 hh)
      (div_nonneg (by positivity) hy0.le)).trans ?_
    have e2 : 16 * (Cn + Cz) * ((2 * d : ℕ) : ℝ) / yy e * (2 * uu e ^ 2 * L.I.h * yy e) =
        32 * (Cn + Cz) * ((2 * d : ℕ) : ℝ) * uu e ^ 2 * L.I.h := by
      have := hy0.ne'
      field_simp
      ring
    rw [e2, hW]
    have hlogS : Real.log N ^ 2 ≤ logScale N ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
    have huL : uu e ≤ 4 * logScale N ^ 2 := by linarith
    have hu2 : uu e ^ 2 ≤ 16 * logScale N ^ 4 := by
      refine (pow_le_pow_left₀ hu0.le huL 2).trans (le_of_eq (by ring))
    have h1 : 32 * (Cn + Cz) * ((2 * d : ℕ) : ℝ) * uu e ^ 2 ≤
        32 * (Cn + Cz) * (2 * (C₀ + 1) * logScale N ^ m₀) * (16 * logScale N ^ 4) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hdle (by positivity)) hu2 (sq_nonneg _) ?_
      have := pow_nonneg hL0 m₀
      positivity
    refine (mul_le_mul_of_nonneg_right h1 hh.le).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hKK : ((K * K : ℕ) : ℝ) ≤ 196 * logScale N ^ 2 := by
    push_cast
    have := mul_le_mul hKL hKL (Nat.cast_nonneg K) (by positivity)
    exact this.trans (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_right hKK hW0).trans ?_
  have e : 196 * logScale N ^ 2 * W = W0 * logScale N ^ (6 + m₀) * L.I.h := by
    rw [hW, hW0d, pow_add]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  refine le_trans ?_ hΛ₁
  have h1 : logScale N ^ (6 + m₀) ≤ logScale N ^ m := pow_le_pow_right₀ hL1 (by omega)
  exact mul_le_mul (by linarith) h1 (pow_nonneg hL0 _) (by positivity)

end ChaosF.Proofs
