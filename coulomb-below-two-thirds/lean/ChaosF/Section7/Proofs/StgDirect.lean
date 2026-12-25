module

public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.StgBoundary
public import ChaosF.Section7.Proofs.StgParFar
public import ChaosF.Section7.Proofs.StgBudget

/-! # Clause `direct` on one array (Part 3, point N).

Classes: dyadic in the relative speed `u` and in the predictor distance `y`.  The pairs with `pr ≤ R` are counted by
`stg_boundary`, those with `pr > R` by `stg_far`; both give `C N² y z² u³ D`, and each class then costs `D u² h`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

/-- The arithmetic of one class. -/
theorem stg_direct_arith (u y h : ℝ) (hu : 0 < u) (hy : 0 < y) (hh : 0 < h) :
    u ^ 3 * (min h (y / u) * (h + y / u)) ≤ 2 * u ^ 2 * h * y := by
  have h0 : 0 ≤ y / u := (div_pos hy hu).le
  have key : min h (y / u) * (h + y / u) ≤ 2 * h * (y / u) := by
    rcases le_total (y / u) h with hc | hc
    · rw [min_eq_right hc]
      nlinarith [mul_le_mul_of_nonneg_left hc h0]
    · rw [min_eq_left hc]
      nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  refine (mul_le_mul_of_nonneg_left key (pow_nonneg hu.le 3)).trans (le_of_eq ?_)
  field_simp

set_option maxHeartbeats 800000 in
/-- Clause `direct` on one array. -/
theorem stg_direct_array (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => stg_direct F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha _ fun Cl ml Ct mt C₀ m₀ hC₀ => ?_
  obtain ⟨Cn, hCn, mn, N₁, hbd⟩ := stg_boundary P hP Bs T pad Cf cf κ hκ0 (a + 2) (by linarith)
  obtain ⟨Cz, hCz, mz, N₃, hfar⟩ := stg_far P hP Bs T pad Cf cf κ hκ0 (a + 2) (by linarith) 4 196 2
  obtain ⟨N₂, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨W0, hW0d⟩ : ∃ W0 : ℝ, W0 = 196 * (512 * (Cn + Cz) * (2 * (C₀ + 1))) := ⟨_, rfl⟩
  have hW00 : 0 < W0 := by rw [hW0d]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = mn + mz + (6 + m₀) := ⟨_, rfl⟩
  refine ⟨Cn + Cz + W0, 1, by positivity, one_pos, m, N₁ + N₂ + N₃ + 3, fun F N L back hN hS hL => ?_⟩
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
  obtain ⟨G₁, hG₁, hGp₁⟩ := hbd F N L back (by omega) hS ⟨_, hL⟩ ha1 hab hL.suffix hL.stop
  obtain ⟨G₂, hG₂, hGp₂⟩ := hfar F N L back (by omega) hS ⟨_, hL⟩ (Fin K × Fin K) hcardN hcard uu yy huulo
  have hG : SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) (G₁ ∩ G₂) := by
    have e : a + 1 + 1 = a + 2 := by ring
    exact tasm_sampleGood_inter (a + 1) hp1 _ _ _ (e ▸ hG₁) (e ▸ hG₂)
  refine ⟨G₁ ∩ G₂, hG, fun Z hZ S₀ hpr _ => ?_⟩
  obtain ⟨O₁, hO₁, hcount₁⟩ := hGp₁ Z hZ.1
  obtain ⟨O₂, hO₂, hcount₂⟩ := hGp₂ Z hZ.2
  refine ⟨O₁ ∪ O₂, ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ hΛ₁ => ?_⟩
  · have hu : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card : ℝ) + O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have hpw : ∀ k : ℕ, k ≤ m → Real.log N ^ k ≤ logScale N ^ m := fun k hk =>
      (pow_le_pow_left₀ hlog0 hlogL k).trans (pow_le_pow_right₀ hL1 hk)
    have h1 : (O₁.card : ℝ) ≤ Cn * logScale N ^ m * likelihoodScale N :=
      hO₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpw mn (by omega)) hCn.le) hp0)
    have h2 : (O₂.card : ℝ) ≤ Cz * logScale N ^ m * likelihoodScale N :=
      hO₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpw mz (by omega)) hCz.le) hp0)
    have h4 : 0 ≤ W0 * logScale N ^ m * likelihoodScale N :=
      mul_nonneg (mul_nonneg hW00.le (pow_nonneg hL0 _)) hp0
    have e : (Cn + Cz + W0) * logScale N ^ m * likelihoodScale N = Cn * logScale N ^ m * likelihoodScale N +
        Cz * logScale N ^ m * likelihoodScale N + W0 * logScale N ^ m * likelihoodScale N := by ring
    linarith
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
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := ⟨_, rfl⟩
  have hmem : ∀ e, ∀ τ ∈ 𝒯 e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ yy e ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := fun e τ hτ => by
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
        Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * Wt i j else 0) ≤
      ∑ e : Fin K × Fin K, V e * ((𝒯 e).card : ℝ) := by
    refine stg_pair_sum S
      (fun i j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j) ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j) _ 𝒯 V hV0
      (fun i hi j hj hne hp => ?_) (fun i hi j hj hne hp => ?_)
    · obtain ⟨hp, hf⟩ := hp
      obtain ⟨hsp1, hsp2, hsp3⟩ := stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3
      obtain ⟨hpr0, hprN⟩ := stg_pair_pr F L back Z P Bs T pad Cf cf κ z' _ hS hL hτpad hκ0.le hκρ hz'I hsm
        hlog i j (hspeed i hi) (hspeed j hj) hf h3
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
        have hWw : Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ≤ 4 * (charge N / z' ^ 2) := by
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
        exact fun hf => hp ⟨h, (tut_shell_fine F N L back Z κ hκ0.le (ypos F L back Z) z z' hz0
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
      fun 𝒮 h𝒮 v => hd ▸ stg_pair_degree F L back Z P Bs T pad Cf cf κ z' _ C₀ m₀ hS hL hκ0.le hκρ hz'ρ
        S S' hSS hCo 𝒮 (fun τ hτ => by
          obtain ⟨-, h0, h1, -, -, -, h6⟩ := hmem e τ (h𝒮 hτ)
          exact ⟨h0, h1, h6⟩) v
    have hlab : ∀ τ ∈ 𝒯 e, ∀ i : Fin 2, τ i ∉ O₁ ∧ τ i ∉ O₂ := fun τ hτ i => by
      obtain ⟨-, h0, h1, -⟩ := hmem e τ hτ
      have hx : ∀ x ∈ S, x ∉ O₁ ∧ x ∉ O₂ := fun x hx =>
        ⟨fun h => hSO x hx (Finset.mem_union_left _ h), fun h => hSO x hx (Finset.mem_union_right _ h)⟩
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
