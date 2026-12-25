module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.StgBoundary
public import ChaosF.Section7.Proofs.StgBudget
public import ChaosF.Section7.Proofs.StgParFar

/-! # Job MKb, clause `partner` of `MarkSums` (point M, Part 3 of the trip brief)

`mkt_partner`: the pairs with a large initial distance, weighted by the near-pair cost.  The pairs are split into
dyadic classes of the predictor distance `pr` and of the relative speed `spd`.  Classes with `pr ≤ R` are counted
by `stg_boundary`, classes with `pr ≥ R` by `stg_far` (which uses the launch relative speed, comparable to `spd`).
In both cases the weight is at most `4 q² / (z y u)` and the number at most `2 C N² y z² u³ D`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The weight of a fine pair of a class, times the class count, is at most `8 C z u² D`. -/
theorem mkp_class_arith (C q N z y u D W c : ℝ) (hqN : q * N = 1) (hz : 0 < z) (hy : 0 < y) (hu : 0 < u)
    (hW : W = 4 * q ^ 2 / (z * y * u)) (hc : c ≤ C * N ^ 2 * (2 * y) * z ^ 2 * u ^ 3 * D) :
    W * c ≤ 8 * C * z * u ^ 2 * D := by
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine (mul_le_mul_of_nonneg_left hc hW0).trans (le_of_eq ?_)
  have e : W * (C * N ^ 2 * (2 * y) * z ^ 2 * u ^ 3 * D) = 8 * C * (q * N) ^ 2 * z * u ^ 2 * D := by
    rw [hW]
    field_simp
    ring
  rw [e, hqN]
  ring

/-- The weight of one fine pair. -/
theorem mkp_weight (q z z' pr pu v u y U B : ℝ) (hq : 0 ≤ q) (hz : 0 < z) (hz' : z' ≤ 2 * z) (hz'0 : 0 < z')
    (hy : 0 < y) (hu : 0 < u) (hpr : y ≤ pr) (hv : u / 2 ≤ v) (hpu : v ≤ pu)
    (hU : U ≤ q / z) (hB0 : 0 ≤ B) (hB : B ≤ q / (pr * pu)) :
    U * B ≤ 4 * q ^ 2 / (z' * y * u) := by
  have h1 : q / z ≤ 2 * q / z' := by
    rw [div_le_div_iff₀ hz hz'0]
    nlinarith [mul_le_mul_of_nonneg_left hz' hq]
  have hpu' : u / 2 ≤ pu := hv.trans hpu
  have h2 : q / (pr * pu) ≤ q / (y * (u / 2)) :=
    div_le_div_of_nonneg_left hq (by positivity) (mul_le_mul hpr hpu' (by positivity) (hy.le.trans hpr))
  refine (mul_le_mul (hU.trans h1) (hB.trans h2) hB0 (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- The clause `partner` of `MarkSums`: the pairs with a large initial distance, weighted by the near-pair cost. -/
theorem mkt_partner (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E back (Z i) (Z j)),
        Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j ≤ Λ₁ * (L.nn * scRho L.nn * charge L.nn) := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha _ fun Cl ml Ct mt C₀ m₀ hC₀ => ?_
  obtain ⟨Cb, hCb, mb, N₁, hbd⟩ := stg_boundary P hP Bs T pad Cf cf κ hκ0 (a + 1 + 1) (by linarith)
  obtain ⟨Cr, hCr, mr, N₃, hfar⟩ := stg_far P hP Bs T pad Cf cf κ hκ0 (a + 1 + 1) (by linarith) 8 196 2
  obtain ⟨N₂, hsc⟩ := stg_pair_scales P Bs T pad Cf cf κ
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 2 * 196 * (8 * (Cb + Cr)) * 16 * (2 * (C₀ + 1)) := ⟨_, rfl⟩
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  refine ⟨Cb + Cr + K0, 1, by positivity, by norm_num, mb + mr + 6 + m₀, N₁ + N₂ + N₃ + 3,
    fun F N L back hN hS hL => ?_⟩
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
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hbf : 0 < scBf N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 < charge N := by rw [hq]; positivity
  have hqN : charge N * (N : ℝ) = 1 := by rw [hq]; field_simp
  obtain ⟨Rd, hRd⟩ : ∃ Rd : ℝ, Rd = scRdir N := ⟨_, rfl⟩
  have hRd0 : 0 < Rd := by rw [hRd]; exact stg_rdir_pos N (by omega)
  -- the classes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKL : (K : ℝ) ≤ 14 * Real.log N := by
    rw [hK]
    refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
    norm_num
  obtain ⟨uu, huu⟩ : ∃ uu : Fin K × Fin K → ℝ, uu = fun e => scBf N / 4 * 2 ^ (e.2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨yl, hyl⟩ : ∃ yl : Fin K × Fin K → ℝ, yl = fun e => Rd * 2 ^ (e.1 : ℕ) := ⟨_, rfl⟩
  have huulo : ∀ e, scBf N / 4 ≤ uu e := fun e => by
    rw [huu]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have huu0 : ∀ e, 0 < uu e := fun e => lt_of_lt_of_le (by positivity) (huulo e)
  have hyllo : ∀ e, Rd ≤ yl e := fun e => by
    rw [hyl]
    exact le_mul_of_one_le_right hRd0.le (one_le_pow₀ (by norm_num))
  have hyl0 : ∀ e, 0 < yl e := fun e => hRd0.trans_le (hyllo e)
  have hcard : Fintype.card (Fin K × Fin K) = K * K := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hcardlog : ((Fintype.card (Fin K × Fin K) : ℕ) : ℝ) ≤ 196 * Real.log N ^ 2 := by
    rw [hcard, Nat.cast_mul]
    refine (mul_le_mul hKL hKL (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hcardN : ((Fintype.card (Fin K × Fin K) : ℕ) : ℝ) ≤ (N : ℝ) ^ 8 := by
    refine hcardlog.trans ?_
    have h1 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 (Real.log_le_self hN0.le) 2
    have h2 : (196 : ℝ) ≤ (N : ℝ) ^ 6 :=
      (show (196 : ℝ) ≤ 3 ^ 6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 6)
    rw [show (N : ℝ) ^ 8 = N ^ 6 * N ^ 2 by ring]
    exact mul_le_mul h2 h1 (sq_nonneg _) (pow_nonneg hN0.le _)
  obtain ⟨G1, hG1, hGp1⟩ := hbd F N L back (by omega) hS ⟨_, hL⟩ ha1 hab hL.suffix hL.stop
  obtain ⟨G2, hG2, hGp2⟩ := hfar F N L back (by omega) hS ⟨_, hL⟩ (Fin K × Fin K) hcardN hcardlog uu
    (fun e => 2 * yl e) huulo
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  refine ⟨G1 ∩ G2, tasm_sampleGood_inter (a + 1) hp1 _ _ _ hG1 hG2, fun Z hZ S₀ hpr _ => ?_⟩
  obtain ⟨O1, hO1, hc1⟩ := hGp1 Z hZ.1
  obtain ⟨O2, hO2, hc2⟩ := hGp2 Z hZ.2
  refine ⟨O1 ∪ O2, ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ hΛ₁ => ?_⟩
  · have hu : ((O1 ∪ O2).card : ℝ) ≤ (O1.card : ℝ) + (O2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hpw : ∀ k : ℕ, k ≤ mb + mr + 6 + m₀ → Real.log N ^ k ≤ logScale N ^ (mb + mr + 6 + m₀) := fun k hk =>
      (pow_le_pow_left₀ hlog0 hlogL k).trans (pow_le_pow_right₀ hL1 hk)
    have h1 := hO1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpw mb (by omega)) hCb.le) hp0)
    have h2 := hO2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpw mr (by omega)) hCr.le) hp0)
    have h4 : 0 ≤ K0 * logScale N ^ (mb + mr + 6 + m₀) * likelihoodScale N :=
      mul_nonneg (mul_nonneg hK00.le (pow_nonneg hL0 _)) hp0
    have e : (Cb + Cr + K0) * logScale N ^ (mb + mr + 6 + m₀) * likelihoodScale N =
        Cb * logScale N ^ (mb + mr + 6 + m₀) * likelihoodScale N +
          Cr * logScale N ^ (mb + mr + 6 + m₀) * likelihoodScale N +
          K0 * logScale N ^ (mb + mr + 6 + m₀) * likelihoodScale N := by ring
    linarith
  intro z hz
  change ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)),
      Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j ≤
    Λ₁ * ((N : ℝ) * scRho N * charge N)
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hz'I : z' ∈ Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz, hz'ρ⟩
  have hspeed : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hpr.speed i (hSS₀ hi)
  have hSO1 : ∀ i ∈ S, i ∉ O1 := fun i hi h => hSO i hi (Finset.mem_union_left _ h)
  have hSO2 : ∀ i ∈ S, i ∉ O2 := fun i hi h => hSO i hi (Finset.mem_union_right _ h)
  -- the two families
  obtain ⟨𝒯n, h𝒯n⟩ : ∃ 𝒯 : Fin K × Fin K → Finset (Fin 2 → Fin N), 𝒯 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧
      L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ min (2 * yl e) (scRf N) ∧
      yl e ≤ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := ⟨_, rfl⟩
  obtain ⟨𝒯f, h𝒯f⟩ : ∃ 𝒯 : Fin K × Fin K → Finset (Fin 2 → Fin N), 𝒯 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
      uu e / 2 ≤ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ∧ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ≤ 4 * uu e ∧
      scRf N ≤ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ 2 * yl e := ⟨_, rfl⟩
  have hmemn : ∀ e, ∀ τ ∈ 𝒯n e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧ uu e ≤ spd F L back Z (τ 0) (τ 1) ∧
      spd F L back Z (τ 0) (τ 1) ≤ 2 * uu e ∧
      L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ min (2 * yl e) (scRf N) ∧
      yl e ≤ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) := fun e τ hτ => by
    rw [h𝒯n] at hτ
    exact (Finset.mem_filter.1 hτ).2
  have hmemf : ∀ e, ∀ τ ∈ 𝒯f e, Function.Injective τ ∧ τ 0 ∈ S ∧ τ 1 ∈ S ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
      uu e / 2 ≤ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ∧ ‖(Z (τ 0)).2 - (Z (τ 1)).2‖ ≤ 4 * uu e ∧
      scRf N ≤ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ∧ L.I.pr F.E back (Z (τ 0)) (Z (τ 1)) ≤ 2 * yl e :=
    fun e τ hτ => by
      rw [h𝒯f] at hτ
      exact (Finset.mem_filter.1 hτ).2
  obtain ⟨W, hW⟩ : ∃ W : Fin K × Fin K → ℝ, W = fun e => 4 * charge N ^ 2 / (z' * yl e * uu e) := ⟨_, rfl⟩
  have hW0 : ∀ e, 0 ≤ W e := fun e => by
    have := hyl0 e
    have := huu0 e
    rw [hW]
    positivity
  -- the sum is split into the classes
  have hsum : ∑ i ∈ S, ∑ j ∈ S.erase i, (if scRdir N ≤ L.I.pr F.E back (Z i) (Z j) then
        Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j else 0) ≤
      ∑ e : (Fin K × Fin K) ⊕ (Fin K × Fin K), Sum.elim W W e * ((Sum.elim 𝒯n 𝒯f e).card : ℝ) := by
    have hsh : ∀ i j, Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j →
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j := fun i j =>
      (tut_shell_fine F N L back Z κ hκ0.le (ypos F L back Z) z z' hz0 (Icc L.I.b L.T') hzz hz'z i j).1
    refine stg_pair_sum S
      (fun i j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j) ∧
        Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j) _
      (Sum.elim 𝒯n 𝒯f) (Sum.elim W W) (fun e => by cases e <;> exact hW0 _)
      (fun i hi j hj hne hp => ?_) (fun i hi j hj hne hp => ?_)
    · obtain ⟨hp, hf0⟩ := hp
      have hf := hsh i j hf0
      have hij : i ≠ j := hf.1
      have hinj : Function.Injective (![i, j] : Fin 2 → Fin N) := by
        intro x y' hxy
        fin_cases x <;> fin_cases y' <;> first
          | rfl
          | exact absurd hxy hij
          | exact absurd hxy.symm hij
      obtain ⟨hsp1, hsp2, hsp3⟩ := stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3
      obtain ⟨hpr0, hprN⟩ := stg_pair_pr F L back Z P Bs T pad Cf cf κ z' _ hS hL hτpad hκ0.le hκρ hz'I hsm hlog i j
        (hspeed i hi) (hspeed j hj) hf h3
      have h6 : (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 6 := by
        rw [← Real.rpow_natCast (N : ℝ) 6]
        norm_num
      have hm1 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (6 : ℝ) = (N : ℝ) ^ 5 := by
        rw [← Real.rpow_add hN0, ← Real.rpow_natCast (N : ℝ) 5]
        norm_num
      have h16 : 16 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := by
        rw [show (N : ℝ) ^ 5 = N ^ 3 * N ^ 2 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (show (16 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
      -- the class of the relative speed
      have hlo : scBf N / 4 ≤ spd F L back Z i j := by linarith
      have hup : spd F L back Z i j ≤ scBf N / 4 * (N : ℝ) ^ (6 : ℝ) := by
        refine hsp2.trans ?_
        have h2 : Real.log N ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hlog0 (Real.log_le_self hN0.le) 2
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ scBf N := by
          have e : scBf N = (N : ℝ) ^ ((-90000 : ℝ) * eta) := by
            rw [scBf, stg_powScale_eq]
            norm_num
          rw [e]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (6 : ℝ))
        rw [hm1] at h5
        linarith
      obtain ⟨f, hfK, hf1, hf2⟩ := tasm_dyadic N h3 6 (scBf N / 4) (spd F L back Z i j) (by positivity) hlo hup
      rw [← hK] at hfK
      -- the class of the predictor distance
      have hRdN : (N : ℝ) ^ 3 ≤ Rd * (N : ℝ) ^ (6 : ℝ) := by
        have h4 : (N : ℝ) ^ (-1 : ℝ) ≤ Rd := by
          rw [hRd, stg_scRdir_eq N hN0]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hN0.le (6 : ℝ))
        rw [hm1] at h5
        exact (pow_le_pow_right₀ hN1 (by norm_num)).trans h5
      obtain ⟨g, hgK, hg1, hg2⟩ := tasm_dyadic N h3 6 Rd (L.I.pr F.E back (Z i) (Z j)) hRd0 (hRd ▸ hp)
        (hprN.trans hRdN)
      rw [← hK] at hgK
      obtain ⟨e, he⟩ : ∃ e : Fin K × Fin K, e = (⟨g, hgK⟩, ⟨f, hfK⟩) := ⟨_, rfl⟩
      have hue : uu e = scBf N / 4 * 2 ^ f := by rw [huu, he]
      have hye : yl e = Rd * 2 ^ g := by rw [hyl, he]
      have h1u : uu e ≤ spd F L back Z i j := hue ▸ hf1
      have h2u : spd F L back Z i j ≤ 2 * uu e := by
        rw [hue]
        exact hf2.trans (le_of_eq (by rw [pow_succ]; ring))
      have h1y : yl e ≤ L.I.pr F.E back (Z i) (Z j) := hye ▸ hg1
      have h2y : L.I.pr F.E back (Z i) (Z j) ≤ 2 * yl e := by
        rw [hye]
        exact hg2.trans (le_of_eq (by rw [pow_succ]; ring))
      obtain ⟨hv1, hv2⟩ := hsp3 _ (huulo e) h1u h2u
      have hweight : Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j ≤ W e := by
        have hb0 : 0 ≤ charge N / (L.I.pr F.E back (Z i) (Z j) * L.I.pu F.E back (Z i) (Z j)) :=
          div_nonneg hq0.le (mul_nonneg hpr0.le ((norm_nonneg _).trans (le_max_left _ _)))
        rw [hW]
        refine mkp_weight (charge N) z z' (L.I.pr F.E back (Z i) (Z j)) (L.I.pu F.E back (Z i) (Z j))
          ‖(Z i).2 - (Z j).2‖ (uu e) (yl e) _ _ hq0.le hz0 hz'z hz'0 (hyl0 e) (huu0 e) h1y hv1
          (le_max_left _ _) ?_ ?_ ?_
        · unfold Uw
          rw [ite_eq_left hf0]
        · unfold bn
          split_ifs
          exacts [hb0, le_rfl]
        · unfold bn
          split_ifs
          exacts [le_rfl, hb0]
      rcases le_total (L.I.pr F.E back (Z i) (Z j)) (scRf N) with hR' | hR'
      · refine ⟨Sum.inl e, ?_, by rw [ite_eq_left hp]; exact hweight⟩
        rw [Sum.elim_inl, h𝒯n]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hi, hj, h1u, h2u, le_min h2y hR', h1y, hf⟩
      · refine ⟨Sum.inr e, ?_, by rw [ite_eq_left hp]; exact hweight⟩
        rw [Sum.elim_inr, h𝒯f]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hinj, hi, hj, hf, hv1, hv2, hR', h2y⟩
    · split_ifs with h
      · unfold Uw
        rw [ite_eq_right (fun hf => hp ⟨h, hf⟩), zero_mul]
      · rfl
  -- each class
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  have hdle : ((2 * d : ℕ) : ℝ) ≤ 2 * (C₀ + 1) * logScale N ^ m₀ := by
    have h3'' := (Nat.ceil_lt_add_one (mul_nonneg hC₀.le (pow_nonneg hL0 m₀))).le
    have h4'' : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
    have : (d : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by rw [hd]; linarith
    push_cast
    linarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = 8 * (Cb + Cr) * scRho N * (16 * logScale N ^ 4) *
      (2 * (C₀ + 1) * logScale N ^ m₀) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ scRho N := Real.rpow_nonneg hN0.le _
  have hV0 : 0 ≤ V := by
    rw [hV]
    have := pow_nonneg hL0 m₀
    positivity
  have hdeg : ∀ 𝒮 : Finset (Fin 2 → Fin N), (∀ τ ∈ 𝒮, τ 0 ∈ S ∧ τ 1 ∈ S ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1)) →
      ∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 2 * d := fun 𝒮 h𝒮 v => hd ▸
    stg_pair_degree F L back Z P Bs T pad Cf cf κ z' _ C₀ m₀ hS hL hκ0.le hκρ hz'ρ S S' hSS hCo 𝒮 h𝒮 v
  have huL : ∀ e, ∀ i ∈ S, ∀ j ∈ S, Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j →
      (uu e ≤ spd F L back Z i j ∨ uu e / 2 ≤ ‖(Z i).2 - (Z j).2‖) → uu e ≤ 4 * logScale N ^ 2 := by
    intro e i hi j hj hf h
    have hlogS : Real.log N ^ 2 ≤ logScale N ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
    rcases h with h | h
    · exact h.trans ((stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS hτpad hsm hlog _ _ i j
        (hspeed i hi) (hspeed j hj) hf h3).2.1.trans (by linarith))
    · have := (norm_sub_le (Z i).2 (Z j).2).trans (add_le_add (hspeed i hi) (hspeed j hj))
      linarith
  have harith : ∀ (e) (C c : ℝ), 0 ≤ C → C ≤ Cb + Cr → uu e ≤ 4 * logScale N ^ 2 →
      c ≤ C * (N : ℝ) ^ 2 * (2 * yl e) * z' ^ 2 * uu e ^ 3 * ((2 * d : ℕ) : ℝ) → W e * c ≤ V := by
    intro e C c hC0 hC hu4 hc
    refine (mkp_class_arith C (charge N) N z' (yl e) (uu e) _ (W e) c hqN hz'0 (hyl0 e) (huu0 e)
      (by rw [hW]) hc).trans ?_
    rw [hV]
    have hu2 : uu e ^ 2 ≤ 16 * logScale N ^ 4 :=
      (pow_le_pow_left₀ (huu0 e).le hu4 2).trans (le_of_eq (by ring))
    have h1 : 8 * C * z' ≤ 8 * (Cb + Cr) * scRho N :=
      mul_le_mul (by linarith) hz'ρ hz'0.le (by positivity)
    exact mul_le_mul (mul_le_mul h1 hu2 (sq_nonneg _) (by positivity)) hdle (Nat.cast_nonneg _)
      (by positivity)
  have hclass : ∀ e ∈ (Finset.univ : Finset ((Fin K × Fin K) ⊕ (Fin K × Fin K))),
      Sum.elim W W e * ((Sum.elim 𝒯n 𝒯f e).card : ℝ) ≤ V := by
    rintro (e | e) _
    · rw [Sum.elim_inl, Sum.elim_inl]
      rcases Finset.eq_empty_or_nonempty (𝒯n e) with h | ⟨τ₀, hτ₀⟩
      · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact hV0
      obtain ⟨-, h00, h01, hu1, -, hr2, hr1, hf0⟩ := hmemn e τ₀ hτ₀
      have hu4 := huL e _ h00 _ h01 hf0 (Or.inl hu1)
      have hu4' : uu e ≤ 4 * Real.log N ^ 2 := hu1.trans (stg_pair_speed F L back Z P Bs T pad Cf cf κ z' hS
        hτpad hsm hlog _ _ _ _ (hspeed _ h00) (hspeed _ h01) hf0 h3).2.1
      have hyI : min (2 * yl e) (scRf N) ∈ Icc (scRdir N) (scRf N) := by
        refine ⟨?_, min_le_right _ _⟩
        rw [← hRd]
        exact (hyllo e).trans (hr1.trans hr2)
      have hc := hc1 _ hyI (uu e) ⟨huulo e, hu4'⟩ z' hz'I (𝒯n e) (fun τ hτ => by
          obtain ⟨hinj, h0, h1, h2, h4, h5, -, h6⟩ := hmemn e τ hτ
          refine ⟨hinj, fun i => ?_, h2, h4, h5, h6⟩
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · exact hSO1 _ h0
          · exact hSO1 _ h1)
        ⟨_, S', hCo, fun τ hτ i => by
          obtain ⟨-, h0, h1, -⟩ := hmemn e τ hτ
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · exact hSS h0
          · exact hSS h1⟩
        (2 * d) (hdeg _ (fun τ hτ => by
          obtain ⟨-, h0, h1, -, -, -, -, h6⟩ := hmemn e τ hτ
          exact ⟨h0, h1, h6⟩))
      refine harith e Cb _ hCb.le (by linarith) hu4 (hc.trans ?_)
      have hY0 : 0 ≤ min (2 * yl e) (scRf N) := le_min (by linarith [hyl0 e]) hR.le
      have hm : min (min (2 * yl e) (scRf N)) z' ≤ z' := min_le_right _ _
      have hu0 := huu0 e
      have h1 : Cb * (N : ℝ) ^ 2 * min (2 * yl e) (scRf N) * z' * min (min (2 * yl e) (scRf N)) z' ≤
          Cb * (N : ℝ) ^ 2 * (2 * yl e) * z' * z' := by
        have hy2 : 0 ≤ 2 * yl e := by linarith [hyl0 e]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)) hz'0.le) hm (le_min hY0 hz'0.le) (by positivity)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0.le 3))
        (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    · rw [Sum.elim_inr, Sum.elim_inr]
      rcases Finset.eq_empty_or_nonempty (𝒯f e) with h | ⟨τ₀, hτ₀⟩
      · rw [h, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact hV0
      obtain ⟨-, h00, h01, hf0, hv1, -, hr1, hr2⟩ := hmemf e τ₀ hτ₀
      have hu4 := huL e _ h00 _ h01 hf0 (Or.inr hv1)
      have hc := hc2 e z' hz' hz'ρ (𝒯f e) (fun τ hτ => by
          obtain ⟨-, h0, h1, -⟩ := hmemf e τ hτ
          exact Fin.forall_fin_two.2 ⟨hSO2 _ h0, hSO2 _ h1⟩)
        (fun τ hτ => by
          obtain ⟨hinj, -, -, h6⟩ := hmemf e τ hτ
          exact ⟨hinj, h6⟩)
        (2 * d) (hdeg _ (fun τ hτ => by
          obtain ⟨-, h0, h1, h6, -⟩ := hmemf e τ hτ
          exact ⟨h0, h1, h6⟩))
      rw [max_eq_left (hr1.trans hr2)] at hc
      exact harith e Cr _ hCr.le (by linarith) hu4 hc
  -- the total
  have htot := hsum.trans (Finset.sum_le_sum hclass)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul] at htot
  refine le_trans (le_of_eq ?_) (htot.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have e0 : (N : ℝ) * scRho N * charge N = scRho N := by
    linear_combination scRho N * hqN
  rw [e0]
  have hkk : ((Fintype.card (Fin K × Fin K) + Fintype.card (Fin K × Fin K) : ℕ) : ℝ) ≤
      2 * (196 * logScale N ^ 2) := by
    have h1 : Real.log N ^ 2 ≤ logScale N ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
    rw [Nat.cast_add]
    linarith
  refine (mul_le_mul_of_nonneg_right hkk hV0).trans ?_
  have e1 : 2 * (196 * logScale N ^ 2) * V = K0 * logScale N ^ (6 + m₀) * scRho N := by
    rw [hV, hK0, pow_add]
    ring
  rw [e1]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hΛ₁) hρ0
  exact mul_le_mul (by linarith) (pow_le_pow_right₀ hL1 (by omega)) (pow_nonneg hL0 _) (by positivity)

end ChaosF.Proofs
