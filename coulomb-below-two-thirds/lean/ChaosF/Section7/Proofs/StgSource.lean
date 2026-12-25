module

public import ChaosF.Section7.Proofs.StgClauses
public import ChaosF.Section7.Proofs.StgSrcF
public import ChaosF.Section7.Proofs.StgSrcG
public import ChaosF.Section7.Proofs.StgSrcH
public import ChaosF.Section7.Proofs.StgSrcI
public import ChaosF.Section7.Proofs.StgSrcJ
public import ChaosF.Section7.Proofs.StgSrcL
public import ChaosF.Section7.Proofs.StgSrcM
public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section7.Proofs.MktFourD
public import ChaosF.Section7.Proofs.StgSrcN

/-! # Source clause on one array: the assembly (V4, prefix `stg_source_arr`)

`sts_chain`: the deterministic chain on one configuration `Z` and one shell `z'`:
`sts_cover` (V2) gives the pairs, `sts_class_budget` (U5) and `sts_fam_D`/`sts_four_class` (V3/U2) bound each
class, `sts_arith` sums over the `≤ 49 L²` classes, and the budget `hB` (V1) closes.
`stg_source_arr` (V4) assembles the clause; `stg_source_arr` uses the tube clause at level `a + 2`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical Finset

/-- The predictor distance is positive for the levels of `ε`. -/
theorem sts_eps_pos (E : Env) (N : ℕ) (hN : 1 ≤ N) : 0 < E.ε N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 0 < coreRadius E.β N
  unfold coreRadius
  exact Real.rpow_pos_of_pos hN0 _

/-- The pair weight `pb` is nonnegative. -/
theorem sts_pb_nonneg {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) : 0 ≤ I.pb E back z z' := by
  unfold Step.pb Step.pr Step.pu
  refine div_nonneg (by unfold charge; positivity) (mul_nonneg ?_ (le_max_of_le_left (norm_nonneg _)))
  apply Real.sInf_nonneg
  rintro x ⟨u, -, rfl⟩
  have hε : 0 ≤ E.ε N := by
    change 0 ≤ coreRadius E.β N
    unfold coreRadius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact le_max_of_le_left hε

/-- Three distinct labels with the two witnesses give an injective quadruple. -/
theorem sts_inj {N : ℕ} (a b c d : Fin N) (h1 : a ≠ b) (h2 : c ≠ a) (h3 : c ≠ b) (h4 : d ≠ a) (h5 : d ≠ b)
    (h6 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

set_option maxHeartbeats 800000 in
/-- The deterministic chain on one configuration `Z` and one array (`sts_chain`, V4 of the brief). -/
theorem sts_chain {N : ℕ} (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ0 : 0 ≤ κ)
    (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Λ Λ₀ Λc Λ₁ C4 K1 CB cB : ℝ) (n mB : ℕ)
    (S₀ S S' : Finset (Fin N)) (h3 : 3 ≤ N)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ₀)
    (hpr : L.I.Prices F.E back Λ₀ S₀ Z) (hSS₀ : S ⊆ S₀) (hSS' : S ⊆ S')
    (hK1 : 1 ≤ K1) (hC4 : 0 ≤ C4) (hCB : 4000000 * C4 * K1 ^ 4 + 8 * K1 ≤ CB) (hmB : 4 * n + 12 ≤ mB)
    (hΛb : Λ ≤ K1 * logScale N ^ n) (hΛ0b : |Λ₀| ≤ K1 * logScale N ^ n)
    (hΛcb : Λc ≤ K1 * logScale N ^ n) (hΛc0 : 0 ≤ Λc)
    (hΛ₁b : Λ₁ ≤ K1 * logScale N ^ n) (hΛ₁0 : 0 ≤ Λ₁)
    (hsm : 8 * Λ * logScale N * Real.sqrt (L.I.h / likelihoodScale N) ≤ scTau N)
    (hκρ : κ * scRho N ≤ scRf N) (hτpad : scTau N ≤ pad / 2) (hCτ : Cf * scTau N ≤ 1 / 4)
    (hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2) (hN200 : 200 ≤ N)
    (hT : stg_tubes_weighted F L back Z (ypos F L back Z) κ Λ₁ S)
    (hCo : F.Coarse (L.I.from' back) Z 20 Λc S')
    (hfour : ∀ e : StsCls N, sts_ok F N L.I.h Λ e → ∀ z'' ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 4 → Fin N),
      (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z'' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
        sts_Q4 F N (L.I.from' back) (sts_s F L) (sts_s F L + L.I.h) (sts_r F N e) (sts_U F N L.I.h e)
          (sts_Y F N L.I.h Λ e) (fun k => Z (τ k))) →
      ∀ D : ℕ, (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℕ) ≤ D) →
        (𝒮.card : ℝ) ≤ C4 * logScale N ^ 8 * ((z'' / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
          (scTau N * sts_Y F N L.I.h Λ e ^ 2) * ((sts_s F L + L.I.h - sts_s F L) * sts_r F N e ^ 2 *
            (sts_U F N L.I.h e * min 1 (sts_U F N L.I.h e ^ 3))))) + C4 * likelihoodScale N * (D + 1))
    (hB : ∀ h z Y : ℝ, scH N ≤ h → (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ z → z ≤ scRho N → 0 ≤ Y →
      Y ≤ CB * logScale N ^ mB * scTau N * Real.sqrt (h / likelihoodScale N) →
      CB * logScale N ^ mB * ((N : ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
        likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) ≤
        (N : ℝ) ^ (-cB) * (likelihoodScale N * h)) :
    stg_source F L back Z (ypos F L back Z) κ Λ Λ₁ cB S₀ S := by
  intro z hz
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ logScale N := (tasm_logScale N h3).1
  have hL0 : 0 ≤ logScale N := by linarith
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N hN1).2
  have hp0 : 0 < likelihoodScale N := by linarith
  have hq0 : 0 ≤ charge N := by
    have : charge N = (N : ℝ)⁻¹ := rfl
    rw [this]; positivity
  obtain ⟨-, -, hτ1, -⟩ := sts_scale_order N hN1
  have hτ0 : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hεpos : 0 < F.E.ε N := sts_eps_pos F.E N hN1
  have hεlow := sts_eps_lower F.E N hN1 hS.env.beta
  have hhval : L.I.h = sch1 N ∨ L.I.h = scH N := by
    rcases hL.level with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  obtain ⟨hh0, -, hh1, hH0⟩ := sts_h_bounds N hN1 L.I.h hhval
  have hLn : 1 ≤ logScale N ^ n := one_le_pow₀ hL1
  obtain ⟨z', hz'S, hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N hN1 z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hz'mem : z' ∈ Icc (F.E.ε N) (scRho N) := ⟨hz.1.trans hzz, hz'ρ⟩
  have hαθ : F.α ≤ F.θ := hL.start.trans (hL.order.trans (hL.suffix.trans hL.stop))
  rcases lt_or_ge Λ 0 with hΛneg | hΛ0
  · -- negative threshold: no source pair
    have h0 : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧
        S7.Ne F L back Z S₀ k l ∧ scRf N ≤ Λ * scTau N * L.I.pb F.E back (Z k) (Z l) ∧
        ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ Λ * scTau N * L.I.pb F.E back (Z k) (Z l)),
        Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j hj
      exfalso
      rcases (mem_filter.1 hj).2 with ⟨k, -, -, -, l, -, -, -, hR, -⟩
      have hpb := sts_pb_nonneg L.I F.E back (Z k) (Z l)
      have hneg : Λ * scTau N * L.I.pb F.E back (Z k) (Z l) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hΛneg.le hτ0.le) hpb
      linarith
    rw [h0]
    unfold tiny
    exact mul_nonneg (Real.rpow_nonneg hN0.le _) (mul_nonneg hp0.le hH0.le)
  have hsmall : 8 * Λ * logScale N * Real.sqrt (L.I.h / likelihoodScale N) ≤ 1 := hsm.trans hτ1
  obtain ⟨Pairs, kk, ll, ce, hPairs, hsumUw, hwit⟩ := sts_cover P Bs T pad Cf cf F L back Z κ Λ Λ₀ S₀ S z z'
    hS hL hpr hh1 hh0 hΛ0 hsmall hN200 ⟨hτpad, hCτ, hCτ2⟩ hκ0 hSS₀ hz0 hzz hz'z
  have hLg0 : 0 < logScale N := by linarith
  have hlogL : Real.log N ≤ logScale N := (tasm_logScale N h3).2.1
  have hsqrt0 : 0 ≤ Real.sqrt (L.I.h / likelihoodScale N) := Real.sqrt_nonneg _
  obtain ⟨okFin, hokFin⟩ : ∃ O : Finset (StsCls N), O = univ.filter (fun e => sts_ok F N L.I.h Λ e ∧
      sts_Y F N L.I.h Λ e ≤ 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N)) := ⟨_, rfl⟩
  have hmaps : ∀ p ∈ Pairs, ce p ∈ okFin := by
    intro p hp
    obtain ⟨-, -, -, -, -, -, hok, hYle, -, -⟩ := hwit p hp
    rw [hokFin, mem_filter]
    exact ⟨mem_univ _, hok, hYle⟩
  have hPc : (Pairs.card : ℝ) = ∑ e ∈ okFin, ((Pairs.filter fun p => ce p = e).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  set W : ℝ := (N : ℝ) * scTau N ^ 4 * z' * L.I.h with hW
  set V : ℝ := likelihoodScale N * (charge N / z') with hV
  have hW0 : 0 ≤ W := by
    rw [hW]; exact mul_nonneg (mul_nonneg (mul_nonneg hN0.le (by positivity)) hz'0.le) hH0.le
  have hV0 : 0 ≤ V := by rw [hV]; exact mul_nonneg hp0.le (div_nonneg hq0 hz'0.le)
  set u : ℝ := K1 * logScale N ^ n with hu
  have hu1 : 1 ≤ u := one_le_mul_of_one_le_of_one_le hK1 hLn
  have hKD0 : 0 ≤ sts_KD Λc Λ₁ Λ₀ (logScale N) := by
    unfold sts_KD
    have h6 : 0 ≤ 6 * Λ₁ * logScale N ^ 2 + 1 := by
      have := mul_nonneg hΛ₁0 (sq_nonneg (logScale N)); nlinarith
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (by linarith))
      (mul_nonneg h6 (by linarith [abs_nonneg Λ₀])))
  obtain ⟨Bnd, hBnd⟩ : ∃ Bnd : ℝ, Bnd = C4 * (1024 * Λ ^ 2 * logScale N ^ 8 * W +
      (sts_KD Λc Λ₁ Λ₀ (logScale N) + 1) * (V + 256 * Λ ^ 2 * logScale N ^ 2 * W)) := ⟨_, rfl⟩
  have hclass : ∀ e ∈ okFin, (charge N / z') * ((Pairs.filter fun p => ce p = e).card : ℝ) ≤ Bnd := by
    intro e he
    rw [hokFin, mem_filter] at he
    obtain ⟨-, hok, hYle⟩ := he
    have hY1e := hok.1
    have hY2e := hok.2.1
    have hrpos : 0 < sts_r F N e := mul_pos two_pos (mul_pos hεpos (by positivity))
    have hupos : 0 < sts_U F N L.I.h e := mul_pos four_pos (mul_pos (div_pos hεpos hH0) (by positivity))
    have hY0 : 0 ≤ sts_Y F N L.I.h Λ e := by
      unfold sts_Y
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hτ0.le) hq0)
        (mul_pos hrpos hupos).le
    set Y : ℝ := sts_Y F N L.I.h Λ e with hYdef
    have hBe : ∀ p ∈ Pairs.filter (fun p => ce p = e), p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') p.1 p.2 ∧
        S7.Ne F L back Z S₀ (kk p) (ll p) ∧ kk p ≠ p.1 ∧ kk p ≠ p.2 ∧ ll p ≠ p.1 ∧ ll p ≠ p.2 ∧
        kk p ≠ ll p ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z p.1 (kk p) t).1‖ ≤ Y := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hp1, hpe⟩ := hp
      obtain ⟨a1, a2, a3, a4, -⟩ := (hPairs p).1 hp1
      obtain ⟨hNe, hk1, hk2, hl1, hl2, hkl, -, -, hrel, -⟩ := hwit p hp1
      rw [hpe] at hrel
      exact ⟨a1, a2, a3, a4, hNe, hk1, hk2, hl1, hl2, hkl, hrel⟩
    obtain ⟨D, hD, hDfam⟩ := sts_fam_D P Bs T pad Cf cf κ F L back Z S S₀ S' (Pairs.filter fun p => ce p = e)
      kk ll Λ₀ Λc Λ₁ Y z' hP hS hL hκ0 hκρ hz'0 hz'mem hpr hCo hΛc0 hΛ₁0 hT h3 hαθ hτpad hCτ hY1e hY2e
      hSS' hSS₀ hBe
    set 𝒮 : Finset (Fin 4 → Fin N) := (Pairs.filter fun p => ce p = e).image
      (fun p => ![p.1, p.2, kk p, ll p]) with h𝒮
    have hfam_ok : ∀ τ ∈ 𝒮, Function.Injective τ ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧
        sts_Q4 F N (L.I.from' back) (sts_s F L) (sts_s F L + L.I.h) (sts_r F N e) (sts_U F N L.I.h e)
          (sts_Y F N L.I.h Λ e) (fun k => Z (τ k)) := by
      intro τ hτ
      rw [h𝒮, Finset.mem_image] at hτ
      obtain ⟨p, hp, rfl⟩ := hτ
      rw [mem_filter] at hp
      obtain ⟨hp1, hpe⟩ := hp
      obtain ⟨a1, a2, a3, a4, -⟩ := (hPairs p).1 hp1
      obtain ⟨-, hk1, hk2, hl1, hl2, hkl, -, -, -, hQ4⟩ := hwit p hp1
      rw [hpe] at hQ4
      exact ⟨sts_inj p.1 p.2 (kk p) (ll p) a3 hk1 hk2 hl1 hl2 hkl, a4, hQ4⟩
    have hfourE := hfour e hok z' hz'S 𝒮 hfam_ok D hDfam
    have hsub : sts_s F L + L.I.h - sts_s F L = L.I.h := by ring
    rw [hsub] at hfourE
    have hcardE : ((Pairs.filter fun p => ce p = e).card : ℝ) = (𝒮.card : ℝ) := by
      rw [h𝒮, sts_block_card]
    have hYeq : Y = (32 * Λ / logScale N ^ 4) * logScale N ^ 4 * scTau N * charge N /
        (sts_r F N e * sts_U F N L.I.h e) := by
      have hL4 : logScale N ^ 4 ≠ 0 := by positivity
      rw [hYdef]
      unfold sts_Y
      field_simp
    have hbud := sts_class_budget N hN1 (C4) (32 * Λ / logScale N ^ 4) (sts_KD Λc Λ₁ Λ₀ (logScale N))
      z' z' (sts_r F N e) (sts_U F N L.I.h e) L.I.h Y (D : ℝ) hC4 hKD0 hz'0 le_rfl (by linarith)
      hrpos hupos hH0.le hYeq (Nat.cast_nonneg D) hD hRf
    have hrhs := sts_rhs_le C4 (logScale N) Λ (N : ℝ) (scTau N) z' L.I.h (likelihoodScale N) (charge N) Y
      (sts_KD Λc Λ₁ Λ₀ (logScale N)) hC4 hLg0 hΛ0 hz'0 hH0 hp0 (Nat.cast_nonneg N) hτ0.le hq0 hKD0 hY0 hYle
    have hfin_e := le_trans (mul_le_mul_of_nonneg_left hfourE (div_nonneg hq0 hz'0.le)) hbud
    rw [hBnd, hcardE]
    exact le_trans hfin_e hrhs
  have hsumcls : (charge N / z') * (Pairs.card : ℝ) ≤ (okFin.card : ℝ) * Bnd := by
    rw [hPc, Finset.mul_sum]
    calc ∑ e ∈ okFin, (charge N / z') * ((Pairs.filter fun p => ce p = e).card : ℝ)
        ≤ ∑ e ∈ okFin, Bnd := Finset.sum_le_sum hclass
      _ = (okFin.card : ℝ) * Bnd := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardOk : (okFin.card : ℝ) ≤ 64 * logScale N ^ 2 := by
    have h1 : okFin.card ≤ Fintype.card (StsCls N) := Finset.card_le_univ okFin
    have h2 : Fintype.card (StsCls N) = (sts_K N + 1) * (sts_K N + 1) := by
      simp [StsCls, Fintype.card_prod, Fintype.card_fin]
    have h3' : okFin.card ≤ (sts_K N + 1) * (sts_K N + 1) := h2 ▸ h1
    have h4 : ((okFin.card : ℕ) : ℝ) ≤ ((sts_K N : ℝ) + 1) * ((sts_K N : ℝ) + 1) := by
      have := (Nat.cast_le (α := ℝ)).2 h3'
      push_cast at this
      exact this
    have hK8 := sts_K_le_L N hN1 (logScale N) hlogL hL1
    have hK0 : (0 : ℝ) ≤ (sts_K N : ℝ) + 1 := by positivity
    nlinarith
  have hBnd0 : 0 ≤ Bnd := by
    rw [hBnd]
    exact mul_nonneg hC4 (add_nonneg (mul_nonneg (by positivity) hW0)
      (mul_nonneg (by linarith) (add_nonneg hV0 (mul_nonneg (by positivity) hW0))))
  have hcard_bnd : (okFin.card : ℝ) * Bnd ≤ 64 * logScale N ^ 2 * Bnd :=
    mul_le_mul_of_nonneg_right hcardOk hBnd0
  have hsum2 : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (sts_src F L back Z Λ S₀ S i),
      Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ≤ 128 * logScale N ^ 2 * Bnd := by
    linarith [hsumUw, hsumcls, hcard_bnd]
  have harith := sts_arith C4 u (logScale N) Λ Λc Λ₁ Λ₀ W V hC4 hu1 hL1 hΛ0 hΛb hΛc0 hΛcb hΛ₁0 hΛ₁b
    hΛ0b hW0 hV0
  have hBnd' : 128 * logScale N ^ 2 * Bnd ≤ 4000000 * C4 * u ^ 4 * logScale N ^ 12 * (W + V) := by
    rw [hBnd]; exact harith
  have hLm : logScale N ^ (4 * n + 12) ≤ logScale N ^ mB := pow_le_pow_right₀ hL1 hmB
  have hb0 : 0 ≤ 4000000 * C4 * K1 ^ 4 := mul_nonneg (mul_nonneg (by norm_num) hC4) (by positivity)
  have hc : 4000000 * C4 * K1 ^ 4 ≤ CB := by linarith [hCB, hK1]
  have hCBnn : 0 ≤ CB := le_trans hb0 hc
  have hWV : 0 ≤ W + V := add_nonneg hW0 hV0
  have hu4 : 4000000 * C4 * u ^ 4 * logScale N ^ 12 = (4000000 * C4 * K1 ^ 4) * logScale N ^ (4 * n + 12) := by
    rw [hu]; ring
  have hsumfin : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (sts_src F L back Z Λ S₀ S i),
      Uw F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j ≤ CB * logScale N ^ mB * (W + V) := by
    calc _ ≤ 128 * logScale N ^ 2 * Bnd := hsum2
      _ ≤ 4000000 * C4 * u ^ 4 * logScale N ^ 12 * (W + V) := hBnd'
      _ = (4000000 * C4 * K1 ^ 4) * logScale N ^ (4 * n + 12) * (W + V) := by rw [hu4]
      _ ≤ CB * logScale N ^ mB * (W + V) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc hLm (pow_nonneg hL0 _) hCBnn) hWV
  have h8K : 8 * K1 ≤ CB := by linarith [hCB, hb0]
  have h8 : 8 * Λ * logScale N ≤ CB * logScale N ^ mB := by
    have hLmB : 0 ≤ logScale N ^ mB := pow_nonneg hL0 _
    have hLn1 : logScale N ^ n * logScale N ≤ logScale N ^ mB := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc 8 * Λ * logScale N ≤ 8 * u * logScale N := mul_le_mul_of_nonneg_right (by linarith) hL0
      _ = 8 * K1 * (logScale N ^ n * logScale N) := by rw [hu]; ring
      _ ≤ 8 * K1 * logScale N ^ mB := mul_le_mul_of_nonneg_left hLn1 (by linarith)
      _ ≤ CB * logScale N ^ mB := mul_le_mul_of_nonneg_right h8K hLmB
  have hYnn : 0 ≤ 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ0) hL0) hτ0.le) hsqrt0
  have hYle2 : 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) ≤
      CB * logScale N ^ mB * scTau N * Real.sqrt (L.I.h / likelihoodScale N) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hτ0.le) hsqrt0
  have hBB := hB L.I.h z' (8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N)) hh0
    (hεlow.trans hz'mem.1) hz'mem.2 hYnn hYle2
  have hYt : 0 ≤ likelihoodScale N * ((N : ℝ) * scTau N ^ 2 *
      (8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N)) ^ 2 * z') :=
    mul_nonneg hp0.le (mul_nonneg (mul_nonneg (mul_nonneg hN0.le (sq_nonneg _)) (sq_nonneg _)) hz'0.le)
  unfold tiny
  refine le_trans (le_of_eq ?_) (le_trans hsumfin ?_)
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [Finset.mem_filter, sts_src]
  calc _ ≤ CB * logScale N ^ mB * ((N : ℝ) * scTau N ^ 4 * z' * L.I.h + likelihoodScale N * (charge N / z') +
          likelihoodScale N * ((N : ℝ) * scTau N ^ 2 *
            (8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N)) ^ 2 * z')) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCBnn (pow_nonneg hL0 _))
        rw [hW, hV]
        linarith [hYt]
    _ ≤ (N : ℝ) ^ (-cB) * (likelihoodScale N * L.I.h) := hBB

set_option maxHeartbeats 800000 in
/-- **V4, assembly** (`stg_source_arr`): the clause `source` on one array. The tube clause is assumed at every
level `a' > 0`; it is used at level `a + 2`, and the classes of `sts_four_class` at level `a + 2` as well. -/
theorem stg_source_arr (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hTubes : ∀ a' : ℝ, 0 < a' → OnArray P Bs T pad Cf cf a' fun F L back Z _ Λ₁ _ _ S =>
      stg_tubes_weighted F L back Z (ypos F L back Z) κ Λ₁ S) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => stg_source F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha _ fun Cl ml Ct mt C₀ m₀ hC₀ => ?_
  obtain ⟨CT, cT, hCT, hcT, mT, NT, hT⟩ := hTubes (a + 2) (by linarith) Cl ml Ct mt
  obtain ⟨C4, hC4, N4, h4⟩ := sts_four_class P hP Bs T pad Cf cf κ (a + 2) hκ0 (by linarith) 2
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 1 + |Cl| + |Ct| + |C₀| + CT := ⟨_, rfl⟩
  have hKCl : |Cl| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Ct, abs_nonneg C₀]
  have hKCt : |Ct| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg C₀]
  have hKC0 : |C₀| ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct]
  have hKCT : CT ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct, abs_nonneg C₀]
  have hK1 : 1 ≤ K1 := by rw [hK1def]; linarith [abs_nonneg Cl, abs_nonneg Ct, abs_nonneg C₀]
  have hK0 : 0 ≤ K1 := by linarith
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = ml + mt + m₀ + mT := ⟨_, rfl⟩
  obtain ⟨CB, hCBdef⟩ : ∃ CB : ℝ, CB = 4000000 * C4 * K1 ^ 4 + 8 * K1 := ⟨_, rfl⟩
  obtain ⟨mB, hmBdef⟩ : ∃ mB : ℕ, mB = 4 * n + 12 := ⟨_, rfl⟩
  obtain ⟨cB, hcB, NB, hB⟩ := sts_budget CB mB
  obtain ⟨NS, hNS⟩ := sts_small Ct mt
  obtain ⟨Npad, hpad⟩ := mkt_small P Bs T pad Cf cf
  obtain ⟨N₃, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  refine ⟨CT, cB, hCT, hcB, mT, NT + N4 + NB + NS + Npad + N₃ + 200, fun F N L back hN hS hL => ?_⟩
  have hNT : NT ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hNB : NB ≤ N := by omega
  have hNS' : NS ≤ N := by omega
  have hNp : Npad ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN200 : 200 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N hN1).2
  have hL1 : 1 ≤ logScale N := (tasm_logScale N (by omega)).1
  have hL0 : 0 ≤ logScale N := by linarith
  have hhval : L.I.h = sch1 N ∨ L.I.h = scH N := by
    rcases hL.level with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hhs : L.I.h ≤ sch1 N := by
    rcases hhval with h | h
    · rw [h]
    · rw [h]; exact (sts_scale_order N hN1).1
  obtain ⟨hh0', hhτ, -, hH0⟩ := sts_h_bounds N hN1 L.I.h hhval
  have hIa : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hL.order.trans hL.suffix).trans hL.stop⟩
  obtain ⟨G1, hG1, hT1⟩ := hT F N L back hNT hS hL
  have hcardι : (Fintype.card {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 := Fintype.card_subtype_le (sts_ok F N L.I.h (Ct * logScale N ^ mt))
    have h2 : Fintype.card (StsCls N) = (sts_K N + 1) * (sts_K N + 1) := by
      simp [StsCls, Fintype.card_prod, Fintype.card_fin]
    have h3 : ((Fintype.card {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} : ℕ) : ℝ) ≤
        ((sts_K N : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 (h1.trans h2.le)
      push_cast at this
      nlinarith [this]
    exact h3.trans (sts_K_sq N (by omega))
  have hyp : ∀ e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e},
      F.α ≤ (fun _ => sts_s F L) e ∧ (fun _ => sts_s F L) e ≤ (fun _ => sts_s F L + L.I.h) e ∧
      (fun _ => sts_s F L + L.I.h) e ≤ F.α + scTau N ∧
      0 < (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_r F N e.1) e ∧
      0 < (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_U F N L.I.h e.1) e ∧
      (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_r F N e.1) e ≤
        ((fun _ => sts_s F L + L.I.h) e - (fun _ => sts_s F L) e) *
          (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_U F N L.I.h e.1) e ∧
      scRf N ≤ (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) e ∧
      (fun e : {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) e ≤ scTau N := by
    rintro ⟨e, hok⟩
    obtain ⟨hY1, hY2, hr⟩ := hok
    have hpos_r : 0 < sts_r F N e := mul_pos two_pos (mul_pos (sts_eps_pos F.E N hN1) (by positivity))
    have hpos_U : 0 < sts_U F N L.I.h e :=
      mul_pos four_pos (mul_pos (div_pos (sts_eps_pos F.E N hN1) hH0) (by positivity))
    have hmin := min_le_right L.I.a (F.α + scTau N - L.I.h)
    have hmin2 := le_min hL.start (show F.α ≤ F.α + scTau N - L.I.h by linarith)
    refine ⟨hmin2, by unfold sts_s; linarith, by unfold sts_s; linarith, hpos_r, hpos_U, ?_, hY1, hY2⟩
    show sts_r F N e ≤ (sts_s F L + L.I.h - sts_s F L) * sts_U F N L.I.h e
    rw [show sts_s F L + L.I.h - sts_s F L = L.I.h by ring]
    exact hr
  obtain ⟨G4, hG4, hZ4⟩ := h4 F N L back (hN4) hS hIa hL.order hL.suffix hL.stop
    {e : StsCls N // sts_ok F N L.I.h (Ct * logScale N ^ mt) e} hcardι
    (fun _ => sts_s F L) (fun _ => sts_s F L + L.I.h) (fun e => sts_r F N e.1) (fun e => sts_U F N L.I.h e.1)
    (fun e => sts_Y F N L.I.h (Ct * logScale N ^ mt) e.1) hyp
  obtain ⟨hτpad', -, -, hCτ', hCτ2', -, -, -⟩ := hpad F N (L.I.from' back) hNp hS
  have hκρ' : κ * scRho N ≤ scRf N := hκρ N hN3
  have hsmN : 8 * (Ct * logScale N ^ mt) * logScale N * Real.sqrt (L.I.h / likelihoodScale N) ≤ scTau N :=
    hNS N L.I.h hNS' hH0.le hhs
  have hΛb : Ct * logScale N ^ mt ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le Ct K1 (logScale N) mt n hKCt hL1 (by omega) hK0)
  have hΛ0b : |Cl * logScale N ^ ml| ≤ K1 * logScale N ^ n :=
    sts_pow_le Cl K1 (logScale N) ml n hKCl hL1 (by omega) hK0
  have hΛcb : C₀ * logScale N ^ m₀ ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le C₀ K1 (logScale N) m₀ n hKC0 hL1 (by omega) hK0)
  have hΛc0 : 0 ≤ C₀ * logScale N ^ m₀ := mul_nonneg hC₀.le (pow_nonneg hL0 _)
  have hΛ₁b : CT * logScale N ^ mT ≤ K1 * logScale N ^ n :=
    le_trans (le_abs_self _) (sts_pow_le CT K1 (logScale N) mT n (by rw [abs_of_pos hCT]; exact hKCT) hL1
      (by omega) hK0)
  have hΛ₁0 : 0 ≤ CT * logScale N ^ mT := mul_nonneg hCT.le (pow_nonneg hL0 _)
  refine ⟨G1 ∩ G4, tasm_sampleGood_inter (a + 1) hp1 _ G1 G4
    (by rw [show a + 1 + 1 = a + 2 by ring]; exact hG1) (by rw [show a + 1 + 1 = a + 2 by ring]; exact hG4), ?_⟩
  intro Z hZ S₀ hPr hbk
  obtain ⟨O, hOc, hOS⟩ := hT1 Z hZ.1 S₀ hPr hbk
  refine ⟨O, hOc, fun S S' hSS₀ hSO hSS' hCo => ?_⟩
  intro Λ₁ _hΛ₁
  have hsub : S ⊆ S₀ \ O := fun x hx => Finset.mem_sdiff.2 ⟨hSS₀ hx, hSO x hx⟩
  have hTS := hOS S hsub
  exact sts_chain P hP Bs T pad Cf cf κ hκ0.le F L back Z (Ct * logScale N ^ mt) (Cl * logScale N ^ ml)
    (C₀ * logScale N ^ m₀) (CT * logScale N ^ mT) C4 K1 CB cB n mB S₀ S S' (by omega) hS hL hPr hSS₀ hSS'
    hK1 hC4.le (le_of_eq hCBdef.symm) (le_of_eq hmBdef.symm) hΛb hΛ0b hΛcb hΛc0 hΛ₁b hΛ₁0 hsmN hκρ'
    hτpad' hCτ' hCτ2' hN200 hTS hCo
    (fun e hok z'' hz'' 𝒮 h𝒮 D hD => hZ4 Z hZ.2 ⟨e, hok⟩ z'' hz'' 𝒮 h𝒮 D hD)
    (fun h z Y => hB N h z Y hNB)

end ChaosF.Proofs
