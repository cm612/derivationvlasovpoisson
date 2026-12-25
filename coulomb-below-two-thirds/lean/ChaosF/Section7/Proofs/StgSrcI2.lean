module

public import ChaosF.Section7.Proofs.StgSrcD
public import ChaosF.Section7.Proofs.StgSrcE
public import ChaosF.Section7.Proofs.MktDeg
public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section7.Proofs.MktFourB
public import ChaosF.Section7.Proofs.MktFourC
public import ChaosF.Section7.Proofs.StgBudget

/-! # Source clause, part I2: classes of a near pair (prefix `sts_`)

Definitions of the classes (`StsCls`, `sts_r`, `sts_U`, `sts_Y`, `sts_ok`, `sts_s`, `sts_src`), a copy of
`mkt_near_cover` that also exports the lower bounds `pr ≤ ε 2^a`, `pu ≤ (ε/h) 2^b` (`sts_near_cover`), the bounds
`dPlus h ≤ h`, `pu ≤ 3 L²` and the class of a near pair (`sts_class`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical Finset

/-- Number of dyadic levels: `K ≥ K'` for the level `K'` of `mkt_K_choice` (which has `K' ≤ 5 log N + 1`). -/
noncomputable def sts_K (N : ℕ) : ℕ := ⌈5 * Real.log N⌉₊ + 1

/-- The class index `(a, b)` with `a, b ≤ K`. -/
abbrev StsCls (N : ℕ) : Type := Fin (sts_K N + 1) × Fin (sts_K N + 1)

/-- Tube radius of class `e`: `r = 2 ε 2^a`. -/
noncomputable def sts_r (F : Pred) (N : ℕ) (e : StsCls N) : ℝ := 2 * (F.E.ε N * 2 ^ (e.1 : ℕ))

/-- Speed of class `e`: `U = 4 (ε/h) 2^b`. -/
noncomputable def sts_U (F : Pred) (N : ℕ) (h : ℝ) (e : StsCls N) : ℝ := 4 * (F.E.ε N / h * 2 ^ (e.2 : ℕ))

/-- Visit scale of class `e`: `Y = 32 Λ τ q / (r U)`. -/
noncomputable def sts_Y (F : Pred) (N : ℕ) (h Λ : ℝ) (e : StsCls N) : ℝ :=
  32 * Λ * scTau N * charge N / (sts_r F N e * sts_U F N h e)

/-- A class is admissible for `sts_four_class`: `R ≤ Y ≤ τ` and `r ≤ (t₂ - t₁) U` with `t₂ - t₁ = h`. -/
def sts_ok (F : Pred) (N : ℕ) (h Λ : ℝ) (e : StsCls N) : Prop :=
  scRf N ≤ sts_Y F N h Λ e ∧ sts_Y F N h Λ e ≤ scTau N ∧ sts_r F N e ≤ h * sts_U F N h e

/-- Common window start of all classes: `[s, s + h] ⊆ [α, α + τ]` contains the step `[a, b]`. -/
noncomputable def sts_s {N : ℕ} (F : Pred) (L : Restart N) : ℝ := min L.I.a (F.α + scTau N - L.I.h)

/-- The source predicate of `stg_source` on the pair `(i, j)`, with `Λ` the threshold of `y₁`. -/
def sts_src {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (Λ : ℝ) (S₀ S : Finset (Fin N))
    (i j : Fin N) : Prop :=
  ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧ Ne F L back Z S₀ k l ∧
    scRf N ≤ Λ * scTau N * L.I.pb F.E back (Z k) (Z l) ∧
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ Λ * scTau N * L.I.pb F.E back (Z k) (Z l)


theorem sts_near_cover {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (L : Restart N) (back : Bool)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (L2 dp : ℝ) (K : ℕ) (w w' : Phase)
    (hε : 0 < F.E.ε N)
    (hab : L.I.a ≤ L.I.b) (hlen : L.I.b - L.I.a ≤ L.I.h) (hh : 0 < L.I.h) (hh1 : L.I.h ≤ 1)
    (hα : F.α ≤ L.I.a) (hbτ : L.I.b ≤ F.α + scTau N) (hhτ : L.I.h ≤ scTau N)
    (hτ0 : 0 ≤ scTau N) (hτpad : scTau N ≤ pad / 2) (hCτ : Cf * scTau N ≤ 1 / 4)
    (hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2)
    (hv1 : ‖w.2‖ ≤ L2) (hv2 : ‖w'.2‖ ≤ L2) (hL2 : 0 ≤ L2)
    (hnear : L.I.pr F.E back w w' ≤ dp)
    (hK : 4 * L2 + 2 * dp ≤ F.E.ε N * 2 ^ K)
    (s : ℝ) (hs1 : F.α ≤ s) (hs2 : s ≤ L.I.a) (hs3 : L.I.b ≤ s + L.I.h) (hs4 : s + L.I.h ≤ F.α + scTau N) :
    ∃ a b : ℕ, a ≤ K ∧ b ≤ K ∧ ∃ t₀ ∈ Icc s (s + L.I.h),
      ‖(F.E.φ t₀ (L.I.from' back) w).1 - (F.E.φ t₀ (L.I.from' back) w').1‖ ≤ 2 * (F.E.ε N * 2 ^ a) ∧
      ‖(F.E.φ t₀ (L.I.from' back) w).2 - (F.E.φ t₀ (L.I.from' back) w').2‖ ≤ 4 * (F.E.ε N / L.I.h * 2 ^ b) ∧
      charge N / (L.I.pr F.E back w w' * L.I.pu F.E back w w') ≤
        4 * charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b)) ∧
        F.E.ε N * 2 ^ a ≤ 2 * (F.E.ε N * 2 ^ b) ∧ F.E.ε N * 2 ^ a ≤ 2 * dp ∧
      L.I.pr F.E back w w' ≤ F.E.ε N * 2 ^ a ∧ L.I.pu F.E back w w' ≤ F.E.ε N / L.I.h * 2 ^ b ∧
      F.E.ε N * 2 ^ a ≤ 2 * L.I.h * (F.E.ε N / L.I.h * 2 ^ b) := by
  obtain ⟨hp1, hp2, t₀, ht₀, hx⟩ := mkt_pr_facts L.I F.E back w w' hab hε hh
  have hpr0 : 0 ≤ L.I.pr F.E back w w' := (hε.le).trans hp1
  have hq : 0 ≤ charge N := by
    rw [show charge N = (N : ℝ)⁻¹ from rfl]; positivity
  have hdp0 : 0 ≤ dp := hε.le.trans (hp1.trans hnear)
  have hpu_le : L.I.pu F.E back w w' ≤ 2 * L2 + dp / L.I.h := by
    unfold Step.pu
    have h2 : 0 ≤ dp / L.I.h := div_nonneg hdp0 hh.le
    apply max_le
    · have := norm_sub_le w.2 w'.2
      linarith
    · have : L.I.pr F.E back w w' / L.I.h ≤ dp / L.I.h := div_le_div_of_nonneg_right hnear hh.le
      linarith
  have hpu_ge : ‖w.2 - w'.2‖ ≤ L.I.pu F.E back w w' := by
    unfold Step.pu; exact le_max_left _ _
  have hK1 : 2 * dp ≤ F.E.ε N * 2 ^ K := by linarith
  have hK2 : 2 * (2 * L2 + dp / L.I.h) * L.I.h ≤ F.E.ε N * 2 ^ K := by
    have e : 2 * (2 * L2 + dp / L.I.h) * L.I.h = 4 * L2 * L.I.h + 2 * dp := by
      have := div_mul_cancel₀ dp hh.ne'
      linear_combination 2 * this
    have h4 : 4 * L2 * L.I.h ≤ 4 * L2 := by nlinarith
    rw [e]; linarith
  obtain ⟨a, b, haK, hbK, g1, g2, g3, g4, g5, g6, g7⟩ :=
    mkt_dyadic_arith (F.E.ε N) L.I.h (L.I.pr F.E back w w') (L.I.pu F.E back w w') dp (2 * L2 + dp / L.I.h)
      (charge N) K hε hh hq hp1 hp2 hnear hpu_le hK1 hK2
  have hpu0 : 0 ≤ L.I.pu F.E back w w' := by nlinarith
  have hub0 : 0 ≤ F.E.ε N / L.I.h * 2 ^ b := by positivity
  have ht₀' : t₀ ∈ Icc F.α (F.α + scTau N) := ⟨hα.trans ht₀.1, ht₀.2.trans hbτ⟩
  have hrel := tasm_rel_vel (L.I.from' back) P Bs T pad Cf cf hS w w' t₀ (2 * L.I.pr F.E back w w') ht₀'
    hτpad hτ0 hCτ2 hx
  have hA : Cf * scTau N * (2 * L.I.pr F.E back w w') ≤ (1 / 4) * (2 * L.I.pr F.E back w w') :=
    mul_le_mul_of_nonneg_right hCτ (by linarith)
  have hB : L.I.h * L.I.pu F.E back w w' ≤ L.I.pu F.E back w w' := mul_le_of_le_one_left hpu0 hh1
  have hC : Cf * scTau N * (2 * L.I.pr F.E back w w') ≤ L.I.pu F.E back w w' / 2 := by
    linarith
  have hx' : ‖(F.E.φ t₀ (L.I.from' back) w).1 - (F.E.φ t₀ (L.I.from' back) w').1‖ ≤
      2 * L.I.pr F.E back w w' := hx
  have hvel : ‖(F.E.φ t₀ (L.I.from' back) w).2 - (F.E.φ t₀ (L.I.from' back) w').2‖ ≤
      4 * (F.E.ε N / L.I.h * 2 ^ b) := by
    linarith
  have hord : F.E.ε N * 2 ^ a ≤ 2 * (F.E.ε N * 2 ^ b) := by
    have e1 : L.I.h * (F.E.ε N / L.I.h * 2 ^ b) = F.E.ε N * 2 ^ b := by field_simp
    have e2 := mul_le_mul_of_nonneg_left g3 hh.le
    linarith [g2, hp2, e1, e2]
  refine ⟨a, b, haK, hbK, t₀, ⟨hs2.trans ht₀.1, ht₀.2.trans hs3⟩, ?_, hvel, ?_, hord, g5, g1, g3, g6⟩
  · linarith
  · exact g7



/-- `dPlus h ≤ h` for `h ≥ scH N` (`N ≥ 2`). -/
theorem sts_dplus_le (N : ℕ) (hN : 2 ≤ N) (h : ℝ) (hh : scH N ≤ h) : dPlus h N ≤ h := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hHpos : 0 < scH N := by rw [stg_scH_eq]; positivity
  have hh0 : 0 < h := lt_of_lt_of_le hHpos hh
  unfold dPlus
  have h1 : ((N : ℝ) * h) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) * scH N) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hN0 hHpos) (mul_le_mul_of_nonneg_left hh hN0.le) (by norm_num)
  have h2 : ((N : ℝ) * scH N) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ ((1 + (-260880 : ℝ) * eta) * (-(1 / 2 : ℝ))) := by
    rw [stg_scH_eq, show (N : ℝ) * (N : ℝ) ^ ((-260880 : ℝ) * eta) = (N : ℝ) ^ (1 + (-260880 : ℝ) * eta) by
      rw [Real.rpow_add hN0, Real.rpow_one], ← Real.rpow_mul hN0.le]
  have h3 : (N : ℝ) ^ ((1 + (-260880 : ℝ) * eta) * (-(1 / 2 : ℝ))) ≤ (N : ℝ) ^ ((-260880 : ℝ) * eta) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by simp only [eta]; norm_num)
  calc ((N : ℝ) * h) ^ (-(1 / 2 : ℝ)) ≤ ((N : ℝ) * scH N) ^ (-(1 / 2 : ℝ)) := h1
    _ = (N : ℝ) ^ ((1 + (-260880 : ℝ) * eta) * (-(1 / 2 : ℝ))) := h2
    _ ≤ (N : ℝ) ^ ((-260880 : ℝ) * eta) := h3
    _ = scH N := (stg_scH_eq N).symm
    _ ≤ h := hh

/-- The speed `pu` of a near pair with `pr ≤ h` and speeds `≤ L²` is at most `3 L²`. -/
theorem sts_pu_le {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (z z' : Phase)
    (hpd : L.I.pr F.E back z z' ≤ L.I.h) (hh : 0 < L.I.h) (hL1 : 1 ≤ logScale N)
    (hv : ‖z.2‖ ≤ logScale N ^ 2) (hv' : ‖z'.2‖ ≤ logScale N ^ 2) : L.I.pu F.E back z z' ≤ 3 * logScale N ^ 2 := by
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  unfold Step.pu
  apply max_le
  · have := norm_sub_le z.2 z'.2
    nlinarith
  · have : L.I.pr F.E back z z' / L.I.h ≤ 1 := (div_le_one hh).2 hpd
    nlinarith

set_option maxHeartbeats 800000 in
/-- **Class of a near pair.** For a near pair `(k,l)` of the prices, there is a class `e` with the visit bound
`Λ τ pb ≤ Y e`, the upper bound `Y e ≤ 8 Λ L τ sqrt(h/p)`, `r e ≤ h U e`, and the tube of radius `r e`, speed `U e`
on `[σ, σ+h]` (`σ = sts_s F L`). -/
theorem sts_class {N : ℕ} (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (Λ Λ₀ : ℝ) (S₀ : Finset (Fin N)) (k l : Fin N)
    (hS : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ₀) (hN : 200 ≤ N)
    (hpr : L.I.Prices F.E back Λ₀ S₀ Z) (hh0 : scH N ≤ L.I.h) (hh1 : L.I.h ≤ 1)
    (hΛ : 0 ≤ Λ) (hsc : scTau N ≤ pad / 2 ∧ Cf * scTau N ≤ 1 / 4 ∧ Cf * scTau N ^ 2 ≤ 1 / 2)
    (hk : Ne F L back Z S₀ k l) :
    ∃ e : StsCls N, Λ * scTau N * L.I.pb F.E back (Z k) (Z l) ≤ sts_Y F N L.I.h Λ e ∧
      sts_Y F N L.I.h Λ e ≤ 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) ∧
      sts_r F N e ≤ L.I.h * sts_U F N L.I.h e ∧
      ∃ t ∈ Icc (sts_s F L) (sts_s F L + L.I.h),
        ‖(F.E.φ t (L.I.from' back) (Z k)).1 - (F.E.φ t (L.I.from' back) (Z l)).1‖ ≤ sts_r F N e ∧
        ‖(F.E.φ t (L.I.from' back) (Z k)).2 - (F.E.φ t (L.I.from' back) (Z l)).2‖ ≤ sts_U F N L.I.h e := by
  obtain ⟨hk1, hk2, hkne, hnear⟩ := hk
  obtain ⟨hpad, hC1, hC2⟩ := hsc
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := stg_log_ge_one N (by omega)
  have hL0 : 0 ≤ logScale N := by linarith
  have hτ0 : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hsch1 : sch1 N ≤ scTau N := by
    unfold sch1 scTau powScale; apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num [eta]
  have hHτ : scH N ≤ scTau N := by
    unfold scH scTau powScale; apply Real.rpow_le_rpow_of_exponent_le hN1; norm_num [eta]
  have hh : 0 < L.I.h := lt_of_lt_of_le (by unfold scH powScale; positivity) hh0
  have hhτ : L.I.h ≤ scTau N := by
    rcases hL.level with ⟨hO, -⟩ | ⟨hO, -⟩
    · rw [hO]; exact hsch1
    · rw [hO]; exact hHτ
  have hα : F.α ≤ L.I.a := hL.start
  have hbτ : L.I.b ≤ F.α + scTau N := by
    have := hL.suffix; have := hL.stop; have := hS.ok.length; linarith
  have hab : L.I.a ≤ L.I.b := hL.order
  have hlen : L.I.b - L.I.a ≤ L.I.h := hL.len
  have hβ := hS.env.beta
  have hε_ge : 1 / (N : ℝ) ≤ F.E.ε N := by
    show 1 / (N : ℝ) ≤ coreRadius F.E.β N
    unfold coreRadius
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hN1; linarith [hβ.2]
  have hε1 : F.E.ε N ≤ 1 := by
    show coreRadius F.E.β N ≤ 1
    unfold coreRadius
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hβ.1])
  have hεpos : 0 < F.E.ε N := lt_of_lt_of_le (div_pos one_pos hN0) hε_ge
  have hdp0 : 0 ≤ dPlus L.I.h N := by
    unfold dPlus; exact Real.rpow_nonneg (mul_nonneg hN0.le hh.le) _
  have hdp_le_h : dPlus L.I.h N ≤ L.I.h := sts_dplus_le N (by omega) L.I.h hh0
  have hdp1 : dPlus L.I.h N ≤ 1 := hdp_le_h.trans hh1
  have hnearh : L.I.pr F.E back (Z k) (Z l) ≤ dPlus L.I.h N := hnear
  have hprh : L.I.pr F.E back (Z k) (Z l) ≤ L.I.h := hnearh.trans hdp_le_h
  have hL2 : logScale N ^ 2 ≤ 16 * N := by
    apply mkt_sq_le_sixteen N (by omega) (logScale N) hL0
    have hlg : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hlg, Real.log_mul (by norm_num) hN0.ne']
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
    linarith
  obtain ⟨K, hK, hKle⟩ := mkt_K_choice N hN (F.E.ε N) (dPlus L.I.h N) (logScale N ^ 2) hε_ge hε1 hdp0 hdp1
    (sq_nonneg _) hL2
  have hKs : K ≤ sts_K N := by
    have h1 : (K : ℝ) ≤ (⌈5 * Real.log N⌉₊ : ℝ) + 1 := by
      have := Nat.le_ceil (5 * Real.log N); linarith
    unfold sts_K; exact_mod_cast h1
  have hv1 : ‖(Z k).2‖ ≤ logScale N ^ 2 := hpr.speed k hk1
  have hv2 : ‖(Z l).2‖ ≤ logScale N ^ 2 := hpr.speed l hk2
  -- the dyadic class of the pair
  obtain ⟨a, b, haK, hbK, t₀, ht₀, hx, hv, hpb, hord, -, hg1, hg3, hg6⟩ :=
    sts_near_cover P Bs T pad Cf cf F L back hS (logScale N ^ 2) (dPlus L.I.h N) K (Z k) (Z l) hεpos hab hlen hh
      hh1 hα hbτ (by linarith) hτ0 hpad hC1 hC2 hv1 hv2 (sq_nonneg _) hnearh hK (sts_s F L)
      (le_min hα (by linarith)) (min_le_left _ _)
      (by
        rcases le_total L.I.a (F.α + scTau N - L.I.h) with h1 | h1
        · rw [show sts_s F L = L.I.a from min_eq_left h1]; linarith
        · rw [show sts_s F L = F.α + scTau N - L.I.h from min_eq_right h1]; linarith)
      (by have := min_le_right L.I.a (F.α + scTau N - L.I.h); unfold sts_s; linarith)
  have hKN : a ≤ sts_K N := haK.trans hKs
  have hKN' : b ≤ sts_K N := hbK.trans hKs
  have hpr_ge : F.E.ε N ≤ L.I.pr F.E back (Z k) (Z l) :=
    (mkt_pr_facts L.I F.E back (Z k) (Z l) hab hεpos hh).1
  have hpr_pos : 0 < L.I.pr F.E back (Z k) (Z l) := lt_of_lt_of_le hεpos hpr_ge
  have hpu_ge : L.I.pr F.E back (Z k) (Z l) / L.I.h ≤ L.I.pu F.E back (Z k) (Z l) := by
    unfold Step.pu; exact le_max_right _ _
  have hpu_pos : 0 < L.I.pu F.E back (Z k) (Z l) := lt_of_lt_of_le (div_pos hpr_pos hh) hpu_ge
  have hpu3 : L.I.pu F.E back (Z k) (Z l) ≤ 3 * logScale N ^ 2 :=
    sts_pu_le F L back (Z k) (Z l) hprh hh hL1 hv1 hv2
  have hp0 : 0 < likelihoodScale N := by rw [stg_p_eq]; positivity
  have hpb2 := hpr.max₁ k hk1 l hk2 hkne hnear
  have hq0 : 0 ≤ charge N := by rw [stg_charge_eq]; positivity
  have hpb0 : 0 ≤ L.I.pb F.E back (Z k) (Z l) := by
    unfold Step.pb; exact div_nonneg hq0 (mul_nonneg hpr_pos.le hpu_pos.le)
  have hεa : 0 < F.E.ε N * 2 ^ a := by positivity
  have hεb : 0 < F.E.ε N / L.I.h * 2 ^ b := by positivity
  have hXge : L.I.pr F.E back (Z k) (Z l) * L.I.pu F.E back (Z k) (Z l) ≤
      F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b) :=
    mul_le_mul hg1 hg3 hpu_pos.le hεa.le
  have hpb_def : L.I.pb F.E back (Z k) (Z l) =
      charge N / (L.I.pr F.E back (Z k) (Z l) * L.I.pu F.E back (Z k) (Z l)) := rfl
  have hX0 : 0 < F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b) := mul_pos hεa hεb
  have hs0 : 0 ≤ Real.sqrt (L.I.h / likelihoodScale N) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (L.I.h / likelihoodScale N) ^ 2 = L.I.h / likelihoodScale N :=
    Real.sq_sqrt (div_nonneg hh.le hp0.le)
  have hpb_sq : L.I.pb F.E back (Z k) (Z l) ^ 2 ≤ L.I.h / likelihoodScale N * L.I.pu F.E back (Z k) (Z l) :=
    (div_le_iff₀ hpu_pos).1 hpb2
  have hpb_le : L.I.pb F.E back (Z k) (Z l) ≤ 2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N) := by
    have h1 : L.I.h / likelihoodScale N * L.I.pu F.E back (Z k) (Z l) ≤
        L.I.h / likelihoodScale N * (3 * logScale N ^ 2) :=
      mul_le_mul_of_nonneg_left hpu3 (div_nonneg hh.le hp0.le)
    have h2 : (2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N)) ^ 2 =
        4 * logScale N ^ 2 * (L.I.h / likelihoodScale N) := by
      rw [mul_pow, mul_pow, hs2]; ring
    have h5 : 0 ≤ L.I.h / likelihoodScale N * logScale N ^ 2 :=
      mul_nonneg (div_nonneg hh.le hp0.le) (sq_nonneg _)
    have h3 : L.I.pb F.E back (Z k) (Z l) ^ 2 ≤ (2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N)) ^ 2 := by
      rw [h2]; nlinarith [h5, hpb_sq, h1]
    have h4 : 0 ≤ 2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N) :=
      mul_nonneg (mul_nonneg (by norm_num) hL0) hs0
    calc L.I.pb F.E back (Z k) (Z l) = Real.sqrt (L.I.pb F.E back (Z k) (Z l) ^ 2) :=
          (Real.sqrt_sq hpb0).symm
      _ ≤ Real.sqrt ((2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N)) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N) := Real.sqrt_sq h4
  obtain ⟨ea, hea⟩ : ∃ x : Fin (sts_K N + 1), (x : ℕ) = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨eb, heb⟩ : ∃ x : Fin (sts_K N + 1), (x : ℕ) = b := ⟨⟨b, by omega⟩, rfl⟩
  have hr_e : sts_r F N (ea, eb) = 2 * (F.E.ε N * 2 ^ a) := by
    unfold sts_r; dsimp only; rw [hea]
  have hU_e : sts_U F N L.I.h (ea, eb) = 4 * (F.E.ε N / L.I.h * 2 ^ b) := by
    unfold sts_U; dsimp only; rw [heb]
  have hYeq : sts_Y F N L.I.h Λ (ea, eb) =
      4 * Λ * scTau N * (charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b))) := by
    rw [sts_Y, hr_e, hU_e]
    field_simp
    ring
  refine ⟨(ea, eb), ?_, ?_, ?_, t₀, ht₀, ?_, ?_⟩
  · calc Λ * scTau N * L.I.pb F.E back (Z k) (Z l)
        ≤ Λ * scTau N * (4 * charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b))) :=
          mul_le_mul_of_nonneg_left (by rw [hpb_def]; exact hpb) (mul_nonneg hΛ hτ0)
      _ = 4 * Λ * scTau N * (charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b))) := by ring
      _ = _ := hYeq.symm
  · rw [hYeq]
    have hqX : charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b)) ≤ L.I.pb F.E back (Z k) (Z l) := by
      rw [hpb_def]; exact div_le_div_of_nonneg_left hq0 (mul_pos hpr_pos hpu_pos) hXge
    have hc0 : 0 ≤ 4 * Λ * scTau N := mul_nonneg (mul_nonneg (by norm_num) hΛ) hτ0
    calc 4 * Λ * scTau N * (charge N / (F.E.ε N * 2 ^ a * (F.E.ε N / L.I.h * 2 ^ b)))
        ≤ 4 * Λ * scTau N * L.I.pb F.E back (Z k) (Z l) := mul_le_mul_of_nonneg_left hqX hc0
      _ ≤ 4 * Λ * scTau N * (2 * logScale N * Real.sqrt (L.I.h / likelihoodScale N)) :=
          mul_le_mul_of_nonneg_left hpb_le hc0
      _ = 8 * Λ * logScale N * scTau N * Real.sqrt (L.I.h / likelihoodScale N) := by ring
  · rw [hr_e, hU_e]; linarith [hg6]
  · rw [hr_e]; exact hx
  · rw [hU_e]; exact hv

end ChaosF.Proofs
