module

public import RieszChaos.ProofsB.SoftReverse.RvsAsmHp
public import RieszChaos.ProofsB.SoftReverse.RvsAsmNum
public import RieszChaos.ProofsB.SoftReverse.RvsSamM1
public import RieszChaos.ProofsB.SoftReverse.RvsSamM2b
public import RieszChaos.ProofsB.SoftReverse.RvsSamM3
public import RieszChaos.ProofsB.SoftReverse.RvsLindWire
public import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB


/-- Monotonicity of the radius `√(C log N)` in the constant. -/
lemma rvsAsm_sqrt_mono {C C' ℓ : ℝ} (hC : C ≤ C') (hℓ : 0 ≤ ℓ) (hC0 : 0 ≤ C) :
    √(C * ℓ) ≤ √(C' * ℓ) :=
  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hC hℓ)

/-- Level data for the operator `h_p` at one index: the symmetric `h_p` of (A) with the
radius `√((4C₁+1) log N)` and the off-diagonal bound `C₂ N^σ + (4C₁+1) log N`, `N = k + l`,
`p = k/N`. -/
theorem rvsAsm_hp_level {m k l : ℕ} (hk : 1 ≤ k) (h : RvsV m →L[ℝ] RvsV m) (hsym : RvsSymm h)
    (P : Measure (RvsV m)) [IsProbabilityMeasure P] (C₁ C₂ σ : ℝ) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hop : ∀ x, ‖h x‖ ≤ (1 / 8) * ‖x‖)
    (hR : ∀ᵐ x ∂P, ‖h x‖ ≤ √(C₁ * Real.log ((k : ℝ) + (l : ℝ))))
    (hL : ∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (h y)| ≤ C₂ * ((k : ℝ) + (l : ℝ)) ^ σ)
    (hHS : rvsHS h ≤ (1 / 2000) * Real.log ((k : ℝ) + (l : ℝ))) :
    ∃ hp : RvsV m →L[ℝ] RvsV m, RvsSymm hp ∧
      hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - (k : ℝ) / ((k : ℝ) + (l : ℝ))) • h)
        = ((k : ℝ) / ((k : ℝ) + (l : ℝ))) • h ∧
      (∀ᵐ x ∂P, ‖hp x‖ ≤ √((4 * C₁ + 1) * Real.log ((k : ℝ) + (l : ℝ)))) ∧
      (∀ᵐ x ∂P, ∀ᵐ y ∂P, |inner ℝ x (hp y)|
          ≤ C₂ * ((k : ℝ) + (l : ℝ)) ^ σ + (4 * C₁ + 1) * Real.log ((k : ℝ) + (l : ℝ))) ∧
      rvsHS hp ≤ (4 * C₁ + 1) * Real.log ((k : ℝ) + (l : ℝ)) := by
  set N : ℝ := (k : ℝ) + (l : ℝ) with hNdef
  set ℓ : ℝ := Real.log N with hℓdef
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hN1 : 1 ≤ N := by rw [hNdef]; linarith
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hN1
  have hNpos : 0 < N := by linarith
  have hp0 : (0 : ℝ) ≤ (k : ℝ) / N := div_nonneg (by linarith) hNpos.le
  have hp1 : (k : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos, hNdef]
    linarith
  have hh : h.toLinearMap.IsSymmetric := fun x y => (hsym x y).symm
  obtain ⟨hp, hps, hpeq, hpnorm, -, hpinner, hpHS⟩ :=
    rvsAsm_hp h hh hop ((k : ℝ) / N) hp0 hp1
  have hsymp : RvsSymm hp := fun x y => (hps x y).symm
  refine ⟨hp, hsymp, hpeq, ?_, ?_, ?_⟩
  · -- radius for h_p
    filter_upwards [hR] with x hx
    have hr0 : 0 ≤ √(C₁ * ℓ) := Real.sqrt_nonneg _
    have hr2 : (√(C₁ * ℓ)) ^ 2 = C₁ * ℓ := Real.sq_sqrt (mul_nonneg hC₁ hℓ0)
    have h1 : ‖hp x‖ ≤ 2 * √(C₁ * ℓ) := by
      have := hpnorm x
      nlinarith [mul_nonneg (sub_nonneg.2 hp1) (norm_nonneg (h x)), norm_nonneg (h x)]
    have h2 : ‖hp x‖ ^ 2 ≤ (2 * √(C₁ * ℓ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    apply Real.le_sqrt_of_sq_le
    have h3 : (2 * √(C₁ * ℓ)) ^ 2 = 4 * (C₁ * ℓ) := by
      rw [mul_pow, hr2]; ring
    nlinarith [mul_nonneg hC₁ hℓ0]
  · -- off-diagonal bound for h_p
    filter_upwards [hR, hL] with x hxR hxL
    have hr0 : 0 ≤ √(C₁ * ℓ) := Real.sqrt_nonneg _
    have hr2 : (√(C₁ * ℓ)) ^ 2 = C₁ * ℓ := Real.sq_sqrt (mul_nonneg hC₁ hℓ0)
    have hrr : √(C₁ * ℓ) * √(C₁ * ℓ) = C₁ * ℓ := Real.mul_self_sqrt (mul_nonneg hC₁ hℓ0)
    filter_upwards [hxL, hR] with y hyL hyR
    have hC2 : 0 ≤ C₂ * N ^ σ := by
      have : 0 ≤ N ^ σ := Real.rpow_nonneg hNpos.le _
      exact mul_nonneg hC₂ this
    have e1 := hpinner x y
    have hA : (k : ℝ) / N * |inner ℝ x (h y)| ≤ C₂ * N ^ σ := by
      calc (k : ℝ) / N * |inner ℝ x (h y)| ≤ 1 * |inner ℝ x (h y)| :=
            mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
        _ ≤ C₂ * N ^ σ := by rw [one_mul]; exact hyL
    have hB : 2 * ((k : ℝ) / N) * ‖h x‖ * ‖h y‖ ≤ 2 * (C₁ * ℓ) := by
      have hxy : ‖h x‖ * ‖h y‖ ≤ √(C₁ * ℓ) * √(C₁ * ℓ) :=
        mul_le_mul hxR hyR (norm_nonneg _) hr0
      have hnn : 0 ≤ ‖h x‖ * ‖h y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hpp : (k : ℝ) / N * (‖h x‖ * ‖h y‖) ≤ ‖h x‖ * ‖h y‖ := mul_le_of_le_one_left hnn hp1
      nlinarith
    nlinarith [hA, hB, e1, hℓ0, mul_nonneg hC₁ hℓ0]
  · -- Hilbert-Schmidt bound for h_p
    have hHS0 : 0 ≤ rvsHS h := rvsHS_nonneg h
    have hp2 : ((k : ℝ) / N) ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hp0 hp1 2
      simpa using this
    have hX : ((k : ℝ) / N) ^ 2 * rvsHS h ≤ rvsHS h := mul_le_of_le_one_left hHS0 hp2
    nlinarith [mul_nonneg hC₁ hℓ0, hX, hHS]



/-- Hypotheses of the finite-dimensional sequence statement, for every index `j`:
`N j = k j + l j`, `k j ≥ 1`, the centred isotropic probability `P j` on `ℝ^{m j}`, bounded
support, symmetric `h j` with `‖h j x‖ ≤ ‖x‖/8`, the row bound `√(C₁ log N)` a.s., the
off-diagonal bound `C₂ N^σ` a.s., `rvsHS (h j) ≤ log N / 2000`, `k j ≥ N j / log N j`, `N j → ∞`. -/
structure rvsAsmSeq where
  C₁ : ℝ
  C₂ : ℝ
  σ : ℝ
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hσ0 : 0 ≤ σ
  hσ : σ < 1 / 3
  m : ℕ → ℕ
  k : ℕ → ℕ
  l : ℕ → ℕ
  hk : ∀ j, 1 ≤ k j
  P : ∀ j, Measure (RvsV (m j))
  prob : ∀ j, IsProbabilityMeasure (P j)
  hcent : ∀ j, ∫ x, x ∂(P j) = 0
  hcov : ∀ j (a b : RvsV (m j)), ∫ x, inner ℝ x a * inner ℝ x b ∂(P j) = inner ℝ a b
  hbdd : ∀ j, ∃ K : ℝ, ∀ᵐ x ∂(P j), ‖x‖ ≤ K
  h : ∀ j, RvsV (m j) →L[ℝ] RvsV (m j)
  hsym : ∀ j, RvsSymm (h j)
  hop : ∀ j (x : RvsV (m j)), ‖h j x‖ ≤ (1 / 8) * ‖x‖
  hR : ∀ j, ∀ᵐ x ∂(P j), ‖h j x‖ ≤ √(C₁ * Real.log ((k j : ℝ) + (l j : ℝ)))
  hL : ∀ j, ∀ᵐ x ∂(P j), ∀ᵐ y ∂(P j), |inner ℝ x (h j y)| ≤ C₂ * ((k j : ℝ) + (l j : ℝ)) ^ σ
  hHS : ∀ j, rvsHS (h j) ≤ (1 / 2000) * Real.log ((k j : ℝ) + (l j : ℝ))
  hkN : ∀ᶠ j in atTop, ((k j : ℝ) + (l j : ℝ)) / Real.log ((k j : ℝ) + (l j : ℝ)) ≤ (k j : ℝ)
  hN : Tendsto (fun j => (k j : ℝ) + (l j : ℝ)) atTop atTop

instance rvsAsmSeq_prob (S : rvsAsmSeq) (j : ℕ) : IsProbabilityMeasure (S.P j) := S.prob j

/-- The operator `h_p` of (A) at index `j` (chosen by the level lemma). -/
noncomputable def rvsAsmSeq.hp (S : rvsAsmSeq) (j : ℕ) : RvsV (S.m j) →L[ℝ] RvsV (S.m j) :=
  Classical.choose (rvsAsm_hp_level (m := S.m j) (k := S.k j) (l := S.l j) (S.hk j) (S.h j)
    (S.hsym j) (S.P j) S.C₁ S.C₂ S.σ S.hC₁ S.hC₂ (S.hop j) (S.hR j) (S.hL j) (S.hHS j))

theorem rvsAsmSeq.hp_spec (S : rvsAsmSeq) (j : ℕ) :
    RvsSymm (S.hp j) ∧
      (S.hp j).comp ((1 : RvsV (S.m j) →L[ℝ] RvsV (S.m j))
        + (1 - (S.k j : ℝ) / ((S.k j : ℝ) + (S.l j : ℝ))) • S.h j)
        = ((S.k j : ℝ) / ((S.k j : ℝ) + (S.l j : ℝ))) • S.h j ∧
      (∀ᵐ x ∂(S.P j), ‖S.hp j x‖ ≤ √((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))) ∧
      (∀ᵐ x ∂(S.P j), ∀ᵐ y ∂(S.P j), |inner ℝ x (S.hp j y)|
          ≤ S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
            + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))) ∧
      rvsHS (S.hp j) ≤ (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)) :=
  Classical.choose_spec (rvsAsm_hp_level (m := S.m j) (k := S.k j) (l := S.l j) (S.hk j)
    (S.h j) (S.hsym j) (S.P j) S.C₁ S.C₂ S.σ S.hC₁ S.hC₂ (S.hop j) (S.hR j) (S.hL j) (S.hHS j))

lemma rvsAsm_N_ge_one (S : rvsAsmSeq) (j : ℕ) : 1 ≤ (S.k j : ℝ) + (S.l j : ℝ) := by
  have h1 : (1 : ℝ) ≤ S.k j := by exact_mod_cast S.hk j
  have h2 : (0 : ℝ) ≤ S.l j := Nat.cast_nonneg _
  linarith

lemma rvsAsm_log_nonneg (S : rvsAsmSeq) (j : ℕ) :
    0 ≤ Real.log ((S.k j : ℝ) + (S.l j : ℝ)) :=
  Real.log_nonneg (rvsAsm_N_ge_one S j)

/-- Facts on `h j` in the form used by `rvs_sam_mean` and `rvs_sam_cond`. -/
lemma rvsAsm_seq_ae (S : rvsAsmSeq) (j : ℕ) :
    (∀ᵐ x ∂(S.P j), ‖S.h j x‖ ≤ √((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))) ∧
    (∀ᵐ x ∂(S.P j), ∀ᵐ y ∂(S.P j), |inner ℝ x (S.h j y)|
        ≤ S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
          + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))) ∧
    rvsHS (S.h j) ≤ (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))) ^ 2 ∧
    rvsHS (S.h j) ≤ (1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)) := by
  have hℓ0 := rvsAsm_log_nonneg S j
  have hC : S.C₁ ≤ 4 * S.C₁ + 1 := by linarith [S.hC₁]
  have hC1 : (0 : ℝ) ≤ 4 * S.C₁ + 1 := by linarith [S.hC₁]
  have hpos : 0 ≤ (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)) :=
    mul_nonneg hC1 hℓ0
  have hLnn : 0 ≤ S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ :=
    mul_nonneg S.hC₂ (Real.rpow_nonneg (by linarith [rvsAsm_N_ge_one S j]) _)
  refine ⟨?_, ?_, ?_, S.hHS j⟩
  · filter_upwards [S.hR j] with x hx
    exact hx.trans (rvsAsm_sqrt_mono hC hℓ0 S.hC₁)
  · filter_upwards [S.hL j] with x hx
    filter_upwards [hx] with y hy
    linarith
  · rw [Real.sq_sqrt hpos]
    have := S.hHS j
    nlinarith [mul_nonneg S.hC₁ hℓ0]

lemma rvsAsm_hp_ae (S : rvsAsmSeq) (j : ℕ) :
    (∀ᵐ x ∂(S.P j), ‖S.hp j x‖ ≤ √((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))) ∧
    (∀ᵐ x ∂(S.P j), ∀ᵐ y ∂(S.P j), |inner ℝ x (S.hp j y)|
        ≤ S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
          + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))) ∧
    rvsHS (S.hp j) ≤ (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))) ^ 2 := by
  have hℓ0 := rvsAsm_log_nonneg S j
  have hC1 : (0 : ℝ) ≤ 4 * S.C₁ + 1 := by linarith [S.hC₁]
  have hpos : 0 ≤ (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)) :=
    mul_nonneg hC1 hℓ0
  obtain ⟨-, -, hpR, hpL, hpHS⟩ := (S.hp_spec j)
  refine ⟨hpR, hpL, ?_⟩
  rw [Real.sq_sqrt hpos]
  exact hpHS

/-- Integrand identity at `l = 0`: the conditional error vanishes (case `l = 0` of
`rvs_sam_cond_full`, with `l` generalised so that no rewriting of dependent types is needed). -/
lemma rvsAsm_cond_zero_gen {m k l : ℕ} (hl : l = 0) (hk : 1 ≤ k) (h hp : RvsV m →L[ℝ] RvsV m)
    (P : Measure (RvsV m)) [IsProbabilityMeasure P] (A : ℝ) (hA : 1 ≤ A)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - (k : ℝ) / ((k : ℝ) + (l : ℝ))) • h)
      = ((k : ℝ) / ((k : ℝ) + (l : ℝ))) • h) :
    ∫ x : Fin (k + l) → RvsV m,
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k + l) → RvsV m => fun i : Fin k => x (Fin.castAdd l i)) inferInstance)
            (Measure.pi fun _ : Fin (k + l) => P)
            (fun x : Fin (k + l) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => x (Fin.castAdd l i)))) ^ 2 ∂(Measure.pi fun _ : Fin (k + l) => P)
      = 0 := by
  subst hl
  exact rvs_sam_cond_full hk h hp P hA hhp

/-- Mean estimate along the sequence: `∫ V_A dP^{⊗N_j} → 1`. -/
theorem rvs_asm_mean (S : rvsAsmSeq) :
    Tendsto (fun j => ∫ x : Fin (S.k j + S.l j) → RvsV (S.m j),
      rvsTruncGA (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
        (-rvsM (S.h j) - rvsForm (S.h j) Finset.univ x)
        ∂(Measure.pi fun _ : Fin (S.k j + S.l j) => S.P j)) atTop (𝓝 1) := by
  obtain ⟨Cm, hCm0, hmean⟩ := rvs_sam_mean rvsLindStmt_holds rvsDiagStmt_holds
  choose Kf hKf using S.hbdd
  have hσ2 : S.σ ≤ 1 / 2 := by linarith [S.hσ]
  have hev3 : ∀ᶠ j in atTop, (3 : ℝ) ≤ (S.k j : ℝ) + (S.l j : ℝ) :=
    S.hN.eventually_ge_atTop 3
  have hlog1 : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log ((S.k j : ℝ) + (S.l j : ℝ)) := by
    filter_upwards [hev3] with j hj
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hE : Tendsto (fun j => RvsSamErr (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
      (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))
      (S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
        + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
      (S.k j + S.l j) (S.k j + S.l j)) atTop (𝓝 0) := by
    refine rvsAsm_err_tendsto (4 * S.C₁ + 1) S.C₂ S.σ (by linarith [S.hC₁]) S.hC₂ S.hσ0 hσ2
      (fun j => (S.k j : ℝ) + (S.l j : ℝ)) S.hN (fun j => S.k j + S.l j)
      (fun j => S.k j + S.l j) ?_ ?_
    · refine Filter.Eventually.of_forall fun j => ?_
      show ((S.k j + S.l j : ℕ) : ℝ) ≤ 2 * ((S.k j : ℝ) + (S.l j : ℝ))
      have h1 : (0 : ℝ) ≤ S.k j := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ S.l j := Nat.cast_nonneg _
      push_cast
      linarith
    · filter_upwards [hlog1, hev3] with j h1 h3
      show ((S.k j + S.l j : ℕ) : ℝ) ≥ _
      push_cast
      exact div_le_self (by linarith) h1
  have hX := rvsAsm_exp_tendsto (fun j => (S.k j : ℝ) + (S.l j : ℝ)) S.hN
    (fun j => (1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
    (Filter.Eventually.of_forall fun j => le_refl _)
  have hX1 : Tendsto (fun j => (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))⁻¹
      * Real.exp (50 * ((1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))) atTop (𝓝 0) :=
    hX.1
  have hlim : Tendsto (fun j => Cm * (RvsSamErr (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
      (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))
      (S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
        + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
      (S.k j + S.l j) (S.k j + S.l j)
      + (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))⁻¹
        * Real.exp (50 * ((1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))))) atTop (𝓝 0) := by
    have := (hE.add hX1).const_mul Cm
    rw [add_zero, mul_zero] at this
    exact this
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' (Filter.Eventually.of_forall fun j => ?_) hlim)
  obtain ⟨hR_ae, hL_ae, hRHS, hBHS⟩ := rvsAsm_seq_ae S j
  have hA1 : 1 ≤ rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)) :=
    Real.one_le_rpow (rvsAsm_N_ge_one S j) (by norm_num)
  have hmj := hmean (S.m j) (S.k j) (S.l j) (S.h j) (S.P j) (Kf j)
    (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))
    (S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
      + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
    ((1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
    (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ))) (S.hk j) (S.hcent j) (S.hcov j) (hKf j) (S.hsym j)
    (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg S.hC₂ (Real.rpow_nonneg (by linarith [rvsAsm_N_ge_one S j]) _))
      (mul_nonneg (by linarith [S.hC₁]) (rvsAsm_log_nonneg S j)))
    hA1 (S.hop j) hR_ae hL_ae hRHS hBHS
  rw [Real.norm_eq_abs]
  exact hmj

/-- Conditional estimate along the sequence: the squared conditional error tends to `0`. -/
theorem rvs_asm_cond (S : rvsAsmSeq) :
    Tendsto (fun j => ∫ x : Fin (S.k j + S.l j) → RvsV (S.m j),
      (condExp (MeasurableSpace.comap
          (fun x : Fin (S.k j + S.l j) → RvsV (S.m j) => fun i : Fin (S.k j) =>
            x (Fin.castAdd (S.l j) i)) inferInstance)
          (Measure.pi fun _ : Fin (S.k j + S.l j) => S.P j)
          (fun x : Fin (S.k j + S.l j) → RvsV (S.m j) =>
            rvsTruncGA (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
              (-rvsM (S.h j) - rvsForm (S.h j) Finset.univ x)) x
        - rvsTruncGA (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
            (-rvsM (S.hp j) - rvsForm (S.hp j) Finset.univ
              (fun i : Fin (S.k j) => x (Fin.castAdd (S.l j) i)))) ^ 2
        ∂(Measure.pi fun _ : Fin (S.k j + S.l j) => S.P j)) atTop (𝓝 0) := by
  obtain ⟨Cc, hCc0, hcond⟩ := rvs_sam_cond rvsLindStmt_holds rvsDiagStmt_holds
  choose Kf hKf using S.hbdd
  have hσ2 : S.σ ≤ 1 / 2 := by linarith [S.hσ]
  have hev3 : ∀ᶠ j in atTop, (3 : ℝ) ≤ (S.k j : ℝ) + (S.l j : ℝ) :=
    S.hN.eventually_ge_atTop 3
  have hE : Tendsto (fun j => RvsSamErr (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
      (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))
      (S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
        + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
      (S.k j + (S.l j + S.l j)) (S.k j)) atTop (𝓝 0) := by
    refine rvsAsm_err_tendsto (4 * S.C₁ + 1) S.C₂ S.σ (by linarith [S.hC₁]) S.hC₂ S.hσ0 hσ2
      (fun j => (S.k j : ℝ) + (S.l j : ℝ)) S.hN (fun j => S.k j + (S.l j + S.l j))
      (fun j => S.k j) ?_ ?_
    · refine Filter.Eventually.of_forall fun j => ?_
      show ((S.k j + (S.l j + S.l j) : ℕ) : ℝ) ≤ 2 * ((S.k j : ℝ) + (S.l j : ℝ))
      have h1 : (0 : ℝ) ≤ S.k j := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ S.l j := Nat.cast_nonneg _
      push_cast
      linarith
    · filter_upwards [S.hkN] with j hj
      exact hj
  have hX := rvsAsm_exp_tendsto (fun j => (S.k j : ℝ) + (S.l j : ℝ)) S.hN
    (fun j => (1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
    (Filter.Eventually.of_forall fun j => le_refl _)
  have hX2 : Tendsto (fun j => ((rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ))))⁻¹ ^ 2
      * Real.exp (50 * ((1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))) atTop (𝓝 0) :=
    hX.2
  have hlim : Tendsto (fun j => Cc * (RvsSamErr (rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)))
      (√((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))))
      (S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
        + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))
      (S.k j + (S.l j + S.l j)) (S.k j)
      + ((rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ))))⁻¹ ^ 2
        * Real.exp (50 * ((1 / 2000) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)))))) atTop (𝓝 0) := by
    have := (hE.add hX2).const_mul Cc
    rw [add_zero, mul_zero] at this
    exact this
  refine squeeze_zero' (Filter.Eventually.of_forall fun j => ?_)
    (Filter.Eventually.of_forall fun j => ?_) hlim
  · exact integral_nonneg fun x => sq_nonneg _
  · obtain ⟨hR_ae, hL_ae, hRHS, hBHS⟩ := rvsAsm_seq_ae S j
    obtain ⟨hpR, hpL, hpHS⟩ := rvsAsm_hp_ae S j
    have hpspec := S.hp_spec j
    have hA1 : 1 ≤ rvsAsmA ((S.k j : ℝ) + (S.l j : ℝ)) :=
      Real.one_le_rpow (rvsAsm_N_ge_one S j) (by norm_num)
    have hRnn : 0 ≤ √((4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ))) :=
      Real.sqrt_nonneg _
    have hLnn : 0 ≤ S.C₂ * ((S.k j : ℝ) + (S.l j : ℝ)) ^ S.σ
        + (4 * S.C₁ + 1) * Real.log ((S.k j : ℝ) + (S.l j : ℝ)) :=
      add_nonneg (mul_nonneg S.hC₂ (Real.rpow_nonneg (by linarith [rvsAsm_N_ge_one S j]) _))
        (mul_nonneg (by linarith [S.hC₁]) (rvsAsm_log_nonneg S j))
    rcases Nat.eq_zero_or_pos (S.l j) with hl | hl
    · refine (le_of_eq (rvsAsm_cond_zero_gen hl (S.hk j) (S.h j) (S.hp j) (S.P j) _ hA1
        hpspec.2.1)).trans ?_
      refine mul_nonneg hCc0 (add_nonneg (rvsSamErr_nonneg _ _ _ _ _ hRnn) ?_)
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · exact hcond (S.m j) (S.k j) (S.l j) (S.h j) (S.hp j) (S.P j) (Kf j) _ _ _ _
        (S.hk j) (by omega) (S.hcent j) (S.hcov j) (hKf j) (S.hsym j) hpspec.1
        hRnn hLnn hA1 (S.hop j) hpspec.2.1 hR_ae hpR hL_ae hpL hRHS hpHS hBHS


end RieszChaos.ProofsB
