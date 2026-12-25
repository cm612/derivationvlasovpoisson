module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform03

/-!
# Uniform weighted bounds for the scaled regularised force

The `WB` calculus keeps its derivative constant inside the predicate.  The
constructor `PredictionScaledForceDerivInput` needs a single constant family
uniform in the phase point.  This module exposes the constant (`WBu`),
proves its closure under sums, products, bilinear maps, smooth reparametrisation
and powers, and constructs the uniform transition-region bound for `Q_l` from
the smooth outer factors of `predictionQ_eq_explicit`.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WBu_norm_fst {α : ℝ} (_hα : 0 < α) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {p : Phase} {B h : ℝ}, p.1 ≠ 0 → 0 < h → 0 < B → B ≤ 1 →
        B ≤ ‖p.1‖ → ‖p.1‖ ≤ 2 * B →
        WBu p B h (-1) C (fun q : Phase => ‖q.1‖) := by
  choose Cn hCn0 hCn using norm_pos_iteratedFDeriv_le
  let C : ℕ → ℝ := fun k => if k = 0 then 2 * Cn 0 else Cn k
  have hC0 : ∀ k, 0 ≤ C k := by
    intro k; unfold C; split_ifs
    · exact mul_nonneg (by norm_num) (hCn0 0)
    · exact hCn0 k
  refine ⟨C, hC0, ?_⟩
  intro p B h hp hh hB0 hB1 hBY hY2B
  refine WBu.of_fst (g := fun Y : Pos => ‖Y‖) (C := C) hp hh hB0 hB1
    contDiffOn_norm_UPos ?_ hC0
  intro k
  have hle := hCn k p.1 hp
  cases k with
  | zero =>
    simp only [C, ↓reduceIte]
    have hpow : B ^ (-(-1 : ℝ) - ((0 : ℕ) : ℝ)) = B := by norm_num
    rw [hpow]
    have h1 : ‖p.1‖ ^ ((1 : ℝ) - ((0 : ℕ) : ℝ)) = ‖p.1‖ := by norm_num
    rw [h1] at hle
    calc ‖iteratedFDeriv ℝ 0 (fun Y : Pos => ‖Y‖) p.1‖
        ≤ Cn 0 * ‖p.1‖ := hle
      _ ≤ Cn 0 * (2 * B) := mul_le_mul_of_nonneg_left hY2B (hCn0 0)
      _ = 2 * Cn 0 * B := by ring
  | succ k =>
    simp only [C, Nat.succ_ne_zero, ↓reduceIte]
    have hexpneg : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) ≤ 0 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      linarith
    have hpowle : ‖p.1‖ ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) ≤
        B ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB0 hBY hexpneg
    calc ‖iteratedFDeriv ℝ (k + 1) (fun Y : Pos => ‖Y‖) p.1‖
        ≤ Cn (k + 1) * ‖p.1‖ ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := hle
      _ ≤ Cn (k + 1) * B ^ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpowle (hCn0 _)
      _ = Cn (k + 1) * B ^ (-(-1 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
          congr 1; congr 1; ring

lemma WBu_predictionRadius_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) (-1) C
        (fun q : Phase => predictionRadius row N lval q.2) := by
  choose CR hCR0 hCR using fun m =>
    predictionRadius_iteratedFDeriv_le row hd hN hl hlh m
  refine ⟨CR, hCR0, ?_⟩
  intro p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WBu.of_snd_smooth (F := ℝ) (g := fun W : Pos => predictionRadius row N lval W)
    (C := CR) hp hh hB0 hB1
    (contDiff_predictionRadius row N lval hθpos) ?_ hCR0
  intro k
  have hbound := hCR k p.2
  have hstep : predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2) ^ (-(k : ℝ)) ≤
      (signH row N) ^ k * (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by
    have h := predictionRadius_mul_rho_rpow_le row hd hN hl hlh p.2 k
    have hexp : (1 : ℝ) - (k : ℝ) = -(-1 : ℝ) - (k : ℝ) := by ring
    rwa [hexp] at h
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionRadius row N lval W) p.2‖
      ≤ CR k * predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ)) := hbound
    _ = CR k * (predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2) ^ (-(k : ℝ))) := by ring
    _ ≤ CR k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (hCR0 k)
    _ = CR k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(-1 : ℝ) - (k : ℝ)) := by ring

lemma WBu_predictionQAlpha_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 C
        (fun q : Phase => predictionQAlpha row N lval q.2) := by
  choose Cα hCα0 hCα using fun m =>
    predictionQAlpha_iteratedFDeriv_le row hrow hd hN hl hlh m
  refine ⟨Cα, hCα0, ?_⟩
  intro p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (predictionQAlpha row N lval) := by
    have hfun : predictionQAlpha row N lval =
        fun W : Pos => ‖W‖ ^ 2 * predictionQGamma row N lval W := rfl
    rw [hfun]
    exact (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).mul
      (contDiff_predictionQGamma row hrow hd hN hl hlh)
  refine WBu.of_snd_smooth (F := ℝ) (g := predictionQAlpha row N lval)
    (C := Cα) hp hh hB0 hB1 hcd ?_ hCα0
  intro k
  have hbound := hCα k p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 0
  have hfactor'' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2)) ≤
      (predictionRho row N lval p.2) ^ (-(k : ℝ)) := by
    simpa using hfactor
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 k
  calc ‖iteratedFDeriv ℝ k (fun W : Pos => predictionQAlpha row N lval W) p.2‖
      ≤ Cα k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2))) := hbound
    _ ≤ Cα k * (predictionRho row N lval p.2) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor'' (hCα0 k)
    _ ≤ Cα k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hrho (hCα0 k)
    _ = Cα k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(0 : ℝ) - (k : ℝ)) := by
        rw [show -(0 : ℝ) - (k : ℝ) = -(k : ℝ) by ring]
        ring

lemma WBu_predictionQL_snd (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 C
        (fun q : Phase => predictionQL row N lval q.2) := by
  choose C hC0 hC using fun m =>
    predictionQL_iteratedFDeriv_clm_le row hrow hd hN hl hlh m
  refine ⟨C, hC0, ?_⟩
  intro p hp
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  refine WBu.of_snd_smooth (F := Pos →L[ℝ] Pos) (g := predictionQL row N lval)
    (C := C) hp hh hB0 hB1 (contDiff_predictionQL row hrow hd hN hl hlh) ?_ hC0
  intro k
  have hbound := hC k p.2
  have hfactor := norm_sq_factor_le_rho (row := row) hN hl p.2 k 0
  have hfactor'' : (1 + ‖p.2‖ ^ 2)⁻¹ *
      (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2)) ≤
      (predictionRho row N lval p.2) ^ (-(k : ℝ)) := by
    simpa using hfactor
  have hrho := predictionRho_rpow_neg_le_hB (row := row) hd hN hl hlh p.2 k
  calc ‖iteratedFDeriv ℝ k (predictionQL row N lval) p.2‖
      ≤ C k * ((1 + ‖p.2‖ ^ 2)⁻¹ *
          (predictionTheta row N lval ^ 2 + ‖p.2‖ ^ 2) ^ (-((k : ℝ) / 2))) := hbound
    _ ≤ C k * (predictionRho row N lval p.2) ^ (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_left hfactor'' (hC0 k)
    _ ≤ C k * ((signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left hrho (hC0 k)
    _ = C k * (signH row N) ^ k *
          (predictionRadius row N lval p.2) ^ (-(0 : ℝ) - (k : ℝ)) := by
        rw [show -(0 : ℝ) - (k : ℝ) = -(k : ℝ) by ring]
        ring

lemma WBu_kernel_fst {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {p : Phase} {B h : ℝ}, p.1 ≠ 0 → 0 < h → 0 < B → B ≤ 1 →
        B ≤ ‖p.1‖ → WBu p B h α C (fun q : Phase => rieszKernel α q.1) := by
  choose CK hCK0 hCK using rieszKernel_iteratedFDeriv_le α
  refine ⟨CK, hCK0, ?_⟩
  intro p B h hp hh hB0 hB1 hBY
  refine WBu.of_fst (g := fun Y : Pos => rieszKernel α Y) (C := CK) hp hh hB0 hB1
    (contDiffOn_rieszKernel_UPos α) ?_ hCK0
  intro k
  have hle := hCK k p.1 hp
  have hexpneg : -α - (k : ℝ) ≤ 0 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    linarith
  have hpowle : ‖p.1‖ ^ (-α - (k : ℝ)) ≤ B ^ (-α - (k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hB0 hBY hexpneg
  calc ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α Y) p.1‖
      ≤ CK k * ‖p.1‖ ^ (-α - (k : ℝ)) := hle
    _ ≤ CK k * B ^ (-α - (k : ℝ)) := mul_le_mul_of_nonneg_left hpowle (hCK0 k)



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma WBu.mono_const {p : Phase} {B h e : ℝ} {C C' : ℕ → ℝ} {f : Phase → E}
    (hCC' : ∀ k, C k ≤ C' k) (hf : WBu p B h e C f) :
    WBu p B h e C' f := by
  rcases hf with ⟨hp, hh, hB0, hB1, hs, hC0, hC⟩
  refine ⟨hp, hh, hB0, hB1, hs, fun k => le_trans (hC0 k) (hCC' k), fun k => ?_⟩
  exact (hC k).trans (mul_le_mul_of_nonneg_right (hCC' k)
    (Real.rpow_nonneg hB0.le _))

lemma WBu_r (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ Cr : ℕ → ℝ, (∀ k, 0 ≤ Cr k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 Cr
        (fun q : Phase => ‖q.1‖ / predictionRadius row N lval q.2) := by
  choose Cnum hCnum0 hCnum using WBu_norm_fst (α := α) hα
  choose Crad hCrad0 hCrad using WBu_predictionRadius_snd row hrow hd hN hl hlh
  let Cg : ℕ → ℝ := fun j => |∏ i ∈ Finset.range j, ((-(((1 : ℕ) : ℝ))) - (i : ℝ))|
  let Cinv : ℕ → ℝ := fun k =>
    if k = 0 then 1
    else ∑ part : OrderedFinpartition k,
      Cg part.length * ∏ i : Fin part.length, Crad (part.partSize i)
  have hCg0 : ∀ j, 0 ≤ Cg j := fun j => abs_nonneg _
  have hCinv0 : ∀ k, 0 ≤ Cinv k := by
    intro k; unfold Cinv
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false]
      refine Finset.sum_nonneg ?_
      intro part _
      exact mul_nonneg (hCg0 _) (Finset.prod_nonneg (fun i _ => hCrad0 _))
  let Ctot : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Cnum i * Cinv (k - i)
  have hCtot0 : ∀ k, 0 ≤ Ctot k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCnum0 i)) (hCinv0 (k - i))
  refine ⟨Ctot, hCtot0, ?_⟩
  intro p hp hBY hY2B
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hnum : WBu p (predictionRadius row N lval p.2) (signH row N) (-1) Cnum
      (fun q : Phase => ‖q.1‖) :=
    hCnum hp hh hB0 hB1 hBY hY2B
  have hrad : WBu p (predictionRadius row N lval p.2) (signH row N) (-1) Crad
      (fun q : Phase => predictionRadius row N lval q.2) := hCrad hp
  have hinv0 := WBu.invPow (m := 1) le_rfl (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) (Cf := Crad) hrad rfl
    (fun q => predictionRadius_pos row hN hl q.2)
  change WBu p (predictionRadius row N lval p.2) (signH row N) ((1 : ℕ) : ℝ) Cinv
    (fun q => (predictionRadius row N lval q.2) ^ (-(((1 : ℕ) : ℝ)))) at hinv0
  have hinv : WBu p (predictionRadius row N lval p.2) (signH row N) ((1 : ℕ) : ℝ) Cinv
      (fun q : Phase => (predictionRadius row N lval q.2)⁻¹) := by
    refine WBu.congr hinv0 (fun q => ?_)
    rw [show (-((1 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hprod := WBu.smul hnum hinv
  have hprod0 : WBu p (predictionRadius row N lval p.2) (signH row N) 0 Ctot
      (fun q : Phase => ‖q.1‖ • (predictionRadius row N lval q.2)⁻¹) := by
    have hexp : (-1 : ℝ) + ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [hexp] at hprod
    simpa [Ctot] using hprod
  refine WBu.congr hprod0 (fun q => ?_)
  rw [div_eq_mul_inv]
  rfl


lemma WBu_predictionQL_kernel {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      WBu p (predictionRadius row N lval p.2) (signH row N) α C
        (fun q : Phase => predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  choose CQ hCQ0 hCQ using WBu_predictionQL_snd row hrow hd hN hl hlh
  choose CK hCK0 hCK using WBu_kernel_fst (α := α) hα.pos
  let L : (Pos →L[ℝ] Pos) →L[ℝ] Pos →L[ℝ] Pos :=
    (ContinuousLinearMap.apply ℝ Pos).flip
  let Cnew : ℕ → ℝ := fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * CQ i * CK (k - i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k; refine mul_nonneg (norm_nonneg L) ?_
    refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCQ0 i)) (hCK0 (k - i))
  refine ⟨Cnew, hCnew0, ?_⟩
  intro p hp hBY
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hQ := hCQ (p := p) hp
  have hK := hCK (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) hp hh hB0 hB1 hBY
  have hbil := WBu.bilinear L hQ hK
  have hbil' : WBu p (predictionRadius row N lval p.2) (signH row N) α Cnew
      (fun q : Phase => L (predictionQL row N lval q.2) (rieszKernel α q.1)) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α)
        (fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * CQ i * CK (k - i))
        (fun q : Phase => L (predictionQL row N lval q.2) (rieszKernel α q.1)) := hbil
    rw [zero_add] at htmp
    exact htmp
  refine WBu.congr hbil' (fun q => ?_)
  simp [L]

lemma WBu_predictionQGammaCurl {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      WBu p (predictionRadius row N lval p.2) (signH row N) α C
        (fun q : Phase =>
          predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
            predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  choose CA hCA0 hCA using WBu_predictionQAlpha_snd row hrow hd hN hl hlh
  choose CK hCK0 hCK using WBu_kernel_fst (α := α) hα.pos
  choose CQL hCQL0 hCQL using
    WBu_predictionQL_kernel hα row hrow hd hN hl hlh
  let C1 : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * CA i * CK (k - i)
  let C : ℕ → ℝ := fun k => C1 k + CQL k
  have hC10 : ∀ k, 0 ≤ C1 k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCA0 i)) (hCK0 (k - i))
  have hC0 : ∀ k, 0 ≤ C k := fun k => add_nonneg (hC10 k) (hCQL0 k)
  refine ⟨C, hC0, ?_⟩
  intro p hp hBY
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hA := hCA (p := p) hp
  have hK := hCK (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) hp hh hB0 hB1 hBY
  have ht1 := WBu.smul hA hK
  have ht1' : WBu p (predictionRadius row N lval p.2) (signH row N) α C1
      (fun q : Phase => predictionQAlpha row N lval q.2 • rieszKernel α q.1) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α) C1
        (fun q : Phase => predictionQAlpha row N lval q.2 • rieszKernel α q.1) := ht1
    rwa [zero_add] at htmp
  have ht2 := hCQL (p := p) hp hBY
  have hsub := WBu.sub ht1' ht2
  change WBu p (predictionRadius row N lval p.2) (signH row N) α C
    (fun q : Phase =>
      predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
        predictionQL row N lval q.2 (rieszKernel α q.1)) at hsub
  exact hsub


end RieszChaos
