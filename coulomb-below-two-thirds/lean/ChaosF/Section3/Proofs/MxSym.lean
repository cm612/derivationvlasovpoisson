module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Part F, Section 3: calculus of positive symbols (FILE MxSym, prefix `mx_`)

`mx_Sym C a F` says: `F` is smooth and positive on `Pos`, and for every `v` and every order
`m ≤ 3`, `‖D^m F(v)‖ ≤ C F(v) / √(a²+‖v‖²)^m`. Closure under sums, products and real powers,
with constants depending only on the constants of the inputs (and the power). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- A positive symbol of order `≤ 3` at scale `a`, with constant `C`. -/
def mx_Sym (C a : ℝ) (F : Pos → ℝ) : Prop :=
  0 ≤ C ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ v : Pos, 0 < F v) ∧
    ∀ v : Pos, ∀ m : ℕ, m ≤ 3 →
      ‖iteratedFDeriv ℝ m F v‖ ≤ C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹

lemma mx_contDiffAt_nat {F : Pos → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) (v : Pos) :
    ContDiffAt ℝ m F v :=
  (hF.contDiffAt (x := v)).of_le (by exact_mod_cast le_top)

lemma mx_scale_pos {a : ℝ} (ha : 0 < a) (v : Pos) : 0 < √(a ^ 2 + ‖v‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- Sums of symbols. -/
theorem mx_Sym_add {C D a : ℝ} {F G : Pos → ℝ} (ha : 0 < a) (hF : mx_Sym C a F)
    (hG : mx_Sym D a G) : mx_Sym (C + D) a (fun v => F v + G v) := by
  obtain ⟨hC, hFs, hFp, hFd⟩ := hF
  obtain ⟨hD, hGs, hGp, hGd⟩ := hG
  refine ⟨by linarith, hFs.add hGs, fun v => by simp only; linarith [hFp v, hGp v], fun v m hm => ?_⟩
  have hs := mx_scale_pos ha v
  have e : iteratedFDeriv ℝ m (fun v => F v + G v) v
      = iteratedFDeriv ℝ m F v + iteratedFDeriv ℝ m G v :=
    iteratedFDeriv_add_apply (mx_contDiffAt_nat hFs m v) (mx_contDiffAt_nat hGs m v)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := hFd v m hm
  have h2 := hGd v m hm
  have hsm : 0 < (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by positivity
  have hF0 := hFp v
  have hG0 := hGp v
  calc _ ≤ C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ + D * G v * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ :=
        add_le_add h1 h2
    _ ≤ (C + D) * (F v + G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
        have : C * F v + D * G v ≤ (C + D) * (F v + G v) := by
          nlinarith [mul_nonneg hC hG0.le, mul_nonneg hD hF0.le]
        nlinarith [this, hsm]
    _ = _ := by ring

/-- Products of symbols. -/
theorem mx_Sym_mul {C D a : ℝ} {F G : Pos → ℝ} (ha : 0 < a) (hF : mx_Sym C a F)
    (hG : mx_Sym D a G) : mx_Sym (8 * C * D) a (fun v => F v * G v) := by
  obtain ⟨hC, hFs, hFp, hFd⟩ := hF
  obtain ⟨hD, hGs, hGp, hGd⟩ := hG
  refine ⟨by positivity, hFs.mul hGs, fun v => mul_pos (hFp v) (hGp v), fun v m hm => ?_⟩
  have hs := mx_scale_pos ha v
  have hsn : ∀ i ≤ m, (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ = (√(a ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ *
      (√(a ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹ := by
    intro i hi
    rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hi]
  have hF0 := hFp v
  have hG0 := hGp v
  refine (norm_iteratedFDeriv_mul_le hFs hGs v (n := m) (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹) * (D * G v * (√(a ^ 2 + ‖v‖ ^ 2) ^ (m - i))⁻¹) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hFd v i (le_trans hi' hm)
        have h2 := hGd v (m - i) (by omega)
        have h1' : 0 ≤ C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ i)⁻¹ :=
          (norm_nonneg _).trans h1
        have hch : (0 : ℝ) ≤ m.choose i := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hch) h2 (norm_nonneg _)
          (mul_nonneg hch h1')
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hsn i hi']
        ring
    _ = (2 : ℝ) ^ m * (C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 8 * C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by
        have hK : 0 ≤ C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by positivity
        have h2m : (2 : ℝ) ^ m ≤ 8 := by
          interval_cases m <;> norm_num
        have : (2 : ℝ) ^ m * (C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹)
            ≤ 8 * (C * D * (F v * G v) * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) :=
          mul_le_mul_of_nonneg_right h2m hK
        linarith [this]
    _ = _ := by ring

/-- Constants are symbols. -/
theorem mx_Sym_const {a k : ℝ} (hk : 0 < k) : mx_Sym 1 a (fun _ => k) := by
  refine ⟨zero_le_one, contDiff_const, fun _ => hk, fun v m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [norm_iteratedFDeriv_zero, pow_zero, inv_one]
    rw [Real.norm_of_nonneg hk.le]; linarith
  · rw [iteratedFDeriv_const_of_ne hpos.ne']
    simp only [Pi.zero_apply, norm_zero]
    have : 0 ≤ k * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by positivity
    linarith [this]

lemma mx_contDiff_nat {F : Pos → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : ℕ) :
    ContDiff ℝ m F :=
  hF.of_le (by exact_mod_cast le_top)

/-- Translation and dilation at `0`: `D^m (z ↦ F(v + s z))(0) = s^m D^m F(v)`. -/
lemma mx_scale_deriv {F : Pos → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : Pos) (s : ℝ) (m : ℕ) :
    iteratedFDeriv ℝ m (fun z : Pos => F (v + s • z)) 0 = s ^ m • iteratedFDeriv ℝ m F v := by
  have hH : ContDiff ℝ m (fun y : Pos => F (v + y)) :=
    (mx_contDiff_nat hF m).comp (contDiff_const.add contDiff_id)
  have e : (fun z : Pos => F (v + s • z)) = (fun z => (fun y : Pos => F (v + y)) (s • z)) := rfl
  rw [e, iteratedFDeriv_comp_const_smul s hH]
  simp only [smul_zero]
  rw [iteratedFDeriv_comp_add_left, add_zero]

/-- Real powers of positive symbols. The constant depends only on `p` and `C`. -/
theorem mx_Sym_rpow (p C : ℝ) : ∃ K : ℝ, ∀ (a : ℝ) (F : Pos → ℝ), 0 < a → mx_Sym C a F →
    mx_Sym K a (fun v => F v ^ p) := by
  set Cg : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1),
    ‖iteratedFDerivWithin ℝ i (fun y : ℝ => y ^ p) (Ioi 0) 1‖ with hCg
  set D : ℝ := 1 + |C| with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith [abs_nonneg C]
  have hCgnn : ∀ m, 0 ≤ Cg m := fun m => Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨∑ m ∈ Finset.range 4, (m.factorial : ℝ) * Cg m * D ^ m, fun a F ha hF => ?_⟩
  obtain ⟨hC, hFs, hFp, hFd⟩ := hF
  have hFpow : ContDiff ℝ (⊤ : ℕ∞) (fun v => F v ^ p) :=
    hFs.rpow_const_of_ne (fun v => (hFp v).ne')
  have hGpos : ∀ v, 0 < F v ^ p := fun v => Real.rpow_pos_of_pos (hFp v) p
  refine ⟨?_, hFpow, hGpos, fun v m hm => ?_⟩
  · exact Finset.sum_nonneg (fun m _ => by have := hCgnn m; positivity)
  -- the bound for the single order `m`
  set s := √(a ^ 2 + ‖v‖ ^ 2) with hsdef
  have hs : 0 < s := mx_scale_pos ha v
  have hsm : 0 < s ^ m := pow_pos hs m
  have hFv := hFp v
  set f2 : Pos → ℝ := fun z => (F v)⁻¹ * F (v + s • z) with hf2
  have hf2s : ContDiff ℝ (⊤ : ℕ∞) f2 :=
    contDiff_const.mul (hFs.comp (contDiff_const.add (contDiff_id.const_smul s)))
  have hf2pos : ∀ z, 0 < f2 z := fun z => mul_pos (inv_pos.2 hFv) (hFp _)
  have hf20 : f2 0 = 1 := by
    simp only [hf2, smul_zero, add_zero]; exact inv_mul_cancel₀ hFv.ne'
  -- derivative bounds of the rescaled inner function at `0`
  have hDf : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i f2 0‖ ≤ D ^ i := by
    intro i hi1 him
    have hi3 : i ≤ 3 := le_trans him hm
    have hc : f2 = (F v)⁻¹ • (fun z : Pos => F (v + s • z)) := rfl
    have hH : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pos => F (v + s • z)) :=
      hFs.comp (contDiff_const.add (contDiff_id.const_smul s))
    rw [hc, iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hH i 0), mx_scale_deriv hFs v s i]
    have hX := hFd v i hi3
    have hsi : 0 < s ^ i := pow_pos hs i
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hFv.le),
      Real.norm_of_nonneg hsi.le]
    have hk : (F v)⁻¹ * (s ^ i * ‖iteratedFDeriv ℝ i F v‖) ≤ C := by
      calc (F v)⁻¹ * (s ^ i * ‖iteratedFDeriv ℝ i F v‖)
          ≤ (F v)⁻¹ * (s ^ i * (C * F v * (s ^ i)⁻¹)) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hFv.le)
            exact mul_le_mul_of_nonneg_left hX hsi.le
        _ = C := by field_simp
    have hCD : C ≤ D ^ i := by
      have h1 : C ≤ D := by rw [hD]; linarith [le_abs_self C]
      exact h1.trans (le_self_pow₀ hD1 (by omega))
    linarith [hk, hCD]
  -- the composition `(y ↦ y^p) ∘ f2` equals `z ↦ (F v^p)⁻¹ F(v+s z)^p`
  have hEq : ((fun y : ℝ => y ^ p) ∘ f2) = fun z => (F v ^ p)⁻¹ * (F (v + s • z)) ^ p := by
    funext z
    have hw : 0 ≤ F (v + s • z) := (hFp _).le
    have h1 : (F v)⁻¹ * F (v + s • z) = F (v + s • z) / F v := by rw [div_eq_inv_mul]
    simp only [Function.comp, hf2]
    rw [h1, Real.div_rpow hw hFv.le, div_eq_inv_mul]
  have hΦ : iteratedFDeriv ℝ m (fun z : Pos => (F v ^ p)⁻¹ * (F (v + s • z)) ^ p) 0
      = (F v ^ p)⁻¹ • (s ^ m • iteratedFDeriv ℝ m (fun y : Pos => F y ^ p) v) := by
    have hH : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pos => (F (v + s • z)) ^ p) :=
      hFpow.comp (contDiff_const.add (contDiff_id.const_smul s))
    have e : (fun z : Pos => (F v ^ p)⁻¹ * (F (v + s • z)) ^ p)
        = (F v ^ p)⁻¹ • (fun z : Pos => (F (v + s • z)) ^ p) := rfl
    rw [e, iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hH m 0)]
    congr 1
    exact mx_scale_deriv hFpow v s m
  have hgOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => y ^ p) (Ioi 0) := fun x hx =>
    (contDiffAt_id.rpow_const_of_ne (show x ≠ 0 from ne_of_gt hx)).contDiffWithinAt
  have hC : ∀ i, i ≤ m → ‖iteratedFDerivWithin ℝ i (fun y : ℝ => y ^ p) (Ioi 0) (f2 0)‖ ≤ Cg m := by
    intro i hi
    rw [hf20]
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j (fun y : ℝ => y ^ p) (Ioi 0) 1‖)
      (fun j _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have hbd : ‖iteratedFDeriv ℝ m ((fun y : ℝ => y ^ p) ∘ f2) 0‖ ≤
      (m.factorial : ℝ) * Cg m * D ^ m :=
    norm_iteratedFDeriv_comp_le' (Set.range_subset_iff.2 fun z => hf2pos z)
      isOpen_Ioi.uniqueDiffOn hgOn hf2s (by exact_mod_cast le_top) 0 hC
      (fun i hi1 him => hDf i hi1 him)
  rw [hEq, hΦ, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hGpos v).le),
    Real.norm_of_nonneg hsm.le] at hbd
  show ‖iteratedFDeriv ℝ m (fun y : Pos => F y ^ p) v‖ ≤ _ * F v ^ p * (s ^ m)⁻¹
  have hG0 := hGpos v
  have hKm : (m.factorial : ℝ) * Cg m * D ^ m ≤
      ∑ j ∈ Finset.range 4, (j.factorial : ℝ) * Cg j * D ^ j :=
    Finset.single_le_sum (f := fun j => (j.factorial : ℝ) * Cg j * D ^ j)
      (fun j _ => mul_nonneg (mul_nonneg (by positivity) (hCgnn j)) (pow_nonneg (by linarith) j))
      (Finset.mem_range.2 (by omega))
  calc ‖iteratedFDeriv ℝ m (fun y : Pos => F y ^ p) v‖
      = F v ^ p * ((F v ^ p)⁻¹ * (s ^ m * ‖iteratedFDeriv ℝ m (fun y : Pos => F y ^ p) v‖))
          * (s ^ m)⁻¹ := by field_simp
    _ ≤ F v ^ p * ((m.factorial : ℝ) * Cg m * D ^ m) * (s ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hG0.le) (inv_nonneg.2 hsm.le)
    _ ≤ F v ^ p * (∑ j ∈ Finset.range 4, (j.factorial : ℝ) * Cg j * D ^ j) * (s ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKm hG0.le) (inv_nonneg.2 hsm.le)
    _ = _ := by ring

lemma mx_id_norm_one (x : Pos) : ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) x‖ ≤ 1 := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0) (f := fun y : Pos => y) (x := x)
  have hfd : fderiv ℝ (fun y : Pos => y) = fun _ => ContinuousLinearMap.id ℝ Pos :=
    funext fun x => fderiv_id (𝕜 := ℝ) (x := x)
  rw [hfd] at h
  rw [show (1 : ℕ) = 0 + 1 from rfl, ← h]
  simp only [norm_iteratedFDeriv_zero]
  exact ContinuousLinearMap.norm_id_le

lemma mx_id_norm_two (n : ℕ) (hn : 2 ≤ n) (x : Pos) :
    ‖iteratedFDeriv ℝ n (fun y : Pos => y) x‖ = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := j + 1) (f := fun y : Pos => y) (x := x)
  have hfd : fderiv ℝ (fun y : Pos => y) = fun _ => ContinuousLinearMap.id ℝ Pos :=
    funext fun x => fderiv_id (𝕜 := ℝ) (x := x)
  rw [hfd] at h
  rw [show j + 2 = (j + 1) + 1 from rfl, ← h, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
  simp

/-- The base symbol `a² + |v|²`. -/
theorem mx_Sym_base {a : ℝ} (ha : 0 < a) : mx_Sym (2 * ‖(innerSL ℝ : Pos →L[ℝ] Pos →L[ℝ] ℝ)‖ + 1) a
    (fun v => a ^ 2 + ‖v‖ ^ 2) := by
  set B : Pos →L[ℝ] Pos →L[ℝ] ℝ := innerSL ℝ with hBdef
  set K := 2 * ‖B‖ + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [norm_nonneg B]
  have hK2 : 2 * ‖B‖ ≤ K := by rw [hK]; linarith
  refine ⟨by rw [hK]; linarith [norm_nonneg B], (contDiff_const.add (contDiff_norm_sq ℝ)),
    fun v => by positivity, fun v m hm => ?_⟩
  have hs : 0 < √(a ^ 2 + ‖v‖ ^ 2) := mx_scale_pos ha v
  set s := √(a ^ 2 + ‖v‖ ^ 2) with hsdef
  have hsq : s ^ 2 = a ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnv : ‖v‖ ≤ s := by nlinarith [hsq, hs.le, norm_nonneg v, sq_nonneg a]
  have hQ : 0 ≤ a ^ 2 + ‖v‖ ^ 2 := by positivity
  -- the derivative of the square norm is a bilinear expression in the identity
  have hsq_eq : (fun y : Pos => ‖y‖ ^ 2) = fun y : Pos => B (y) (y) := by
    funext y; rw [hBdef, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hbil : ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun y : Pos => ‖y‖ ^ 2) v‖ ≤ ‖B‖ *
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : Pos => y) v‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun y : Pos => y) v‖ := by
    intro n
    rw [hsq_eq]
    exact ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear B (contDiff_id) (contDiff_id) v
      (by exact_mod_cast le_top)
  have hsplit : ∀ n : ℕ, 1 ≤ n → iteratedFDeriv ℝ n (fun y : Pos => a ^ 2 + ‖y‖ ^ 2) v =
      iteratedFDeriv ℝ n (fun y : Pos => ‖y‖ ^ 2) v := by
    intro n hn
    rw [show (fun y : Pos => a ^ 2 + ‖y‖ ^ 2) = (fun _ : Pos => a ^ 2) + (fun y : Pos => ‖y‖ ^ 2)
      from rfl, iteratedFDeriv_add_apply (contDiffAt_const) ((contDiff_norm_sq ℝ).contDiffAt),
      iteratedFDeriv_const_of_ne (by omega)]
    simp
  interval_cases m
  · simp only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one]
    rw [Real.norm_of_nonneg hQ]
    nlinarith
  · -- m = 1
    rw [hsplit 1 le_rfl]
    have h := hbil 1
    have h1 := mx_id_norm_one v
    generalize hX : ‖iteratedFDeriv ℝ 1 (fun y : Pos => ‖y‖ ^ 2) v‖ = X at h ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_self,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
      Nat.sub_zero, show (1 : ℕ) - 1 = 0 from rfl, norm_iteratedFDeriv_zero] at h
    have hR : K * (a ^ 2 + ‖v‖ ^ 2) * (s ^ 1)⁻¹ = K * s := by
      rw [pow_one, ← hsq]; field_simp
    rw [hR]
    have hA : 2 * ‖B‖ * ‖v‖ ≤ K * s := mul_le_mul hK2 hnv (norm_nonneg v) (by linarith)
    have h11 : ‖iteratedFDeriv ℝ (1 - 1) (fun y : Pos => y) v‖ = ‖v‖ := by
      rw [show (1 : ℕ) - 1 = 0 from rfl, norm_iteratedFDeriv_zero]
    rw [h11] at h
    have hY : ‖v‖ * ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) v‖
        + ‖iteratedFDeriv ℝ 1 (fun y : Pos => y) v‖ * ‖v‖ ≤ 2 * ‖v‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg v)]
    have hB := mul_le_mul_of_nonneg_left hY (norm_nonneg B)
    linarith [hA]
  · -- m = 2
    rw [hsplit 2 (by norm_num)]
    have h := hbil 2
    have h1 := mx_id_norm_one v
    have h2 := mx_id_norm_two 2 le_rfl v
    generalize hX : ‖iteratedFDeriv ℝ 2 (fun y : Pos => ‖y‖ ^ 2) v‖ = X at h ⊢
    norm_num [Finset.sum_range_succ, norm_iteratedFDeriv_zero, h2, Nat.choose] at h
    have hQpos : 0 < a ^ 2 + ‖v‖ ^ 2 := by positivity
    have hR : K * (a ^ 2 + ‖v‖ ^ 2) * (s ^ 2)⁻¹ = K := by
      rw [hsq]; field_simp
    rw [hR]
    nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg B), norm_nonneg B, mul_nonneg (norm_nonneg v) (norm_nonneg B)]
  · -- m = 3
    rw [hsplit 3 (by norm_num)]
    have h := hbil 3
    have h2 := mx_id_norm_two 2 le_rfl v
    have h3 := mx_id_norm_two 3 (by norm_num) v
    generalize hX : ‖iteratedFDeriv ℝ 3 (fun y : Pos => ‖y‖ ^ 2) v‖ = X at h ⊢
    norm_num [Finset.sum_range_succ, norm_iteratedFDeriv_zero, h2, h3, Nat.choose] at h
    have : 0 ≤ K * (a ^ 2 + ‖v‖ ^ 2) * (s ^ 3)⁻¹ := by positivity
    nlinarith [norm_nonneg B]


/-- `1 + k F` for a symbol `F` and a constant `k ≥ 0`. -/
theorem mx_Sym_one_add {C a k : ℝ} {F : Pos → ℝ} (hk : 0 ≤ k) (hF : mx_Sym C a F) :
    mx_Sym (max 1 C) a (fun v => 1 + k * F v) := by
  obtain ⟨hC, hFs, hFp, hFd⟩ := hF
  have hFk : ContDiff ℝ (⊤ : ℕ∞) (fun v => k * F v) := contDiff_const.mul hFs
  have hpos : ∀ v, 0 < 1 + k * F v := fun v =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk (hFp v).le)
  have hCnn : 0 ≤ max 1 C := le_trans zero_le_one (le_max_left 1 C)
  refine ⟨hCnn, contDiff_const.add hFk, hpos, fun v m hm => ?_⟩
  have hkF : 0 ≤ k * F v := mul_nonneg hk (hFp v).le
  rcases Nat.eq_zero_or_pos m with rfl | hpos'
  · simp only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one]
    rw [Real.norm_of_nonneg (hpos v).le]
    have h2 : 1 ≤ max 1 C := le_max_left _ _
    nlinarith [mul_nonneg hkF (sub_nonneg.2 h2)]
  · have hsplit : iteratedFDeriv ℝ m (fun v : Pos => 1 + k * F v) v = k • iteratedFDeriv ℝ m F v := by
      rw [show (fun v : Pos => 1 + k * F v) = (fun _ : Pos => (1 : ℝ)) + (fun v => k * F v) from rfl,
        iteratedFDeriv_add_apply (contDiffAt_const) (mx_contDiffAt_nat hFk m v),
        iteratedFDeriv_const_of_ne hpos'.ne', Pi.zero_apply, zero_add,
        show (fun v : Pos => k * F v) = k • F from rfl,
        iteratedFDeriv_const_smul_apply (mx_contDiffAt_nat hFs m v)]
    rw [hsplit, norm_smul, Real.norm_of_nonneg hk]
    have hX := hFd v m hm
    have hM : 0 ≤ (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by positivity
    have h1 : C ≤ max 1 C := le_max_right _ _
    have h2 : 1 ≤ max 1 C := le_max_left _ _
    have e1 : (k * F v) * C ≤ (k * F v) * max 1 C := mul_le_mul_of_nonneg_left h1 hkF
    have e2 : (k * F v) * max 1 C ≤ (1 + k * F v) * max 1 C :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc k * ‖iteratedFDeriv ℝ m F v‖ ≤ k * (C * F v * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹) :=
          mul_le_mul_of_nonneg_left hX hk
      _ = (k * F v) * C * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ := by ring
      _ ≤ (k * F v) * max 1 C * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right e1 hM
      _ ≤ (1 + k * F v) * max 1 C * (√(a ^ 2 + ‖v‖ ^ 2) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right e2 hM
      _ = _ := by ring

end ChaosF.Proofs
