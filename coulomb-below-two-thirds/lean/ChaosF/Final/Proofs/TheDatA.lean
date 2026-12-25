module

public import RepulsiveChaos.Final.Example.DatumJets
public import ChaosF.Setting.Basic

/-! # The thermal datum, part A: derivative bounds of the exponent

`thermalWeight γ ψ = exp ∘ the_w γ ψ` with `the_w γ ψ z = -√(1+‖z.1‖²) - γ‖z.2‖²/2 + ψ z`.
* `the_sX`: `√(1+‖x‖²)` is `exN (1, (x,0))`; all its derivatives of order `≥ 1` are bounded (model `exS` argument);
* `the_q`: `γ‖v‖²/2`, derivatives of order `n ≥ 1` bounded by `K(1+‖z‖)` (bilinear bound);
* `the_exp_comp_bound`: derivatives of `exp ∘ w` with polynomially bounded derivatives of `w`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The linear map `z ↦ (0, (z.1, 0))`. -/
noncomputable def the_Lx : Phase →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp
    ((ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Pos Pos))

theorem the_Lx_apply (z : Phase) : the_Lx z = (0, (z.1, 0)) := by
  simp [the_Lx]

theorem the_Lx_norm_le : ‖the_Lx‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, the_Lx_apply]
  have h1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
  have h2 : ‖((0 : ℝ), (z.1, (0 : Pos)))‖ = ‖z.1‖ := by
    simp [Prod.norm_def, norm_nonneg]
  rw [h2]
  exact h1

/-- `√(1+‖x‖²)` as a function of the phase variable. -/
noncomputable def the_sX (z : Phase) : ℝ := Real.sqrt (1 + ‖z.1‖ ^ 2)

theorem the_sX_eq (z : Phase) : the_sX z = exN ((1, (0 : Phase)) + the_Lx z) := by
  simp [the_sX, exN, the_Lx_apply]

theorem the_shift_ne (z : Phase) : (1, (0 : Phase)) + the_Lx z ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp [the_Lx_apply] at h1

theorem the_sX_contDiff : ContDiff ℝ ∞ the_sX := by
  have e : the_sX = fun z => exN ((1, (0 : Phase)) + the_Lx z) := funext the_sX_eq
  rw [e]
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hg : ContDiffAt ℝ ∞ exN ((1, (0 : Phase)) + the_Lx z) := contDiffAt_exN (the_shift_ne z)
  have hf : ContDiffAt ℝ ∞ (fun y => (1, (0 : Phase)) + the_Lx y) z :=
    (contDiff_const.add the_Lx.contDiff).contDiffAt
  exact ContDiffAt.comp (g := exN) z hg hf

theorem the_sX_one_le (z : Phase) : 1 ≤ the_sX z := by
  have h1 : Real.sqrt 1 ≤ Real.sqrt (1 + ‖z.1‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.1‖])
  simpa [the_sX] using h1

theorem the_norm_fst_le_sX (z : Phase) : ‖z.1‖ ≤ the_sX z := by
  have h1 : Real.sqrt (‖z.1‖ ^ 2) ≤ Real.sqrt (1 + ‖z.1‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

theorem the_sX_iteratedFDeriv_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j the_sX z‖ ≤ C := by
  obtain ⟨C, hC⟩ := exN_iteratedFDeriv_ge j hj
  refine ⟨C, fun z => ?_⟩
  set s : Set (ℝ × Phase) := (fun w : ℝ × Phase => (1, (0 : Phase)) + w) ⁻¹' {0}ᶜ with hs_def
  have hsO : IsOpen s := isOpen_compl_singleton.preimage (continuous_const.add continuous_id)
  have hF : ContDiffOn ℝ ∞ (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) s := by
    intro w hw
    have hw' : (1, (0 : Phase)) + w ≠ 0 := hw
    exact ((contDiffAt_exN hw').comp w (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
  have hpre : the_Lx ⁻¹' s = univ := by
    ext y
    simp only [hs_def, Set.mem_preimage, Set.mem_univ, iff_true, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact the_shift_ne y
  have hxs : the_Lx z ∈ s := the_shift_ne z
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right the_Lx hF hsO.uniqueDiffOn
    (by rw [hpre]; exact uniqueDiffOn_univ) hxs (i := j) (by exact_mod_cast le_top)
  have e : the_sX = (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) ∘ the_Lx :=
    funext fun y => the_sX_eq y
  have hL : iteratedFDeriv ℝ j the_sX z
      = (iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (the_Lx z)).compContinuousLinearMap
          (fun _ => the_Lx) := by
    rw [e, ← iteratedFDerivWithin_univ, ← hpre, hcomp, iteratedFDerivWithin_of_isOpen j hsO hxs]
  have hT : ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (the_Lx z)‖
      = ‖iteratedFDeriv ℝ j exN ((1, (0 : Phase)) + the_Lx z)‖ := by
    rw [iteratedFDeriv_comp_add_left]
  have hone : 1 ≤ ‖((1, (0 : Phase)) + the_Lx z)‖ := by
    have : (1, (0 : Phase)) + the_Lx z = (1, (z.1, (0 : Pos))) := by simp [the_Lx_apply]
    rw [this]
    exact (by simp : (1:ℝ) ≤ ‖((1 : ℝ), (z.1, (0 : Pos))).1‖).trans (norm_fst_le _)
  have hb := hC _ hone
  rw [hL]
  have hnorm := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (the_Lx z))
    (fun _ : Fin j => the_Lx)
  have hprod : ∏ _i : Fin j, ‖the_Lx‖ ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) the_Lx_norm_le
  calc _ ≤ _ := hnorm
    _ ≤ ‖iteratedFDeriv ℝ j (fun w : ℝ × Phase => exN ((1, (0 : Phase)) + w)) (the_Lx z)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ j exN ((1, (0 : Phase)) + the_Lx z)‖ := by rw [mul_one, hT]
    _ ≤ C := hb

theorem the_sX_derivs_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j the_sX z‖ ≤ K * (1 + ‖z‖) := by
  obtain ⟨C, hC⟩ := the_sX_iteratedFDeriv_bound j hj
  refine ⟨max C 0, fun z => ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  calc ‖iteratedFDeriv ℝ j the_sX z‖ ≤ C := hC z
    _ ≤ max C 0 := le_max_left _ _
    _ ≤ max C 0 * (1 + ‖z‖) := le_mul_of_one_le_right (le_max_right _ _) h1

/-- The quadratic part `γ‖v‖²/2`. -/
noncomputable def the_q (γ : ℝ) (z : Phase) : ℝ := γ * ‖z.2‖ ^ 2 / 2

theorem the_snd_iter_zero (i : ℕ) (hi : 2 ≤ i) : iteratedFDeriv ℝ i (fun z : Phase => z.2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 + 1 := ⟨i - 2, by omega⟩
  have hd : fderiv ℝ (fun z : Phase => z.2) = fun _ => ContinuousLinearMap.snd ℝ Pos Pos :=
    funext fun z => (ContinuousLinearMap.snd ℝ Pos Pos).fderiv
  funext z
  ext m
  rw [iteratedFDeriv_succ_apply_right, hd]
  simp [iteratedFDeriv_const_of_ne]


theorem the_q_contDiff (γ : ℝ) : ContDiff ℝ ∞ (the_q γ) := by
  have h : ContDiff ℝ ∞ (fun z : Phase => ‖z.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  unfold the_q
  exact ContDiff.div_const (ContDiff.mul contDiff_const h) 2

theorem the_innerSL_self (v : Pos) : (innerSL ℝ v) v = ‖v‖ ^ 2 := by
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

theorem the_q_derivs_bound (γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ n (the_q γ) z‖ ≤ K * (1 + ‖z‖) := by
  set B : Pos →L[ℝ] Pos →L[ℝ] ℝ := (γ / 2) • innerSL ℝ with hB
  have key2 : ∀ v : Pos, B v v = γ / 2 * ‖v‖ ^ 2 := fun v => by
    simp only [hB]
    rw [smul_apply, smul_apply, the_innerSL_self, smul_eq_mul]
  have hfun : the_q γ = fun z : Phase => B z.2 z.2 := funext fun z => by
    rw [key2]
    simp only [the_q]
    ring
  have hsnd : ContDiff ℝ ∞ (fun z : Phase => z.2) := contDiff_snd
  have hD0 : ∀ z : Phase, ‖iteratedFDeriv ℝ 0 (fun z : Phase => z.2) z‖ ≤ 1 + ‖z‖ := fun z => by
    rw [norm_iteratedFDeriv_zero]
    linarith [norm_snd_le z, norm_nonneg z]
  have hD1 : ∀ z : Phase, ‖iteratedFDeriv ℝ 1 (fun z : Phase => z.2) z‖ ≤ 1 := fun z => by
    rw [norm_iteratedFDeriv_one]
    have : fderiv ℝ (fun z : Phase => z.2) z = ContinuousLinearMap.snd ℝ Pos Pos :=
      (ContinuousLinearMap.snd ℝ Pos Pos).fderiv
    rw [this]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => by
      simpa using norm_snd_le w)
  have hD2 : ∀ (z : Phase) (i : ℕ), 2 ≤ i → ‖iteratedFDeriv ℝ i (fun z : Phase => z.2) z‖ = 0 :=
    fun z i hi => by rw [the_snd_iter_zero i hi]; simp
  have key : ∀ z : Phase, ‖iteratedFDeriv ℝ n (fun z : Phase => B z.2 z.2) z‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun z : Phase => z.2) z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun z : Phase => z.2) z‖ := fun z =>
    B.norm_iteratedFDeriv_le_of_bilinear hsnd hsnd z (by exact_mod_cast le_top)
  rw [hfun]
  refine ⟨‖B‖ * 2 + 1, fun z => ?_⟩
  have hBn : 0 ≤ ‖B‖ := by positivity
  have hz1 : (0 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  refine (key z).trans ?_
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · have h0 := hD0 z
      have h1 := hD1 z
      have n0 : 0 ≤ ‖iteratedFDeriv ℝ 0 (fun z : Phase => z.2) z‖ := norm_nonneg _
      have n1 : 0 ≤ ‖iteratedFDeriv ℝ 1 (fun z : Phase => z.2) z‖ := norm_nonneg _
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one, Nat.cast_zero]
      generalize ‖iteratedFDeriv ℝ 0 (fun z : Phase => z.2) z‖ = a at h0 n0 ⊢
      generalize ‖iteratedFDeriv ℝ 1 (fun z : Phase => z.2) z‖ = b at h1 n1 ⊢
      have hab : a * b ≤ 1 + ‖z‖ := by nlinarith
      nlinarith [mul_nonneg hBn n0, mul_nonneg hBn n1]
    · have h1 := hD1 z
      have n1 : 0 ≤ ‖iteratedFDeriv ℝ 1 (fun z : Phase => z.2) z‖ := norm_nonneg _
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
        hD2 z 2 le_rfl, mul_zero, zero_mul, add_zero, zero_add]
      generalize ‖iteratedFDeriv ℝ 1 (fun z : Phase => z.2) z‖ = b at h1 n1 ⊢
      have hbb : b * b ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hbb hBn, mul_nonneg hBn (norm_nonneg z)]
  · have hz : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun z : Phase => z.2) z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun z : Phase => z.2) z‖ = 0 := by
      intro i hi
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · rw [hD2 z (n - i) (by omega)]; ring
      · rw [hD2 z i hi2]; ring
    rw [Finset.sum_eq_zero hz]
    nlinarith [norm_nonneg z]

/-- The exponent `w = -√(1+|x|²) - γ|v|²/2 + ψ` of the thermal weight. -/
noncomputable def the_w (γ : ℝ) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  -the_sX z - the_q γ z + ψ z

theorem the_iter_add_le (n : ℕ) (f g : Phase → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Phase) :
    ‖iteratedFDeriv ℝ n (f + g) z‖ ≤ ‖iteratedFDeriv ℝ n f z‖ + ‖iteratedFDeriv ℝ n g z‖ := by
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_add_le _ _

theorem the_iter_sub_le (n : ℕ) (f g : Phase → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Phase) :
    ‖iteratedFDeriv ℝ n (f - g) z‖ ≤ ‖iteratedFDeriv ℝ n f z‖ + ‖iteratedFDeriv ℝ n g z‖ := by
  rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_sub_le _ _

theorem the_w_derivs_bound (γ : ℝ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ n (the_w γ ψ) z‖ ≤ K * (1 + ‖z‖) := by
  obtain ⟨Bψ, hBψ⟩ := hψ' n
  obtain ⟨Ks, hKs⟩ := the_sX_derivs_bound n hn
  obtain ⟨Kq, hKq⟩ := the_q_derivs_bound γ n hn
  have hsX : ContDiff ℝ ∞ (fun z => -the_sX z) := the_sX_contDiff.neg
  have hq := the_q_contDiff γ
  have hw : the_w γ ψ = ((fun z => -the_sX z) - the_q γ) + ψ := rfl
  have hneg : ∀ z, ‖iteratedFDeriv ℝ n (fun z => -the_sX z) z‖ = ‖iteratedFDeriv ℝ n the_sX z‖ := by
    intro z
    have : (fun z => -the_sX z) = -the_sX := rfl
    rw [this, iteratedFDeriv_neg_apply, norm_neg]
  refine ⟨|Ks| + |Kq| + |Bψ|, fun z => ?_⟩
  have hz1 : (0 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hz1' : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h1 := the_iter_sub_le n (fun z => -the_sX z) (the_q γ) hsX hq z
  rw [hneg z] at h1
  have h2 := the_iter_add_le n ((fun z => -the_sX z) - the_q γ) ψ (hsX.sub hq) hψ z
  rw [hw]
  refine h2.trans ?_
  have hA := hKs z
  have hQ := hKq z
  have hB := hBψ z
  have e1 : Ks * (1 + ‖z‖) ≤ |Ks| * (1 + ‖z‖) := mul_le_mul_of_nonneg_right (le_abs_self _) hz1
  have e2 : Kq * (1 + ‖z‖) ≤ |Kq| * (1 + ‖z‖) := mul_le_mul_of_nonneg_right (le_abs_self _) hz1
  have e3 : Bψ ≤ |Bψ| * (1 + ‖z‖) := by nlinarith [abs_nonneg Bψ, le_abs_self Bψ]
  nlinarith [abs_nonneg Ks, abs_nonneg Kq, abs_nonneg Bψ]


theorem the_exp_comp_bound {w : Phase → ℝ} (hw : ContDiff ℝ ∞ w) (m j : ℕ) (hj : j ≤ m) (K : ℝ) (hK : 0 ≤ K)
    (hDi : ∀ i, 1 ≤ i → i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i w z‖ ≤ K * (1 + ‖z‖)) (z : Phase) :
    ‖iteratedFDeriv ℝ j (Real.exp ∘ w) z‖
      ≤ (j.factorial : ℝ) * Real.exp (w z) * (max K 1 * (1 + ‖z‖)) ^ j := by
  have hD1 : 1 ≤ max K 1 * (1 + ‖z‖) := by
    have h1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
    nlinarith [norm_nonneg z]
  have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp) (f := w)
    (n := j) (N := ∞) (t := univ) (subset_univ _) uniqueDiffOn_univ
    Real.contDiff_exp.contDiffOn hw (by exact_mod_cast le_top) z
    (C := Real.exp (w z)) (D := max K 1 * (1 + ‖z‖))
    (by
      intro i _
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
        Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
    (by
      intro i h1 h2
      have hi := hDi i h1 (h2.trans hj) z
      have hle : K * (1 + ‖z‖) ≤ max K 1 * (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [norm_nonneg z])
      exact (hi.trans hle).trans (le_self_pow₀ hD1 (by omega)))
  exact key

theorem the_exp_neg_le_poly (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (1 + u) ^ m * Real.exp (-u) ≤ ((m : ℝ) + 1) ^ m := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set b : ℝ := 1 + u / ((m : ℝ) + 1) with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ u / ((m : ℝ) + 1) := by positivity
    linarith
  have hbexp : b ^ m ≤ Real.exp u := by
    have h1 : b ≤ Real.exp (u / ((m : ℝ) + 1)) := by
      have := Real.add_one_le_exp (u / ((m : ℝ) + 1))
      linarith
    have h2 : b ^ (m + 1) ≤ Real.exp u := by
      calc b ^ (m + 1) ≤ (Real.exp (u / ((m : ℝ) + 1))) ^ (m + 1) :=
            pow_le_pow_left₀ (by linarith) h1 (m + 1)
        _ = Real.exp u := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          field_simp
    calc b ^ m ≤ b ^ (m + 1) := pow_le_pow_right₀ hb1 (by omega)
      _ ≤ Real.exp u := h2
  have hab : 1 + u ≤ ((m : ℝ) + 1) * b := by
    have : ((m : ℝ) + 1) * b = (m : ℝ) + 1 + u := by
      rw [hb]; field_simp
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hpow : (1 + u) ^ m ≤ ((m : ℝ) + 1) ^ m * b ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hab m
  have hinv : b ^ m * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
    exact hbexp
  calc (1 + u) ^ m * Real.exp (-u) ≤ (((m : ℝ) + 1) ^ m * b ^ m) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = ((m : ℝ) + 1) ^ m * (b ^ m * Real.exp (-u)) := by ring
    _ ≤ ((m : ℝ) + 1) ^ m * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = ((m : ℝ) + 1) ^ m := mul_one _

theorem the_poly_gauss (γ : ℝ) (hγ : 0 < γ) (m : ℕ) : ∃ C : ℝ, ∀ z : Phase,
    (1 + ‖z‖) ^ m * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2) ≤ C * Real.exp (-(1 / 4) * ‖z‖) := by
  refine ⟨4 ^ m * ((m : ℝ) + 1) ^ m * Real.exp (1 / (8 * γ)), fun z => ?_⟩
  have hx : 0 ≤ ‖z.1‖ := norm_nonneg _
  have hr : 0 ≤ ‖z.2‖ := norm_nonneg _
  have hzn : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right hr) (le_add_of_nonneg_left hx)
  set v : ℝ := (‖z.1‖ + ‖z.2‖) / 4 with hv_def
  have hv : 0 ≤ v := by positivity
  have hA : 1 + ‖z‖ ≤ 4 * (1 + v) := by rw [hv_def]; linarith
  have hpow : (1 + ‖z‖) ^ m ≤ 4 ^ m * (1 + v) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hA m
  have hE : -‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2 ≤ -(2 * v) + 1 / (8 * γ) := by
    have key : ‖z.2‖ / 2 - γ * ‖z.2‖ ^ 2 / 2 ≤ 1 / (8 * γ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - 2 * γ * ‖z.2‖)]
    rw [hv_def]
    linarith
  have hexp : Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2)
      ≤ Real.exp (1 / (8 * γ)) * (Real.exp (-v) * Real.exp (-v)) := by
    have e1 : Real.exp (-(2 * v) + 1 / (8 * γ)) = Real.exp (1 / (8 * γ)) * (Real.exp (-v) * Real.exp (-v)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← e1]
    exact Real.exp_le_exp.2 hE
  have hP := the_exp_neg_le_poly m v hv
  have hv' : Real.exp (-v) ≤ Real.exp (-(1 / 4) * ‖z‖) :=
    Real.exp_le_exp.2 (by rw [hv_def]; linarith)
  have hc0 : 0 < Real.exp (1 / (8 * γ)) := Real.exp_pos _
  calc (1 + ‖z‖) ^ m * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2)
      ≤ (4 ^ m * (1 + v) ^ m) * (Real.exp (1 / (8 * γ)) * (Real.exp (-v) * Real.exp (-v))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = (4 ^ m * Real.exp (1 / (8 * γ))) * ((1 + v) ^ m * Real.exp (-v)) * Real.exp (-v) := by ring
    _ ≤ (4 ^ m * Real.exp (1 / (8 * γ))) * ((m : ℝ) + 1) ^ m * Real.exp (-v) := by
        have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 4 ^ m * Real.exp (1 / (8 * γ)))
        nlinarith [this, Real.exp_pos (-v)]
    _ ≤ (4 ^ m * Real.exp (1 / (8 * γ))) * ((m : ℝ) + 1) ^ m * Real.exp (-(1 / 4) * ‖z‖) :=
        mul_le_mul_of_nonneg_left hv' (by positivity)
    _ = 4 ^ m * ((m : ℝ) + 1) ^ m * Real.exp (1 / (8 * γ)) * Real.exp (-(1 / 4) * ‖z‖) := by ring

theorem the_w_decay (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) (m : ℕ) :
    ∃ C : ℝ, ∀ j ≤ m, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (Real.exp ∘ the_w γ ψ) z‖ ≤ C * Real.exp (-(1 / 4) * ‖z‖) := by
  obtain ⟨B0, hB0⟩ := hψ' 0
  have hwC : ContDiff ℝ ∞ (the_w γ ψ) :=
    ((the_sX_contDiff.neg).sub (the_q_contDiff γ)).add hψ
  have hK : ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ (1 ≤ n → ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (the_w γ ψ) z‖ ≤ K * (1 + ‖z‖)) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨K, hKb⟩ := the_w_derivs_bound γ ψ hψ hψ' n hn
      refine ⟨|K|, abs_nonneg _, fun _ z => (hKb z).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith [norm_nonneg z])
    · exact ⟨0, le_rfl, fun h => absurd h hn⟩
  choose Kf hK0 hKf using hK
  set KM : ℝ := ∑ i ∈ Finset.range (m + 1), Kf i with hKM
  have hKM0 : 0 ≤ KM := Finset.sum_nonneg (fun i _ => hK0 i)
  have hKi : ∀ i, 1 ≤ i → i ≤ m → ∀ z : Phase,
      ‖iteratedFDeriv ℝ i (the_w γ ψ) z‖ ≤ KM * (1 + ‖z‖) := by
    intro i h1 hm z
    have hsing : Kf i ≤ KM :=
      Finset.single_le_sum (f := Kf) (fun k _ => hK0 k) (Finset.mem_range.2 (by omega))
    exact (hKf i h1 z).trans (mul_le_mul_of_nonneg_right hsing (by linarith [norm_nonneg z]))
  obtain ⟨C, hC⟩ := the_poly_gauss γ hγ m
  refine ⟨(m.factorial : ℝ) * Real.exp B0 * (max KM 1) ^ m * C, fun j hj z => ?_⟩
  have hbase := the_exp_comp_bound hwC m j hj KM hKM0 hKi z
  have hw_le : the_w γ ψ z ≤ B0 + (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2) := by
    have h1 := the_norm_fst_le_sX z
    have h2 : ψ z ≤ B0 := (le_abs_self _).trans ((by simpa [norm_iteratedFDeriv_zero] using hB0 z :
      ‖ψ z‖ ≤ B0))
    have h3 : the_q γ z = γ * ‖z.2‖ ^ 2 / 2 := rfl
    simp only [the_w]
    rw [h3]
    linarith
  have hexpw : Real.exp (the_w γ ψ z) ≤ Real.exp B0 * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hge1 : 1 ≤ max KM 1 * (1 + ‖z‖) := by
    have h1 : (1 : ℝ) ≤ max KM 1 := le_max_right _ _
    nlinarith [norm_nonneg z]
  have hA1 : (j.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  have hA3 : (max KM 1 * (1 + ‖z‖)) ^ j ≤ (max KM 1) ^ m * (1 + ‖z‖) ^ m := by
    calc (max KM 1 * (1 + ‖z‖)) ^ j ≤ (max KM 1 * (1 + ‖z‖)) ^ m := pow_le_pow_right₀ hge1 hj
      _ = (max KM 1) ^ m * (1 + ‖z‖) ^ m := mul_pow _ _ _
  have hmain : (j.factorial : ℝ) * Real.exp (the_w γ ψ z) * (max KM 1 * (1 + ‖z‖)) ^ j
      ≤ (m.factorial : ℝ) * (Real.exp B0 * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2))
          * ((max KM 1) ^ m * (1 + ‖z‖) ^ m) := by
    apply mul_le_mul (mul_le_mul hA1 hexpw (Real.exp_pos _).le (Nat.cast_nonneg _)) hA3
      (by positivity) (by positivity)
  refine hbase.trans (hmain.trans ?_)
  have hCz := hC z
  calc (m.factorial : ℝ) * (Real.exp B0 * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2))
          * ((max KM 1) ^ m * (1 + ‖z‖) ^ m)
      = (m.factorial : ℝ) * Real.exp B0 * (max KM 1) ^ m
          * ((1 + ‖z‖) ^ m * Real.exp (-‖z.1‖ - γ * ‖z.2‖ ^ 2 / 2)) := by ring
    _ ≤ (m.factorial : ℝ) * Real.exp B0 * (max KM 1) ^ m
          * (C * Real.exp (-(1 / 4) * ‖z‖)) :=
        mul_le_mul_of_nonneg_left hCz (by positivity)
    _ = (m.factorial : ℝ) * Real.exp B0 * (max KM 1) ^ m * C * Real.exp (-(1 / 4) * ‖z‖) := by ring


end ChaosF.Proofs
