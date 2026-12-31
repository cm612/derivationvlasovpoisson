module

public import RieszChaos.ProofsB.MaxwellLayer.MxrB1
public import RieszChaos.ProofsB.FlatVlasovFrame

/-! # A Maxwell profile is flat at time zero (`mxr_flat`)

The logarithm of `f_0` has polynomially bounded phase derivatives of every order (`mxr_log0_jet`),
so the derivatives of `f_0 = exp (log f_0)` are bounded by `f_0` times a polynomial, and the
Schwartz bound turns this into the fractional bound `A f_0^(1-ℓ)` of `FlatProfile`. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- Polynomial bounds of orders `1..n` for `log f_0`, with one common exponent and constant. -/
theorem mxr_log0_upto {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ z : Phase,
      ‖iteratedFDeriv ℝ i (fun w => Real.log (f 0 w)) z‖ ≤ (C * japaneseBracket z ^ k) ^ i := by
  choose kf Kf hKf hf using fun j => mxr_log0_jet h j
  refine ⟨∑ i ∈ Finset.range (n + 1), kf i, (∑ i ∈ Finset.range (n + 1), Kf i) + 1, by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), Kf i :=
      Finset.sum_nonneg fun i _ => hKf i
    linarith, ?_⟩
  intro i hi1 hin z
  have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hk : kf i ≤ ∑ j ∈ Finset.range (n + 1), kf j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) hmem
  have hK : Kf i ≤ ∑ j ∈ Finset.range (n + 1), Kf j :=
    Finset.single_le_sum (fun j _ => hKf j) hmem
  have hb := one_le_japaneseBracket z
  have hz : japaneseBracket z ^ kf i ≤ japaneseBracket z ^ (∑ j ∈ Finset.range (n + 1), kf j) :=
    pow_le_pow_right₀ hb hk
  have hK0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), Kf j := Finset.sum_nonneg fun j _ => hKf j
  have hpow : (1 : ℝ) ≤ japaneseBracket z ^ (∑ j ∈ Finset.range (n + 1), kf j) := one_le_pow₀ hb
  set C := (∑ i ∈ Finset.range (n + 1), Kf i) + 1 with hCdef
  set k := ∑ j ∈ Finset.range (n + 1), kf j with hkdef
  have h1 : ‖iteratedFDeriv ℝ i (fun w => Real.log (f 0 w)) z‖ ≤ C * japaneseBracket z ^ k := by
    calc _ ≤ Kf i * japaneseBracket z ^ kf i := hf i z
      _ ≤ (∑ j ∈ Finset.range (n + 1), Kf j) * japaneseBracket z ^ k := by
          exact mul_le_mul hK hz (by positivity) hK0
      _ ≤ C * japaneseBracket z ^ k := by
          rw [hCdef]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hCb : 1 ≤ C * japaneseBracket z ^ k := by
    have : (1 : ℝ) ≤ C := by linarith
    nlinarith
  calc _ ≤ C * japaneseBracket z ^ k := h1
    _ ≤ (C * japaneseBracket z ^ k) ^ i := le_self_pow₀ hCb (by omega)

/-- The `n`-th derivative of `f_0` is bounded by a polynomial times `f_0` itself. -/
theorem mxr_dens_jets {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f 0) z‖ ≤ C * japaneseBracket z ^ k * f 0 z := by
  obtain ⟨k, C, hC1, H⟩ := mxr_log0_upto h n
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := mxt_initial_pos h
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (f 0) := h.schwartz.contDiff 0 h0
  have he : Real.exp ∘ (fun w => Real.log (f 0 w)) = f 0 :=
    funext fun w => Real.exp_log (hpos w)
  have hlogC : ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.log (f 0 w)) :=
    hsm.log (fun w => (hpos w).ne')
  refine ⟨k * n, (n.factorial : ℝ) * C ^ n, by positivity, fun z => ?_⟩
  have hexp : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j Real.exp (Real.log (f 0 z))‖ ≤ f 0 z := by
    intro j _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.exp_log (hpos z), Real.norm_eq_abs, abs_of_pos (hpos z)]
  have hd := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (g := Real.exp) (f := fun w => Real.log (f 0 w)) Real.contDiff_exp hlogC (by simp) z
    (C := f 0 z) (D := C * japaneseBracket z ^ k) hexp
    (fun i hi1 hin => H i hi1 hin z)
  rw [he, mul_pow, ← pow_mul] at hd
  exact hd.trans_eq (by ring)

/-- The derivatives of `f_0` are bounded by `A f_0^(1-ℓ)` for every `ℓ ∈ (0,1)` (`FlatProfile`). -/
theorem mxr_flat_bound {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (n : ℕ) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f 0) z‖ ≤ A * f 0 z ^ (1 - l) := by
  obtain ⟨k, C, hC, hD⟩ := mxr_dens_jets h n
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := mxt_initial_pos h
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / l)
  obtain ⟨M, hM, B⟩ := h.schwartz.bound 0 N
  refine ⟨C * M ^ l, by positivity, fun z => ?_⟩
  have hz := one_le_japaneseBracket z
  have hpz := hpos z
  have hb : japaneseBracket z ^ N * f 0 z ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpz] using B 0 h0 z
  have hbr : 0 ≤ japaneseBracket z := zero_le_one.trans hz
  have hL : japaneseBracket z ^ k * (f 0 z) ^ l ≤ M ^ l := by
    have h' := Real.rpow_le_rpow (by positivity) hb hl.le
    rw [Real.mul_rpow (pow_nonneg hbr _) hpz.le, ← Real.rpow_natCast_mul hbr] at h'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpz.le l)) h'
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz ((div_lt_iff₀ hl).mp hN).le
  refine (hD z).trans ?_
  calc
    _ = C * (japaneseBracket z ^ k * (f 0 z) ^ l) * (f 0 z) ^ (1 - l) := by
      rw [mul_assoc C, mul_assoc, mul_assoc (japaneseBracket z ^ k), ← Real.rpow_add hpz,
        show l + (1 - l) = 1 by ring, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) (by positivity)

/-- The density `f_0` of a Maxwell profile is a flat profile (`mxr_flat`). -/
theorem mxr_flat {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : FlatProfile 2 T f where
  hT := h.hT
  nonnegative := fun t ht z => (mxt_positive h t ht z).le
  classical := h.classical
  schwartz := h.schwartz
  initial_mass_one := h.initial_mass_one
  flat := fun n _ ell hl => by
    obtain ⟨A, hA, H⟩ := mxr_flat_bound h n hl.1 hl.2
    exact ⟨A, hA, fun z => H z⟩

end ProofsB.Mxw

end RieszChaos
