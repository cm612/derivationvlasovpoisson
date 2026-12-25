module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Reference bounds and small scales for the capacity estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set

variable {N : ℕ}

/-- The reference path stays in a box of size `N³` for the positions and `2N²` for the velocities on `[0,t]`. -/
lemma lngC_cap_bar_box {T pad Cv : ℝ} {f : ℝ → Phase → ℝ}
    (hEC : ∀ x ∈ paddedWindow T pad, ∀ z : Pos, ‖E f x z‖ ≤ Cv) (hCv0 : 0 < Cv) (_hp : 0 < pad)
    (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    (hbox : ∀ i, ‖D.γ 0 i‖ ≤ (N : ℝ) ^ 2) (hCv : Cv ≤ (N : ℝ) ^ 2) (hN3 : (3 : ℝ) ≤ N)
    {t : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin N) :
    ∀ u ∈ Icc 0 t, ‖(D.bar u j).1‖ ≤ (N : ℝ) ^ 3 ∧ ‖(D.bar u j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
  have hz := lngB_bar_zero D hD hpad j
  have h0 : ‖D.γ 0 j‖ ≤ (N : ℝ) ^ 2 := hbox j
  have hEb : ∀ v ∈ Icc 0 t, ‖E f (D.t₀ + v) (D.bar v j).1‖ ≤ Cv := fun v hv =>
    hEC _ (lngB_shift_mem D hD hpad ⟨hv.1, hv.2.trans ht⟩) _
  have hd2 : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun v => (D.bar v j).2)
      (E f (D.t₀ + x) (D.bar x j).1) (Icc 0 t) x := fun x hx =>
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x
      (lngB_bar_deriv D hD hpad j ⟨hx.1, hx.2.trans ht⟩)).hasDerivWithinAt
  have hv2 : ∀ y ∈ Icc 0 t, ‖(D.bar y j).2 - (D.bar 0 j).2‖ ≤ Cv * ‖y - 0‖ := fun y hy =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => (D.bar v j).2)
      (f' := fun x => E f (D.t₀ + x) (D.bar x j).1) (s := Icc 0 t) hd2 hEb (convex_Icc 0 t)
      ⟨le_rfl, ht0⟩ hy
  have hy1 : ∀ y ∈ Icc 0 t, ‖y - 0‖ ≤ 1 := fun y hy => by
    rw [sub_zero, Real.norm_of_nonneg hy.1]; linarith [hy.2]
  have hb2 : ∀ y ∈ Icc 0 t, ‖(D.bar y j).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    intro y hy
    have h1 := hv2 y hy
    have h2 := norm_sub_norm_le (D.bar y j).2 (D.bar 0 j).2
    have h3 : Cv * ‖y - 0‖ ≤ Cv := mul_le_of_le_one_right hCv0.le (hy1 y hy)
    have h4 : ‖(D.bar 0 j).2‖ ≤ (N : ℝ) ^ 2 := by
      rw [hz]; exact (norm_snd_le _).trans h0
    linarith
  have hd1 : ∀ x ∈ Icc 0 t, HasDerivWithinAt (fun v => (D.bar v j).1) ((D.bar x j).2) (Icc 0 t) x :=
    fun x hx => ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x
      (lngB_bar_deriv D hD hpad j ⟨hx.1, hx.2.trans ht⟩)).hasDerivWithinAt
  intro y hy
  have hv1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => (D.bar v j).1)
    (f' := fun x => (D.bar x j).2) (s := Icc 0 t) hd1 hb2 (convex_Icc 0 t) ⟨le_rfl, ht0⟩ hy
  have hy' := hy1 y hy
  have hA : 2 * (N : ℝ) ^ 2 * ‖y - 0‖ ≤ 2 * (N : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity) hy'
  have hB : ‖(D.bar 0 j).1‖ ≤ (N : ℝ) ^ 2 := by
    rw [hz]; exact (norm_fst_le _).trans h0
  have h1 : ‖(D.bar y j).1‖ ≤ ‖(D.bar y j).1 - (D.bar 0 j).1‖ + ‖(D.bar 0 j).1‖ := by
    linarith [norm_sub_norm_le (D.bar y j).1 (D.bar 0 j).1]
  have hN3' : 3 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    nlinarith
  refine ⟨?_, hb2 y hy⟩
  nlinarith

theorem lngC_cap_small (Cf pad : ℝ) (hp : 0 < pad) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (3 : ℝ) ≤ N ∧ |Cf| + 1 ≤ (N : ℝ) ^ 2 ∧
      2 * sc xT N < pad ∧ 2 * sc xT N ≤ 1 ∧
      8 * ((|Cf| + 1) * (2 * sc xT N)) ≤ sc xr N / 4 ∧
      16 * (100 * logScale N) * (2 * sc xf N) ≤ (sc xr N / 4) / 8 := by
  let K := 102400 + 64 * (|Cf| + 1)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨N₁, h₁⟩ := cap_small_power (-xT) (min (pad / 4) (1 / 2))
    (by norm_num [xT, eta]) (lt_min (by positivity) (by norm_num))
  obtain ⟨N₂, h₂⟩ := pth_log_small K (1 / 100) 1 (by norm_num)
  obtain ⟨N₃, h₃⟩ := lp_absorb (|Cf| + 1) 2 (by norm_num)
  refine ⟨N₁ + N₂ + N₃ + 3, ?_⟩
  intro N hN
  have hN₃ : 3 ≤ N := by omega
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn
  have hl := st_logScale_one (show 2 ≤ N by omega)
  have hsmall : sc xT N ≤ min (pad / 4) (1 / 2) := by
    simpa only [sc, neg_neg] using h₁ N (by omega)
  have hscale : K * logScale N ≤ sc (1 / 100) N := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (1 / 100 : ℝ))).mp (h₂ N (by omega))
    rw [pow_one] at h
    exact h.trans (mul_le_of_le_one_left (Real.rpow_nonneg hn₀.le _) (by norm_num))
  have hCf : 64 * (|Cf| + 1) ≤ sc (1 / 100) N :=
    (show 64 * (|Cf| + 1) ≤ K by unfold K; linarith).trans
      ((le_mul_of_one_le_right hK hl).trans hscale)
  have hlog : 102400 * logScale N ≤ sc (1 / 100) N :=
    (mul_le_mul_of_nonneg_right (show (102400 : ℝ) ≤ K by unfold K; linarith [abs_nonneg Cf])
      (zero_le_one.trans hl)).trans hscale
  refine ⟨by exact_mod_cast hN₃, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Real.rpow_two] using h₃ N (by omega)
  · linarith only [hsmall.trans (min_le_left _ _), hp]
  · linarith only [hsmall.trans (min_le_right _ _)]
  · have hpower : sc (1 / 100) N * sc xT N ≤ sc xr N := by
      rw [sc, sc, sc, ← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xT, xr, eta])
    linarith only [(mul_le_mul_of_nonneg_right hCf
      (show 0 ≤ sc xT N from Real.rpow_nonneg hn₀.le _)).trans hpower]
  · have hpower : sc (1 / 100) N * sc xf N ≤ sc xr N := by
      rw [sc, sc, sc, ← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [xf, xr, eta])
    linarith only [(mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ sc xf N from Real.rpow_nonneg hn₀.le _)).trans hpower]

end ChaosF.Proofs
