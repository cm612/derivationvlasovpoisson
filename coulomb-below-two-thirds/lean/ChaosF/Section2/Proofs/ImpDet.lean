module

public import ChaosF.Section2.Proofs.ImpGen
public import ChaosF.Section2.Proofs.ImpRows
public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: deterministic assembly of the impulse bounds (file ImpDet)

From the dyadic level bounds of the rows (`iu_Good`), the square-sum bounds and the near-field
remainder, `eib_family` produces `ExteriorImpulseBounds` with the explicit constant
`eib_const Λ Cn L K = (1802 (Λ+1) + Cn) L^(K+5)`, where `L = logScale N`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

/-- The constant of the impulse bounds. -/
noncomputable def eib_const (Λ Cn L : ℝ) (K : ℕ) : ℝ := (1802 * (Λ + 1) + Cn) * L ^ (K + 5)

lemma eib_L_ge_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have h4 : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have he : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    linarith
  unfold logScale RepulsiveChaos.logScale
  exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)

lemma eib_iu_n_le {N : ℕ} (hN : 2 ≤ N) : (iu_n N : ℝ) ≤ 30 * logScale N := by
  have hL := eib_L_ge_one hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogN : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hN0 (by linarith)
  have hb : Real.logb 2 N ≤ (29 / 20) * logScale N := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ logScale N)]
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * Real.logb 2 N by
    have : (0 : ℝ) ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N by omega))
    linarith)
  unfold iu_n
  linarith

/-- A point `a + t (b - a)` with `t ∈ [0,1]` lies in `uIcc a b`. -/
lemma eib_pt_uIcc {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : a + t * (b - a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- Dyadic pieces of the step only see the values of the integrand on `uIcc a b`. -/
lemma eib_id_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g g' : ℝ → V} {a b : ℝ} {m k : ℕ}
    (hk : k < 2 ^ m) (hg : ∀ u ∈ uIcc a b, g u = g' u) : id_int g a b m k = id_int g' a b m k := by
  unfold id_int
  have hw := iu_w_le hk
  have h0 : (0 : ℝ) ≤ (k : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
  have hx := eib_pt_uIcc (a := a) (b := b) h0 (le_trans (by
    have : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]) hw)
  have hy := eib_pt_uIcc (a := a) (b := b) (show 0 ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ m by positivity) hw
  apply intervalIntegral.integral_congr
  intro u hu
  exact hg u (uIcc_subset_uIcc hx hy hu)

/-- Transfer of `ExteriorImpulseBounds` along rows that agree on `uIcc a b`. -/
lemma eib_transfer {N : ℕ} {Λ h d a b : ℝ} {Y Y' : ℝ → Fin N → Pos}
    (hY : ∀ u ∈ uIcc a b, ∀ i, Y u i = Y' u i) (hE : ExteriorImpulseBounds Λ h d a b Y') :
    ExteriorImpulseBounds Λ h d a b Y := by
  obtain ⟨s, h1, h2, h3, R, h4, h5⟩ := hE
  refine ⟨s, ?_, h2, h3, R, h4, h5⟩
  intro i t ht
  have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc ht
  have e1 : ∫ u in a..t, ((t - u) / h) • Y u i = ∫ u in a..t, ((t - u) / h) • Y' u i :=
    intervalIntegral.integral_congr fun u hu => by
      simp only [hY u (hsub hu) i]
  have e2 : ∫ u in a..t, Y u i = ∫ u in a..t, Y' u i :=
    intervalIntegral.integral_congr fun u hu => by
      simp only [hY u (hsub hu) i]
  have := h1 i t ht
  unfold impulseVec at this ⊢
  simp only at this ⊢
  rw [e1, e2]
  exact this

lemma eib_one_le_pow {L : ℝ} (hL : 1 ≤ L) (k : ℕ) : 1 ≤ L ^ k := one_le_pow₀ hL

set_option maxHeartbeats 790000 in
/-- The dyadic-level bounds of the two families `Yd`, `Yr` give the impulse bounds of `Yd`. -/
theorem eib_family {N : ℕ} {a b h d Λ Cn M w Q : ℝ} {n K : ℕ} (Yd Yr : ℝ → Fin N → Pos)
    (hmd : ∀ i, Measurable (fun u => Yd u i)) (hmr : ∀ i, Measurable (fun u => Yr u i))
    (hMd : ∀ u i, ‖Yd u i‖ ≤ M) (hMr : ∀ u i, ‖Yr u i‖ ≤ M) (hM0 : 0 ≤ M)
    (hh : 0 < h) (hab : |b - a| ≤ h) (hd0 : 0 < d) (hΛ : 0 ≤ Λ) (hCn : 0 ≤ Cn)
    (hL : 1 ≤ logScale N) (hn : (n : ℝ) ≤ 30 * logScale N) (hp : 1 ≤ likelihoodScale N)
    (hq0 : 0 ≤ charge N)
    (hdl : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Yd u i) a b m k‖ ≤ Λ * (likelihoodScale N * charge N / d ^ 2) * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hdsq : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => Yd u i) a b m k‖ ^ 2 ≤ Λ * logScale N ^ 3 * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hrl : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Yr u i) a b m k‖ ≤ Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hw0 : 0 ≤ w) (hwM : M * (1 / 2 : ℝ) ^ n ≤ w) (hwr : w ≤ iv_r N)
    (hwd : w ≤ likelihoodScale N * charge N / d ^ 2) (hw3 : 2 * (N : ℝ) * w ^ 2 * h ≤ 1)
    (R : Finset (Fin N)) (hcard : (R.card : ℝ) ≤ Λ * logScale N ^ K * likelihoodScale N)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ (Λ * logScale N ^ K + Cn) * (h * (iv_r N + charge N / d ^ 2)))
    (hR : ∀ i ∉ R, ∫ u in uIoc a b, ‖Yd u i - Yr u i‖ ≤ Q) :
    ExteriorImpulseBounds (eib_const Λ Cn (logScale N) K) h d a b Yd := by
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hr0 : 0 ≤ iv_r N := by
    unfold iv_r ChaosF.scD
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hp0 _)
  have hX0 : 0 ≤ likelihoodScale N * charge N / d ^ 2 := div_nonneg (mul_nonneg hp0 hq0) (sq_nonneg _)
  have hT0 : 0 ≤ iv_r N + charge N / d ^ 2 := add_nonneg hr0 (div_nonneg hq0 (sq_nonneg _))
  have hL0 : 0 ≤ logScale N := by linarith
  set L := logScale N with hLdef
  clear_value L
  obtain ⟨Λ', hΛ'⟩ : ∃ x : ℝ, x = (1802 * (Λ + 1) + Cn) * L ^ (K + 5) := ⟨_, rfl⟩
  have hgoal : eib_const Λ Cn L K = Λ' := by rw [hΛ']; rfl
  rw [hgoal]
  have hP : 1 ≤ L ^ (K + 5) := one_le_pow₀ hL
  have hLK : L ^ K ≤ L ^ (K + 5) := pow_le_pow_right₀ hL (by omega)
  have hL5 : L ^ 5 ≤ L ^ (K + 5) := pow_le_pow_right₀ hL (by omega)
  have hC0 : 0 ≤ 1802 * (Λ + 1) + Cn := by linarith
  have hΛ'0 : 0 ≤ Λ' := by rw [hΛ']; exact mul_nonneg hC0 (by linarith)
  -- constant bounds used below
  have hA1 : Λ + 1 ≤ Λ' := by
    have h1 : Λ + 1 ≤ 1802 * (Λ + 1) + Cn := by linarith
    rw [hΛ']
    calc Λ + 1 ≤ (1802 * (Λ + 1) + Cn) := h1
      _ ≤ (1802 * (Λ + 1) + Cn) * L ^ (K + 5) := le_mul_of_one_le_right hC0 hP
  have hA2 : 1800 * Λ * L ^ 5 + 1 ≤ Λ' := by
    have h1 : Λ * L ^ 5 ≤ (Λ + 1) * L ^ (K + 5) := by
      have := mul_le_mul_of_nonneg_left hL5 hΛ
      nlinarith
    have h2 : (1800 * (Λ + 1) + 1) * L ^ (K + 5) ≥ 1800 * Λ * L ^ 5 + 1 := by
      nlinarith
    have h3 : (1800 * (Λ + 1) + 1) * L ^ (K + 5) ≤ Λ' := by
      rw [hΛ']
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hA3 : Λ * L ^ K ≤ Λ' := by
    have h1 : Λ * L ^ K ≤ Λ * L ^ (K + 5) := mul_le_mul_of_nonneg_left hLK hΛ
    have h2 : Λ * L ^ (K + 5) ≤ (1802 * (Λ + 1) + Cn) * L ^ (K + 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [hΛ']
    linarith
  -- square-sum bound for `Yr`
  have hrsq : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∑ i, ‖id_int (fun u => Yr u i) a b m k‖ ^ 2 ≤
      ((N : ℝ) * (Λ * iv_r N) ^ 2 * h) * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m h1 h2 k hk
    have hlen0 : 0 ≤ (1 / 2 : ℝ) ^ m * |b - a| := by positivity
    have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlen : (1 / 2 : ℝ) ^ m * |b - a| ≤ h := by
      nlinarith [abs_nonneg (b - a)]
    have hA0 : 0 ≤ (N : ℝ) * (Λ * iv_r N) ^ 2 := by positivity
    calc ∑ i, ‖id_int (fun u => Yr u i) a b m k‖ ^ 2
        ≤ ∑ _i : Fin N, (Λ * iv_r N * ((1 / 2 : ℝ) ^ m * |b - a|)) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hrl m h1 h2 k hk i) 2
      _ = ((N : ℝ) * (Λ * iv_r N) ^ 2 * ((1 / 2 : ℝ) ^ m * |b - a|)) * ((1 / 2 : ℝ) ^ m * |b - a|) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((N : ℝ) * (Λ * iv_r N) ^ 2 * ((1 / 2 : ℝ) ^ m * |b - a|)) * h :=
          mul_le_mul_of_nonneg_left hlen (mul_nonneg hA0 hlen0)
      _ = ((N : ℝ) * (Λ * iv_r N) ^ 2 * h) * ((1 / 2 : ℝ) ^ m * |b - a|) := by ring
  have hcd : 0 ≤ Λ * (likelihoodScale N * charge N / d ^ 2) := mul_nonneg hΛ hX0
  have hcr : 0 ≤ Λ * iv_r N := mul_nonneg hΛ hr0
  have hS2 : 0 ≤ Λ * L ^ 3 := mul_nonneg hΛ (pow_nonneg hL0 3)
  have hS2r : 0 ≤ (N : ℝ) * (Λ * iv_r N) ^ 2 * h := by positivity
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ig_gen Yd Yr hmd hmr hM0 hMd hMr a b h hh hab n hcd hcr hS2 hS2r hQ0
    hdl hdsq hrl hrsq R hR
  refine ⟨s, hs1, ?_, ?_, R, hcard.trans ?_, ?_⟩
  · -- pointwise bound for the rows
    intro i
    have hMh : M * (1 / 2 : ℝ) ^ n * h ≤ w * h := mul_le_mul_of_nonneg_right hwM hh.le
    have hXh : 0 ≤ (likelihoodScale N * charge N / d ^ 2) * h := mul_nonneg hX0 hh.le
    have e : likelihoodScale N * charge N * h / d ^ 2 = (likelihoodScale N * charge N / d ^ 2) * h := by
      ring
    rw [e]
    have hwh : w * h ≤ (likelihoodScale N * charge N / d ^ 2) * h := mul_le_mul_of_nonneg_right hwd hh.le
    calc s i ≤ Λ * (likelihoodScale N * charge N / d ^ 2) * h + M * (1 / 2 : ℝ) ^ n * h := hs2 i
      _ ≤ Λ * ((likelihoodScale N * charge N / d ^ 2) * h) + (likelihoodScale N * charge N / d ^ 2) * h := by
          nlinarith
      _ = (Λ + 1) * ((likelihoodScale N * charge N / d ^ 2) * h) := by ring
      _ ≤ Λ' * ((likelihoodScale N * charge N / d ^ 2) * h) :=
          mul_le_mul_of_nonneg_right hA1 hXh
  · -- square sum
    have hn2 : (n : ℝ) ^ 2 ≤ (30 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    have hMw : (M * (1 / 2 : ℝ) ^ n * h) ^ 2 ≤ (w * h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hwM hh.le) 2
    have hsq : 2 * (n : ℝ) ^ 2 * (Λ * L ^ 3) * h ≤ 1800 * Λ * L ^ 5 * h := by
      have : 2 * (n : ℝ) ^ 2 * (Λ * L ^ 3) ≤ 2 * (30 * L) ^ 2 * (Λ * L ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    have htail : 2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * h) ^ 2 ≤ h := by
      have h1 : 2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * h) ^ 2 ≤ 2 * (N : ℝ) * (w * h) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hMw (by positivity)
      have h2 : 2 * (N : ℝ) * (w * h) ^ 2 = (2 * (N : ℝ) * w ^ 2 * h) * h := by ring
      have h3 : (2 * (N : ℝ) * w ^ 2 * h) * h ≤ 1 * h := mul_le_mul_of_nonneg_right hw3 hh.le
      linarith
    have hsum := hs3
    have key : 2 * (n : ℝ) ^ 2 * (Λ * L ^ 3) * ((1 : ℝ) / 2) ^ 0 * 0 = 0 := by ring
    have hfin : 2 * (n : ℝ) ^ 2 * (Λ * L ^ 3) * h + 2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * h) ^ 2 ≤ Λ' * h := by
      have : 1800 * Λ * L ^ 5 * h + h ≤ Λ' * h := by nlinarith
      linarith
    calc ∑ i, s i ^ 2 ≤ 2 * (n : ℝ) ^ 2 * (Λ * L ^ 3) * h + 2 * (N : ℝ) * (M * (1 / 2 : ℝ) ^ n * h) ^ 2 := hsum
      _ ≤ Λ' * h := hfin
  · exact mul_le_mul_of_nonneg_right hA3 hp0
  · intro i hi
    have hT := hs4 i hi
    have hcrh : Λ * iv_r N * h ≤ Λ * (iv_r N + charge N / d ^ 2) * h := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      exact mul_le_mul_of_nonneg_left (by linarith [div_nonneg hq0 (sq_nonneg d)]) hΛ
    have hwh : w * h ≤ (iv_r N + charge N / d ^ 2) * h :=
      mul_le_mul_of_nonneg_right (by linarith [div_nonneg hq0 (sq_nonneg d)]) hh.le
    have hMh : M * (1 / 2 : ℝ) ^ n * h ≤ w * h := mul_le_mul_of_nonneg_right hwM hh.le
    have hTh : 0 ≤ (iv_r N + charge N / d ^ 2) * h := mul_nonneg hT0 hh.le
    have hcoef : Λ + 1 + Λ * L ^ K + Cn ≤ Λ' := by
      have h1 : Λ + 1 ≤ (Λ + 1) * L ^ (K + 5) := le_mul_of_one_le_right (by linarith only [hΛ]) hP
      have h2 : Λ * L ^ K ≤ Λ * L ^ (K + 5) := mul_le_mul_of_nonneg_left hLK hΛ
      have h3 : Cn ≤ Cn * L ^ (K + 5) := le_mul_of_one_le_right hCn hP
      have h4 : (Λ + 1 + Λ + Cn) * L ^ (K + 5) ≤ (1802 * (Λ + 1) + Cn) * L ^ (K + 5) :=
        mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hP)
      rw [hΛ']
      linarith only [h1, h2, h3, h4]
    have hQ' : Q ≤ (Λ * L ^ K + Cn) * ((iv_r N + charge N / d ^ 2) * h) := by
      have e : (iv_r N + charge N / d ^ 2) * h = h * (iv_r N + charge N / d ^ 2) := mul_comm _ _
      rw [e]
      exact hQ
    calc s i ≤ Λ * iv_r N * h + M * (1 / 2 : ℝ) ^ n * h + Q := hT
      _ ≤ Λ * (iv_r N + charge N / d ^ 2) * h + (iv_r N + charge N / d ^ 2) * h
            + (Λ * L ^ K + Cn) * ((iv_r N + charge N / d ^ 2) * h) := by
          exact add_le_add (add_le_add hcrh (hMh.trans hwh)) hQ'
      _ = (Λ + 1 + Λ * L ^ K + Cn) * ((iv_r N + charge N / d ^ 2) * h) := by ring
      _ ≤ Λ' * ((iv_r N + charge N / d ^ 2) * h) := mul_le_mul_of_nonneg_right hcoef hTh
      _ = Λ' * (h * (scD N * likelihoodScale N ^ (1 / 3 : ℝ) + charge N / d ^ 2)) := by
          unfold iv_r ChaosF.scD
          ring

end ChaosF.Proofs
