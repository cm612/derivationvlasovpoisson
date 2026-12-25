module

public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S3.GoodBernstein
public import RieszChaos.ProofsB.S3.GoodBias

/-!
# S3: the good event and `eq:good`

The conditional theorem `prediction_good_probability` proves the
high-probability lower bound of `eq:good` for the event `PredictionGood`,
using the S1 pointwise force bound and the five S2 estimates as explicit
hypotheses (`PredictionInputs`), the row Bernstein inequalities of
`GoodBernstein`, the pair bounds of `GoodBounds`/`GoodForceBounds`, the
bias bound of `GoodBias`, and a polynomial mesh of size `N^2`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

/-! ## Small asymptotics and measure helpers -/

lemma real_le_of_measure_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Set Ω} {c : ℝ} (hc : 0 ≤ c) (h : μ s ≤ ENNReal.ofReal c) : μ.real s ≤ c := by
  rw [Measure.real_def]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa [ENNReal.toReal_ofReal hc] using this

lemma eventually_const_mul_rpow_le_rpow {p q C : ℝ} (hC : 0 ≤ C) (hpq : p < q) :
    ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ p ≤ (N : ℝ) ^ q := by
  have hlim_real : Tendsto (fun x : ℝ => x ^ (p - q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(q - p : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have heq : (-(q - p : ℝ)) = p - q := by ring
    rwa [heq] at h1
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (p - q)) atTop (𝓝 0) := by
    have hcomp := hlim_real.comp tendsto_natCast_atTop_atTop
    simpa using hcomp.const_mul C
  have hev : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (p - q) < 1 :=
    hlim.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hq_nonneg : 0 ≤ (N : ℝ) ^ q := Real.rpow_nonneg hNpos.le _
  have hmul : C * (N : ℝ) ^ p = (C * (N : ℝ) ^ (p - q)) * (N : ℝ) ^ q := by
    rw [mul_assoc, ← Real.rpow_add hNpos]
    congr 2
    ring
  rw [hmul]
  calc (C * (N : ℝ) ^ (p - q)) * (N : ℝ) ^ q
      ≤ 1 * (N : ℝ) ^ q := mul_le_mul_of_nonneg_right hN.le hq_nonneg
    _ = (N : ℝ) ^ q := one_mul _

lemma eventually_exp_neg_rpow_le_rpow {δ D : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-(N : ℝ) ^ δ) ≤ (N : ℝ) ^ (-D) := by
  set b : ℝ := (-D - 1) / δ with hb
  have hlittle : (fun x : ℝ => Real.exp (-1 * x)) =o[atTop] fun x : ℝ => x ^ b :=
    isLittleO_exp_neg_mul_rpow_atTop one_pos b
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hcomp := hlittle.comp_tendsto htend
  have hcomp' : (fun N : ℕ => Real.exp (-(N : ℝ) ^ δ)) =o[atTop]
      fun N : ℕ => ((N : ℝ) ^ δ) ^ b := by
    simpa [Function.comp_def, neg_one_mul] using hcomp
  have hev := (Asymptotics.isLittleO_iff.mp hcomp') (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : ((N : ℝ) ^ δ) ^ b = (N : ℝ) ^ (-D - 1) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1
    rw [hb]
    field_simp
  rw [hpow] at hN
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hN
  have hle : (N : ℝ) ^ (-D - 1) ≤ (N : ℝ) ^ (-D) := by
    apply Real.rpow_le_rpow_of_exponent_le hNge1
    linarith
  have hnonneg : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le _
  have hhalf : (1 / 2 : ℝ) * (N : ℝ) ^ (-D - 1) ≤ (N : ℝ) ^ (-D) := by linarith
  linarith

/-! ## Full rows and the mesh approximation -/

lemma predictionOmitIndex_self (N : ℕ) (i : Fin N) :
    predictionOmitIndex i i i = Finset.univ.erase i := by
  ext l
  simp [mem_predictionOmitIndex]

lemma predictionHSum_full_eq (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i : Fin N) (Z : Config N) :
    predictionHSum row N lval Φ s i i i Z =
      ∑ l ∈ Finset.univ.erase i, predictionHPair row N lval Φ s (Z i) (Z l) := by
  rw [predictionHSum, predictionOmitIndex_self]
  exact Finset.sum_congr rfl fun l _ => rfl

/-- Mesh interpolation: if `G` is bounded by `Cb` on `[0,h]` and interval
integrable on subintervals, the primitive at `u ∈ [0,h]` is at most its
value at a mesh point `m h / M` plus `Cb h / M`. -/
lemma mesh_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} {h Cb : ℝ} (hh : 0 < h) (hCb : 0 ≤ Cb)
    (hbound : ∀ r ∈ Set.Icc (0 : ℝ) h, ‖G r‖ ≤ Cb)
    (hint : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) h → b ∈ Set.Icc (0 : ℝ) h →
      IntervalIntegrable G volume a b)
    {M : ℕ} (hM : 0 < M) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) h) :
    ∃ m : Fin (M + 1),
      ‖∫ r in (0 : ℝ)..u, G r‖ ≤
        ‖∫ r in (0 : ℝ)..(((m : ℕ) : ℝ) * h / (M : ℝ)), G r‖ + Cb * (h / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  let q : ℝ := u * (M : ℝ) / h
  have hq_nonneg : 0 ≤ q := by
    apply div_nonneg _ hh.le
    exact mul_nonneg hu.1 hMpos.le
  have hq_le : q ≤ (M : ℝ) := by
    have hqeq : q = (u / h) * (M : ℝ) := by
      dsimp [q]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hqeq]
    have hu1 : u / h ≤ 1 := (div_le_one hh).mpr hu.2
    exact mul_le_of_le_one_left hMpos.le hu1
  let m : ℕ := Nat.floor q
  have hm_le_q : (m : ℝ) ≤ q := Nat.floor_le hq_nonneg
  have hq_lt_m1 : q < (m : ℝ) + 1 := Nat.lt_floor_add_one q
  have hm_le_M : m ≤ M := by
    have : (m : ℝ) ≤ (M : ℝ) := le_trans hm_le_q hq_le
    exact_mod_cast this
  have hmesh_mem : ((m : ℕ) : ℝ) * h / (M : ℝ) ∈ Set.Icc (0 : ℝ) h := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmM : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le_M
    constructor
    · positivity
    · rw [div_le_iff₀ hMpos]
      calc ((m : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by
            exact mul_le_mul_of_nonneg_right hmM hh.le
        _ = h * M := by ring
  have hmesh_le_u : ((m : ℕ) : ℝ) * h / (M : ℝ) ≤ u := by
    have h1 : ((m : ℕ) : ℝ) * h ≤ u * (M : ℝ) := (le_div_iff₀ hh).mp hm_le_q
    exact (div_le_iff₀ hMpos).mpr h1
  have hgap_le : u - ((m : ℕ) : ℝ) * h / (M : ℝ) ≤ h / (M : ℝ) := by
    have hq' : u * (M : ℝ) < ((m : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hq_lt_m1
    have h2 : u < (((m : ℝ) + 1) * h) / (M : ℝ) := (lt_div_iff₀ hMpos).mpr hq'
    have h3 : (((m : ℝ) + 1) * h) / (M : ℝ) =
        ((m : ℕ) : ℝ) * h / (M : ℝ) + h / (M : ℝ) := by
      field_simp
    linarith
  have hle_mesh : ‖∫ r in (0 : ℝ)..u, G r‖ ≤
      ‖∫ r in (0 : ℝ)..(((m : ℕ) : ℝ) * h / (M : ℝ)), G r‖ +
        Cb * (h / (M : ℝ)) := by
    let w : ℝ := ((m : ℕ) : ℝ) * h / (M : ℝ)
    have hsplit : ∫ r in (0 : ℝ)..u, G r =
        (∫ r in (0 : ℝ)..w, G r) + ∫ r in w..u, G r := by
      have h1 : IntervalIntegrable G volume (0 : ℝ) w :=
        hint 0 w ⟨le_rfl, hh.le⟩ hmesh_mem
      have h2 : IntervalIntegrable G volume w u :=
        hint w u hmesh_mem hu
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hnorm_int : ‖∫ r in w..u, G r‖ ≤ Cb * (u - w) := by
      have hI : ∀ r ∈ Set.uIoc w u, ‖G r‖ ≤ Cb := by
        intro r hr
        rw [Set.uIoc_of_le hmesh_le_u] at hr
        exact hbound r ⟨le_trans hmesh_mem.1 (le_of_lt hr.1), le_trans hr.2 hu.2⟩
      have hthis := intervalIntegral.norm_integral_le_of_norm_le_const (a := w) (b := u)
        (C := Cb) (f := G) hI
      have hwu : w ≤ u := hmesh_le_u
      rw [abs_of_nonneg (sub_nonneg.mpr hwu)] at hthis
      exact hthis
    rw [hsplit]
    have htri := norm_add_le (∫ r in (0 : ℝ)..w, G r) (∫ r in w..u, G r)
    have hmul : Cb * (u - w) ≤ Cb * (h / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hgap_le hCb
    linarith
  exact ⟨⟨m, Nat.lt_succ_of_le hm_le_M⟩, hle_mesh⟩

/-! ## Exact exponent bookkeeping for the two rows -/

lemma lengthScale_rpow (p q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N) ^ q = lengthScale (p * q) N := by
  unfold lengthScale
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.rpow_mul hNpos.le]
  congr 1
  ring

lemma lengthScale_pow (p : ℝ) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N) ^ n = lengthScale (p * (n : ℝ)) N := by
  unfold lengthScale
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  congr 1
  norm_num

lemma sq_eq_lengthScale (N : ℕ) : (N : ℝ) ^ 2 = lengthScale (-2) N := by
  unfold lengthScale
  rw [← Real.rpow_natCast]
  congr 1
  norm_num

lemma lengthScale_inv (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (lengthScale p N)⁻¹ = lengthScale (-p) N := by
  unfold lengthScale
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  exact (Real.rpow_neg hNpos.le (-p)).symm

lemma eventual_const_mul_lengthScale_le {p q C : ℝ} (hC : 0 ≤ C) (hqp : q < p) :
    ∀ᶠ N : ℕ in atTop, C * lengthScale p N ≤ lengthScale q N := by
  filter_upwards [eventually_const_mul_rpow_le_rpow hC (show -p < -q by linarith)] with N hN
  simpa [lengthScale] using hN

lemma predictionTarget_eq_lengthScale (row : ScalesRow) (N : ℕ) (j : Fin 2) :
    predictionTarget row N j =
      lengthScale (if j = 0 then predictionA0 row - predictionKappa
        else -(predictionA1 row + predictionKappa)) N := by
  fin_cases j
  · simp [predictionTarget, lengthScale]
    congr 1
    ring
  · simp [predictionTarget, lengthScale]

lemma predictionRadii_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) :
    predictionRadii row N j =
      lengthScale (if j = 0 then (row.b : ℝ) else (row.bPrime : ℝ)) N := by
  fin_cases j <;> simp [predictionRadii, signB, signBPrime, lengthScale]

noncomputable def targetExp (row : ScalesRow) (j : Fin 2) : ℝ :=
  if j = 0 then predictionA0 row - predictionKappa else -(predictionA1 row + predictionKappa)

noncomputable def radiusExp (row : ScalesRow) (j : Fin 2) : ℝ :=
  if j = 0 then (row.b : ℝ) else (row.bPrime : ℝ)

lemma rpow_eq_lengthScale (p : ℝ) (N : ℕ) : (N : ℝ) ^ p = lengthScale (-p) N := by
  simp [lengthScale]

lemma inv_eq_lengthScale_one (N : ℕ) : (N : ℝ)⁻¹ = lengthScale 1 N := by
  rw [lengthScale, show (-(1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

lemma predictionTarget_eq_lengthScale_target (row : ScalesRow) (N : ℕ) (j : Fin 2) :
    predictionTarget row N j = lengthScale (targetExp row j) N := by
  fin_cases j
  · simp [predictionTarget, targetExp, lengthScale, predictionKappa]
    congr 1
    ring
  · simp [predictionTarget, targetExp, lengthScale]

lemma predictionRadii_eq_lengthScale_target (row : ScalesRow) (N : ℕ) (j : Fin 2) :
    predictionRadii row N j = lengthScale (radiusExp row j) N := by
  fin_cases j <;> simp [predictionRadii, radiusExp, signB, signBPrime, lengthScale]

lemma lengthScale_prod3 (a b c : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale a N * lengthScale b N * lengthScale c N = lengthScale (a + b + c) N := by
  rw [lengthScale_mul a b hN, lengthScale_mul _ c hN]

lemma lengthScale_prod4 (a b c d : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale a N * lengthScale b N * lengthScale c N * lengthScale d N =
      lengthScale (a + b + c + d) N := by
  rw [lengthScale_prod3 a b c hN, lengthScale_mul _ d hN]

lemma eventual_const_mul_lengthScale_le_div {p q C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hqp : q < p) :
    ∀ᶠ N : ℕ in atTop, C * lengthScale p N ≤ lengthScale q N / c := by
  have hCc : 0 ≤ c * C := by positivity
  filter_upwards [eventual_const_mul_lengthScale_le (p := p) (q := q) (C := c * C) hCc hqp]
    with N hN
  rw [le_div_iff₀ hc]
  calc C * lengthScale p N * c = c * C * lengthScale p N := by ring
    _ ≤ lengthScale q N := hN

lemma signH_sq_mul_rpow_eq (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (η : ℝ) :
    (N : ℝ) ^ η * (signH row N) ^ 2 = lengthScale (2 * (row.h : ℝ) - η) N := by
  rw [rpow_eq_lengthScale η N]
  rw [show signH row N = lengthScale (row.h : ℝ) N from rfl, lengthScale_pow _ 2 hN]
  rw [lengthScale_mul _ _ hN]
  congr 1
  ring

lemma t_bind_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (δ : ℝ) (hN : 1 ≤ N) :
    (N : ℝ) ^ δ * ((signH row N / (N : ℝ)) *
        ((predictionRadii row N j) ^ (-2 + (row.d : ℝ)))) =
      lengthScale (targetExp row j + (predictionKappa - δ)) N := by
  have hS : (N : ℝ) ^ δ = lengthScale (-δ) N := rpow_eq_lengthScale δ N
  have hH : signH row N = lengthScale (row.h : ℝ) N := rfl
  have hNinv : (N : ℝ)⁻¹ = lengthScale 1 N := inv_eq_lengthScale_one N
  have hdiv : signH row N / (N : ℝ) = lengthScale (row.h : ℝ) N * lengthScale 1 N := by
    rw [hH, div_eq_mul_inv, hNinv]
  have hL : (predictionRadii row N j) ^ (-2 + (row.d : ℝ)) =
      lengthScale (radiusExp row j * (-2 + (row.d : ℝ))) N := by
    rw [predictionRadii_eq_lengthScale_target, lengthScale_rpow _ _ hN]
  rw [hS, hdiv, hL]
  have hrearr : lengthScale (-δ) N * (lengthScale (row.h : ℝ) N * lengthScale 1 N *
      lengthScale (radiusExp row j * (-2 + (row.d : ℝ))) N) =
      lengthScale (-δ) N * lengthScale (row.h : ℝ) N * lengthScale 1 N *
        lengthScale (radiusExp row j * (-2 + (row.d : ℝ))) N := by ring
  rw [hrearr, lengthScale_prod4 (-δ) (row.h : ℝ) 1
    (radiusExp row j * (-2 + (row.d : ℝ))) hN]
  congr 1
  fin_cases j <;> simp [targetExp, radiusExp, predictionKappa, predictionA0, predictionA1] <;> ring

lemma t_hN_eq (row : ScalesRow) (N : ℕ) (δ : ℝ) (hN : 1 ≤ N) :
    (N : ℝ) ^ δ * (signH row N / (N : ℝ)) =
      lengthScale ((row.h : ℝ) + 1 - δ) N := by
  have hS : (N : ℝ) ^ δ = lengthScale (-δ) N := rpow_eq_lengthScale δ N
  have hH : signH row N = lengthScale (row.h : ℝ) N := rfl
  have hNinv : (N : ℝ)⁻¹ = lengthScale 1 N := inv_eq_lengthScale_one N
  have hdiv : signH row N / (N : ℝ) = lengthScale (row.h : ℝ) N * lengthScale 1 N := by
    rw [hH, div_eq_mul_inv, hNinv]
  rw [hS, hdiv, ← mul_assoc, lengthScale_mul _ _ hN, lengthScale_mul _ _ hN]
  congr 1; ring

lemma bias_term1_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    (signH row N) ^ 2 * (predictionRadii row N j) ^ (row.d : ℝ) =
      lengthScale (2 * (row.h : ℝ) + (row.d : ℝ) * radiusExp row j) N := by
  have hH2 : (signH row N) ^ 2 = lengthScale ((row.h : ℝ) * 2) N := by
    rw [show signH row N = lengthScale (row.h : ℝ) N from rfl, lengthScale_pow _ 2 hN]
    norm_num
  have hL : (predictionRadii row N j) ^ (row.d : ℝ) =
      lengthScale (radiusExp row j * (row.d : ℝ)) N := by
    rw [predictionRadii_eq_lengthScale_target, lengthScale_rpow _ _ hN]
  rw [hH2, hL, lengthScale_mul _ _ hN]
  congr 1; ring

lemma bias_term2_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    (signH row N / predictionRadii row N j) *
        ((predictionRadii row N j) ^ (-1 + (row.d : ℝ))) / (N : ℝ) =
      lengthScale (targetExp row j + predictionKappa) N := by
  have hH : signH row N = lengthScale (row.h : ℝ) N := rfl
  have hLinv : (predictionRadii row N j)⁻¹ = lengthScale (-radiusExp row j) N := by
    rw [predictionRadii_eq_lengthScale_target]
    exact lengthScale_inv _ hN
  have hden : (N : ℝ)⁻¹ = lengthScale 1 N := inv_eq_lengthScale_one N
  have h1 : (signH row N / predictionRadii row N j) =
      lengthScale (row.h : ℝ) N * lengthScale (-radiusExp row j) N := by
    rw [hH, div_eq_mul_inv, hLinv]
  have h2 : (predictionRadii row N j) ^ (-1 + (row.d : ℝ)) =
      lengthScale (radiusExp row j * (-1 + (row.d : ℝ))) N := by
    rw [predictionRadii_eq_lengthScale_target, lengthScale_rpow _ _ hN]
  rw [div_eq_mul_inv]
  rw [h1, h2, hden]
  rw [lengthScale_prod4 (row.h : ℝ) (-radiusExp row j)
    (radiusExp row j * (-1 + (row.d : ℝ))) 1 hN]
  congr 1
  fin_cases j <;> simp [targetExp, radiusExp, predictionKappa, predictionA0, predictionA1] <;> ring

lemma interp_Q_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    (signH row N) ^ 2 / ((N : ℝ) ^ 2 * (predictionRadii row N j) ^ 3) =
      lengthScale (2 * (row.h : ℝ) + 2 - 3 * radiusExp row j) N := by
  have hH2 : (signH row N) ^ 2 = lengthScale ((row.h : ℝ) * 2) N := by
    rw [show signH row N = lengthScale (row.h : ℝ) N from rfl, lengthScale_pow _ 2 hN]
    norm_num
  have hN2 : ((N : ℝ) ^ 2)⁻¹ = lengthScale 2 N := by
    rw [sq_eq_lengthScale N]
    simpa using lengthScale_inv (-2 : ℝ) hN
  have hLinv : (predictionRadii row N j)⁻¹ = lengthScale (-radiusExp row j) N := by
    rw [predictionRadii_eq_lengthScale_target]
    exact lengthScale_inv _ hN
  have hL3 : ((predictionRadii row N j) ^ 3)⁻¹ =
      lengthScale (-3 * radiusExp row j) N := by
    rw [← inv_pow, hLinv, lengthScale_pow _ 3 hN]
    norm_num
    congr 1
    ring
  rw [div_eq_mul_inv, mul_inv_rev]
  rw [hH2, hL3, hN2]
  rw [← mul_assoc, lengthScale_prod3 ((row.h : ℝ) * 2) (-3 * radiusExp row j) 2 hN]
  congr 1
  ring

lemma interp_field_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    (signH row N) ^ 2 / ((N : ℝ) ^ 2 * predictionRadii row N j) =
      lengthScale (2 * (row.h : ℝ) + 2 - radiusExp row j) N := by
  have hH2 : (signH row N) ^ 2 = lengthScale ((row.h : ℝ) * 2) N := by
    rw [show signH row N = lengthScale (row.h : ℝ) N from rfl, lengthScale_pow _ 2 hN]
    norm_num
  have hN2 : ((N : ℝ) ^ 2)⁻¹ = lengthScale 2 N := by
    rw [sq_eq_lengthScale N]
    simpa using lengthScale_inv (-2 : ℝ) hN
  have hL : (predictionRadii row N j)⁻¹ = lengthScale (-radiusExp row j) N := by
    rw [predictionRadii_eq_lengthScale_target]
    exact lengthScale_inv _ hN
  rw [div_eq_mul_inv, mul_inv_rev]
  have hsplit : (signH row N) ^ 2 * ((predictionRadii row N j)⁻¹ * ((N : ℝ) ^ 2)⁻¹) =
      (signH row N) ^ 2 * (predictionRadii row N j)⁻¹ * ((N : ℝ) ^ 2)⁻¹ := by ring
  rw [hsplit, hH2, hL, hN2, lengthScale_prod3 ((row.h : ℝ) * 2) (-radiusExp row j) 2 hN]
  congr 1
  ring


end RieszChaos
