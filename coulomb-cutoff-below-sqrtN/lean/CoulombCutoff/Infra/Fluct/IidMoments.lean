module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Moments of sums of i.i.d. centred bounded Hilbert-valued variables (infrastructure I7)

Realises the moment count of rev3 §7 (L2311-2313, R3.7.7: "Expanding the `2m`-th moment of the
norm of the normalised increment, only `O_m(N^m)` terms without singleton indices survive"):
for `Z = (Z_1, …, Z_N)` with law `μ^{⊗N}` and a bounded centred `Y : α → H` (`‖Y‖ ≤ M`,
`E ⟨x, Y⟩ = 0` for every `x`), with `H` an inner product space over `ℝ` or `ℂ`,
`E ‖∑_i Y(Z_i)‖^{2m} ≤ c_m N^m M^{2m}`.

Lean route (differs from the paper's expansion into index tuples): induction on `m` and `N`.
Peeling off one coordinate (`measurePreserving_piFinSuccAbove`, Fubini) reduces the step to the
deterministic one-sample bound `E ‖x + Y‖^{2m} ≤ ‖x‖^{2m} + K_m (M² ‖x‖^{2m-2} + M^{2m})`
(`integral_norm_add_pow_le`), which follows from the second-order Taylor bound
`A^m ≤ w^m + m w^{m-1}(A - w) + m² (A - w)² max(A, w)^{m-2}` (`pow_taylor_le`, proved by the
recursion `D_{m+1} = A D_m + m w^{m-1} (A - w)²`) at `A = ‖x + Y‖²`, `w = ‖x‖²`, the linear term
having mean zero. The constants are explicit: `K_m = m + 4^m m²` (`iidStepConst`) and
`c_{m+1} = K_{m+1} (c_m + 1)`, `c_0 = 1` (`iidMomentConst`).

Main declarations: `iidStepConst`, `iidMomentConst`, `pow_taylor_le`, `norm_add_pow_le`,
`integral_norm_add_pow_le`, `integral_norm_sum_pow_le`, `lintegral_norm_sum_pow_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The constant `K_m = m + 4^m m²` of the one-sample step (B.7.7 helper). -/
noncomputable def iidStepConst (m : ℕ) : ℝ := (m : ℝ) + 4 ^ m * (m : ℝ) ^ 2

/-- The moment constant `c_0 = 1`, `c_{m+1} = K_{m+1} (c_m + 1)` (B.7.7 helper). -/
noncomputable def iidMomentConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => iidStepConst (m + 1) * (iidMomentConst m + 1)

theorem iidStepConst_nonneg (m : ℕ) : 0 ≤ iidStepConst m := by
  unfold iidStepConst; positivity

theorem iidMomentConst_nonneg : ∀ m : ℕ, 0 ≤ iidMomentConst m
  | 0 => by simp [iidMomentConst]
  | m + 1 => by
    simp only [iidMomentConst]
    exact mul_nonneg (iidStepConst_nonneg _) (by linarith [iidMomentConst_nonneg m])

/-- Second-order Taylor bound for `A ↦ A^{m+2}` on `[0, ∞)`:
`A^{m+2} - w^{m+2} - (m+2) w^{m+1} (A - w) ≤ (m+2)² (A - w)² max(A, w)^m` (B.7.7 helper). -/
theorem pow_taylor_le {A w : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w) (m : ℕ) :
    A ^ (m + 2) - w ^ (m + 2) - ((m : ℝ) + 2) * w ^ (m + 1) * (A - w) ≤
      ((m : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ m := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]
    nlinarith [sq_nonneg (A - w)]
  | succ k ih =>
    have hAR : A ≤ max A w := le_max_left _ _
    have hwR : w ≤ max A w := le_max_right _ _
    have hR0 : 0 ≤ max A w := hA.trans hAR
    have key : A ^ (k + 1 + 2) - w ^ (k + 1 + 2) - ((↑(k + 1) : ℝ) + 2) * w ^ (k + 1 + 1) * (A - w) =
        A * (A ^ (k + 2) - w ^ (k + 2) - ((k : ℝ) + 2) * w ^ (k + 1) * (A - w)) +
          ((k : ℝ) + 2) * w ^ (k + 1) * (A - w) ^ 2 := by
      push_cast; ring
    rw [key]
    have hb : 0 ≤ ((k : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ k := by positivity
    have h1 : A * (A ^ (k + 2) - w ^ (k + 2) - ((k : ℝ) + 2) * w ^ (k + 1) * (A - w)) ≤
        max A w * (((k : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ k) :=
      (mul_le_mul_of_nonneg_left ih hA).trans (mul_le_mul_of_nonneg_right hAR hb)
    have h2 : ((k : ℝ) + 2) * w ^ (k + 1) * (A - w) ^ 2 ≤
        ((k : ℝ) + 2) * (max A w) ^ (k + 1) * (A - w) ^ 2 := by
      gcongr
    have h3 : ((k : ℝ) + 2) ^ 2 + ((k : ℝ) + 2) ≤ ((↑(k + 1) : ℝ) + 2) ^ 2 := by
      push_cast; nlinarith
    calc _ ≤ max A w * (((k : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ k) +
          ((k : ℝ) + 2) * (max A w) ^ (k + 1) * (A - w) ^ 2 := add_le_add h1 h2
      _ = (((k : ℝ) + 2) ^ 2 + ((k : ℝ) + 2)) * (A - w) ^ 2 * (max A w) ^ (k + 1) := by ring
      _ ≤ ((↑(k + 1) : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ (k + 1) := by gcongr

/-- `(u + M)^n ≤ 2^n (u^n + M^n)` for `u, M ≥ 0` (B.7.7 helper). -/
theorem add_pow_le_two_pow_mul {u M : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) (n : ℕ) :
    (u + M) ^ n ≤ 2 ^ n * (u ^ n + M ^ n) := by
  have h1 : u + M ≤ 2 * max u M := by linarith [le_max_left u M, le_max_right u M]
  have h2 : (max u M) ^ n ≤ u ^ n + M ^ n := by
    rcases le_total u M with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hu n]
    · rw [max_eq_left h]; linarith [pow_nonneg hM n]
  calc (u + M) ^ n ≤ (2 * max u M) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = 2 ^ n * (max u M) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (u ^ n + M ^ n) := by gcongr

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Pointwise one-step bound** (B.7.7 helper): for `‖y‖ ≤ M`,
`‖x + y‖^{2(m+1)} ≤ ‖x‖^{2(m+1)} + 2(m+1) ‖x‖^{2m} Re⟨x, y⟩ + K_{m+1} (M² ‖x‖^{2m} + M^{2(m+1)})`. -/
theorem norm_add_pow_le (x y : H) {M : ℝ} (hM : 0 ≤ M) (hy : ‖y‖ ≤ M) (m : ℕ) :
    ‖x + y‖ ^ (2 * (m + 1)) ≤ ‖x‖ ^ (2 * (m + 1)) +
      2 * ((m : ℝ) + 1) * ‖x‖ ^ (2 * m) * RCLike.re (inner 𝕜 x y) +
        iidStepConst (m + 1) * (M ^ 2 * ‖x‖ ^ (2 * m) + M ^ (2 * (m + 1))) := by
  have hu : 0 ≤ ‖x‖ := norm_nonneg _
  have hv : 0 ≤ ‖y‖ := norm_nonneg _
  have hs : |RCLike.re (inner 𝕜 x y)| ≤ ‖x‖ * M :=
    (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm x y).trans
      (mul_le_mul_of_nonneg_left hy hu))
  have hsq : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * RCLike.re (inner 𝕜 x y) + ‖y‖ ^ 2 := norm_add_sq x y
  have hy2 : ‖y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hv hy 2
  rcases m with _ | k
  · have hK : iidStepConst (0 + 1) = 5 := by norm_num [iidStepConst]
    rw [hK]
    simp only [CharP.cast_eq_zero, zero_add, mul_one, mul_zero, pow_zero]
    rw [hsq]
    nlinarith [sq_nonneg M]
  · set u := ‖x‖ with hudef
    set s := RCLike.re (inner 𝕜 x y) with hsdef
    set A := ‖x + y‖ ^ 2 with hAdef
    set w := u ^ 2 with hwdef
    have hA0 : 0 ≤ A := sq_nonneg _
    have hw0 : 0 ≤ w := sq_nonneg _
    have hT := pow_taylor_le hA0 hw0 k
    have e1 : ‖x + y‖ ^ (2 * (k + 1 + 1)) = A ^ (k + 2) := by rw [hAdef, ← pow_mul]
    have e2 : u ^ (2 * (k + 1 + 1)) = w ^ (k + 2) := by rw [hwdef, ← pow_mul]
    have e3 : u ^ (2 * (k + 1)) = w ^ (k + 1) := by rw [hwdef, ← pow_mul]
    have e4 : M ^ (2 * (k + 1 + 1)) = M ^ 2 * M ^ (2 * k + 2) := by
      rw [← pow_add]; ring_nf
    have e5 : u ^ (2 * k + 2) = w ^ (k + 1) := by rw [hwdef, ← pow_mul]; ring_nf
    rw [e1, e2, e3, e4]
    have hAw : A - w = 2 * s + ‖y‖ ^ 2 := by rw [hsq]; ring
    have habs : |A - w| ≤ 2 * u * M + M ^ 2 := by
      rw [hAw]
      calc |2 * s + ‖y‖ ^ 2| ≤ |2 * s| + |‖y‖ ^ 2| := abs_add_le _ _
        _ = 2 * |s| + ‖y‖ ^ 2 := by rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖y‖)]
        _ ≤ 2 * (u * M) + M ^ 2 := by linarith
        _ = 2 * u * M + M ^ 2 := by ring
    have hsq2 : (A - w) ^ 2 ≤ (2 * u * M + M ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hR : max A w ≤ (u + M) ^ 2 := by
      refine max_le ?_ ?_
      · rw [hAdef]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x y).trans (by linarith)) 2
      · rw [hwdef]; exact pow_le_pow_left₀ hu (by linarith) 2
    have hRk : (max A w) ^ k ≤ ((u + M) ^ 2) ^ k :=
      pow_le_pow_left₀ (le_max_of_le_right hw0) hR k
    have hpow := add_pow_le_two_pow_mul hu hM (2 * k + 2)
    have h4 : (4 : ℝ) ^ (k + 1 + 1) = 4 * 2 ^ (2 * k + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
    have hrem : ((k : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ k ≤
        ((k : ℝ) + 2) ^ 2 * 4 ^ (k + 1 + 1) * (M ^ 2 * w ^ (k + 1) + M ^ 2 * M ^ (2 * k + 2)) := by
      have hc : (2 * u + M) ^ 2 ≤ 4 * (u + M) ^ 2 := by nlinarith
      calc ((k : ℝ) + 2) ^ 2 * (A - w) ^ 2 * (max A w) ^ k
          ≤ ((k : ℝ) + 2) ^ 2 * (2 * u * M + M ^ 2) ^ 2 * ((u + M) ^ 2) ^ k := by gcongr
        _ = ((k : ℝ) + 2) ^ 2 * M ^ 2 * ((2 * u + M) ^ 2 * ((u + M) ^ 2) ^ k) := by ring
        _ ≤ ((k : ℝ) + 2) ^ 2 * M ^ 2 * (4 * (u + M) ^ 2 * ((u + M) ^ 2) ^ k) := by gcongr
        _ = ((k : ℝ) + 2) ^ 2 * M ^ 2 * (4 * (u + M) ^ (2 * k + 2)) := by
          rw [← pow_mul]; ring
        _ ≤ ((k : ℝ) + 2) ^ 2 * M ^ 2 * (4 * (2 ^ (2 * k + 2) * (u ^ (2 * k + 2) +
            M ^ (2 * k + 2)))) := by gcongr
        _ = ((k : ℝ) + 2) ^ 2 * 4 ^ (k + 1 + 1) *
            (M ^ 2 * w ^ (k + 1) + M ^ 2 * M ^ (2 * k + 2)) := by
          rw [h4, e5]; ring
    have hlin : ((k : ℝ) + 2) * w ^ (k + 1) * (A - w) ≤
        2 * ((k : ℝ) + 2) * w ^ (k + 1) * s + ((k : ℝ) + 2) * w ^ (k + 1) * M ^ 2 := by
      rw [hAw]
      have : ((k : ℝ) + 2) * w ^ (k + 1) * ‖y‖ ^ 2 ≤ ((k : ℝ) + 2) * w ^ (k + 1) * M ^ 2 := by
        gcongr
      nlinarith
    have hK : iidStepConst (k + 1 + 1) = ((k : ℝ) + 2) + 4 ^ (k + 1 + 1) * ((k : ℝ) + 2) ^ 2 := by
      unfold iidStepConst; push_cast; ring
    rw [hK]
    have hMM : 0 ≤ M ^ 2 * M ^ (2 * k + 2) := by positivity
    have hwk : 0 ≤ w ^ (k + 1) := pow_nonneg hw0 _
    have hcast : ((↑(k + 1) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2) hMM]

/-- **One-sample step** (B.7.7 helper): for `Y` bounded by `M` and centred
(`E Re⟨x, Y⟩ = 0` for every `x`),
`E ‖x + Y‖^{2(m+1)} ≤ ‖x‖^{2(m+1)} + K_{m+1} (M² ‖x‖^{2m} + M^{2(m+1)})`. -/
theorem integral_norm_add_pow_le [MeasurableSpace H] [BorelSpace H]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → H}
    (hY : Measurable Y) {M : ℝ} (hM : 0 ≤ M) (hYM : ∀ z, ‖Y z‖ ≤ M)
    (hmean : ∀ x : H, ∫ z, RCLike.re (inner 𝕜 x (Y z)) ∂μ = 0) (x : H) (m : ℕ) :
    ∫ z, ‖x + Y z‖ ^ (2 * (m + 1)) ∂μ ≤
      ‖x‖ ^ (2 * (m + 1)) + iidStepConst (m + 1) * (M ^ 2 * ‖x‖ ^ (2 * m) + M ^ (2 * (m + 1))) := by
  have hre_m : Measurable fun z => RCLike.re (inner 𝕜 x (Y z)) :=
    (RCLike.continuous_re.comp (continuous_const.inner continuous_id)).measurable.comp hY
  have hre_i : Integrable (fun z => RCLike.re (inner 𝕜 x (Y z))) μ :=
    Integrable.mono' (integrable_const (‖x‖ * M)) hre_m.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hYM z) (norm_nonneg _))))
  have hrhs : Integrable (fun z => ‖x‖ ^ (2 * (m + 1)) +
      2 * ((m : ℝ) + 1) * ‖x‖ ^ (2 * m) * RCLike.re (inner 𝕜 x (Y z)) +
        iidStepConst (m + 1) * (M ^ 2 * ‖x‖ ^ (2 * m) + M ^ (2 * (m + 1)))) μ :=
    ((integrable_const _).add (hre_i.const_mul _)).add (integrable_const _)
  calc ∫ z, ‖x + Y z‖ ^ (2 * (m + 1)) ∂μ
      ≤ ∫ z, (‖x‖ ^ (2 * (m + 1)) +
          2 * ((m : ℝ) + 1) * ‖x‖ ^ (2 * m) * RCLike.re (inner 𝕜 x (Y z)) +
            iidStepConst (m + 1) * (M ^ 2 * ‖x‖ ^ (2 * m) + M ^ (2 * (m + 1)))) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) hrhs
          (ae_of_all _ fun z => norm_add_pow_le x (Y z) hM (hYM z) m)
    _ = ‖x‖ ^ (2 * (m + 1)) + iidStepConst (m + 1) * (M ^ 2 * ‖x‖ ^ (2 * m) + M ^ (2 * (m + 1))) := by
        have i1 : Integrable (fun z => ‖x‖ ^ (2 * (m + 1)) +
            2 * ((m : ℝ) + 1) * ‖x‖ ^ (2 * m) * RCLike.re (inner 𝕜 x (Y z))) μ :=
          (integrable_const _).add (hre_i.const_mul _)
        have i2 : Integrable (fun z => 2 * ((m : ℝ) + 1) * ‖x‖ ^ (2 * m) *
            RCLike.re (inner 𝕜 x (Y z))) μ := hre_i.const_mul _
        rw [integral_add i1 (integrable_const _), integral_add (integrable_const _) i2,
          integral_const, integral_const, integral_const_mul, hmean x]
        simp

/-- **Moments of i.i.d. centred bounded sums** (rev3 L2311-2313, B.7.7): for `Z ~ μ^{⊗N}` and
`Y` measurable, bounded by `M` and centred, `E ‖∑_i Y(Z_i)‖^{2m} ≤ c_m N^m M^{2m}`. -/
theorem integral_norm_sum_pow_le [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {Y : α → H}
    (hY : Measurable Y) {M : ℝ} (hM : 0 ≤ M) (hYM : ∀ z, ‖Y z‖ ≤ M)
    (hmean : ∀ x : H, ∫ z, RCLike.re (inner 𝕜 x (Y z)) ∂μ = 0) (m : ℕ) :
    ∀ N : ℕ, ∫ Z, ‖∑ i, Y (Z i)‖ ^ (2 * m) ∂(Measure.pi fun _ : Fin N => μ) ≤
      iidMomentConst m * (N : ℝ) ^ m * M ^ (2 * m) := by
  have hSm : ∀ N : ℕ, Measurable (fun Z : Fin N → α => ∑ i, Y (Z i)) := fun N =>
    Finset.measurable_sum _ fun i _ => hY.comp (measurable_pi_apply i)
  have hSb : ∀ (N : ℕ) (Z : Fin N → α), ‖∑ i, Y (Z i)‖ ≤ N * M := by
    intro N Z
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hYM (Z i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hInt : ∀ (N k : ℕ), Integrable (fun Z : Fin N → α => ‖∑ i, Y (Z i)‖ ^ k)
      (Measure.pi fun _ : Fin N => μ) := fun N k =>
    Integrable.mono' (integrable_const (((N : ℝ) * M) ^ k))
      (((hSm N).norm.pow_const k).aestronglyMeasurable)
      (ae_of_all _ fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSb N Z) k)
  induction m with
  | zero =>
    intro N
    simp [iidMomentConst]
  | succ m ihm =>
    intro N
    induction N with
    | zero => simp
    | succ N ihN =>
      set S : (Fin N → α) → H := fun Z => ∑ i, Y (Z i) with hSdef
      set F : α × (Fin N → α) → ℝ := fun p => ‖Y p.1 + S p.2‖ ^ (2 * (m + 1)) with hFdef
      have e := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ) 0
      have hF : ∀ Z : Fin (N + 1) → α, ‖∑ i, Y (Z i)‖ ^ (2 * (m + 1)) =
          F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) 0 Z) := by
        intro Z
        rw [Fin.sum_univ_succ]
        rfl
      have hFm : Measurable F :=
        ((hY.comp measurable_fst).add ((hSm N).comp measurable_snd)).norm.pow_const _
      have hFint : Integrable F (μ.prod (Measure.pi fun _ : Fin N => μ)) :=
        Integrable.mono' (integrable_const ((((N : ℝ) + 1) * M) ^ (2 * (m + 1))))
          hFm.aestronglyMeasurable (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
            refine (norm_add_le _ _).trans ?_
            have := hSb N p.2
            linarith [hYM p.1])
      have hK := iidStepConst_nonneg (m + 1)
      have hbnd : Integrable (fun Z : Fin N → α => ‖S Z‖ ^ (2 * (m + 1)) +
          iidStepConst (m + 1) * (M ^ 2 * ‖S Z‖ ^ (2 * m) + M ^ (2 * (m + 1))))
          (Measure.pi fun _ : Fin N => μ) :=
        (hInt N _).add (((hInt N _).const_mul _).add (integrable_const _) |>.const_mul _)
      calc ∫ Z, ‖∑ i, Y (Z i)‖ ^ (2 * (m + 1)) ∂(Measure.pi fun _ : Fin (N + 1) => μ)
          = ∫ Z, F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => α) 0 Z)
              ∂(Measure.pi fun _ : Fin (N + 1) => μ) := integral_congr_ae (ae_of_all _ hF)
        _ = ∫ p, F p ∂(μ.prod (Measure.pi fun _ : Fin N => μ)) := e.integral_comp' F
        _ = ∫ Z, ∫ z, F (z, Z) ∂μ ∂(Measure.pi fun _ : Fin N => μ) := integral_prod_symm F hFint
        _ ≤ ∫ Z, (‖S Z‖ ^ (2 * (m + 1)) +
              iidStepConst (m + 1) * (M ^ 2 * ‖S Z‖ ^ (2 * m) + M ^ (2 * (m + 1))))
              ∂(Measure.pi fun _ : Fin N => μ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun Z => integral_nonneg fun z => ?_) hbnd
            (ae_of_all _ fun Z => ?_)
          · positivity
          · have h := integral_norm_add_pow_le hY hM hYM hmean (S Z) m
            simp only [hFdef]
            simp_rw [add_comm (Y _) (S Z)]
            exact h
        _ = ∫ Z, ‖S Z‖ ^ (2 * (m + 1)) ∂(Measure.pi fun _ : Fin N => μ) +
              iidStepConst (m + 1) * (M ^ 2 * ∫ Z, ‖S Z‖ ^ (2 * m) ∂(Measure.pi fun _ : Fin N => μ) +
                M ^ (2 * (m + 1))) := by
          have j1 : Integrable (fun Z : Fin N → α => M ^ 2 * ‖S Z‖ ^ (2 * m))
              (Measure.pi fun _ : Fin N => μ) := (hInt N _).const_mul _
          have j2 : Integrable (fun Z : Fin N → α => iidStepConst (m + 1) *
              (M ^ 2 * ‖S Z‖ ^ (2 * m) + M ^ (2 * (m + 1)))) (Measure.pi fun _ : Fin N => μ) :=
            (j1.add (integrable_const _)).const_mul _
          have j0 : Integrable (fun Z : Fin N → α => ‖S Z‖ ^ (2 * (m + 1)))
              (Measure.pi fun _ : Fin N => μ) := hInt N _
          rw [integral_add j0 j2, integral_const_mul, integral_add j1 (integrable_const _),
            integral_const_mul, integral_const]
          simp
        _ ≤ iidMomentConst (m + 1) * (N : ℝ) ^ (m + 1) * M ^ (2 * (m + 1)) +
              iidStepConst (m + 1) * (M ^ 2 * (iidMomentConst m * (N : ℝ) ^ m * M ^ (2 * m)) +
                M ^ (2 * (m + 1))) := by
          exact add_le_add ihN (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (ihm N) (sq_nonneg M)) le_rfl) hK)
        _ ≤ iidMomentConst (m + 1) * ((N + 1 : ℕ) : ℝ) ^ (m + 1) * M ^ (2 * (m + 1)) := by
          have hP : M ^ 2 * M ^ (2 * m) = M ^ (2 * (m + 1)) := by rw [← pow_add]; ring_nf
          have hc := iidMomentConst_nonneg m
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have hN1 : (N : ℝ) ^ (m + 1) + ((N : ℝ) + 1) ^ m ≤ ((N : ℝ) + 1) ^ (m + 1) := by
            have : (N : ℝ) ^ m ≤ ((N : ℝ) + 1) ^ m := pow_le_pow_left₀ hN0 (by linarith) m
            rw [pow_succ, pow_succ]
            nlinarith
          have hN2 : (N : ℝ) ^ m ≤ ((N : ℝ) + 1) ^ m := pow_le_pow_left₀ hN0 (by linarith) m
          have hN3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ m := one_le_pow₀ (by linarith)
          have hPM : 0 ≤ M ^ (2 * (m + 1)) := by positivity
          have hstep : iidStepConst (m + 1) * (iidMomentConst m * (N : ℝ) ^ m + 1) ≤
              iidMomentConst (m + 1) * ((N : ℝ) + 1) ^ m := by
            simp only [iidMomentConst]
            have : iidMomentConst m * (N : ℝ) ^ m + 1 ≤ (iidMomentConst m + 1) * ((N : ℝ) + 1) ^ m := by
              nlinarith [mul_le_mul_of_nonneg_left hN2 hc]
            calc _ ≤ iidStepConst (m + 1) * ((iidMomentConst m + 1) * ((N : ℝ) + 1) ^ m) := by gcongr
              _ = _ := by ring
          have hc1 : 0 ≤ iidMomentConst (m + 1) := iidMomentConst_nonneg _
          push_cast
          calc iidMomentConst (m + 1) * (N : ℝ) ^ (m + 1) * M ^ (2 * (m + 1)) +
                iidStepConst (m + 1) * (M ^ 2 * (iidMomentConst m * (N : ℝ) ^ m * M ^ (2 * m)) +
                  M ^ (2 * (m + 1)))
              = (iidMomentConst (m + 1) * (N : ℝ) ^ (m + 1) +
                  iidStepConst (m + 1) * (iidMomentConst m * (N : ℝ) ^ m + 1)) * M ^ (2 * (m + 1)) := by
                rw [← hP]; ring
            _ ≤ (iidMomentConst (m + 1) * (N : ℝ) ^ (m + 1) +
                  iidMomentConst (m + 1) * ((N : ℝ) + 1) ^ m) * M ^ (2 * (m + 1)) := by gcongr
            _ ≤ iidMomentConst (m + 1) * ((N : ℝ) + 1) ^ (m + 1) * M ^ (2 * (m + 1)) := by
                have := mul_le_mul_of_nonneg_left hN1 hc1
                nlinarith

/-- **Moments of i.i.d. centred bounded sums, lower-integral form** (rev3 L2311-2313, B.7.7):
`∫⁻ ofReal ‖∑_i Y(Z_i)‖^{2m} dμ^{⊗N} ≤ ofReal (c_m N^m M^{2m})`. -/
theorem lintegral_norm_sum_pow_le [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {Y : α → H}
    (hY : Measurable Y) {M : ℝ} (hM : 0 ≤ M) (hYM : ∀ z, ‖Y z‖ ≤ M)
    (hmean : ∀ x : H, ∫ z, RCLike.re (inner 𝕜 x (Y z)) ∂μ = 0) (m N : ℕ) :
    ∫⁻ Z, ENNReal.ofReal (‖∑ i, Y (Z i)‖ ^ (2 * m)) ∂(Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal (iidMomentConst m * (N : ℝ) ^ m * M ^ (2 * m)) := by
  have hSm : Measurable (fun Z : Fin N → α => ∑ i, Y (Z i)) :=
    Finset.measurable_sum _ fun i _ => hY.comp (measurable_pi_apply i)
  have hSb : ∀ Z : Fin N → α, ‖∑ i, Y (Z i)‖ ≤ N * M := by
    intro Z
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hYM (Z i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hInt : Integrable (fun Z : Fin N → α => ‖∑ i, Y (Z i)‖ ^ (2 * m))
      (Measure.pi fun _ : Fin N => μ) :=
    Integrable.mono' (integrable_const (((N : ℝ) * M) ^ (2 * m)))
      ((hSm.norm.pow_const _).aestronglyMeasurable)
      (ae_of_all _ fun Z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSb Z) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun Z => by positivity)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_sum_pow_le μ hY hM hYM hmean m N)

end CoulombCutoff
