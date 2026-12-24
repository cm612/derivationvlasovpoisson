module
public import ThermalChaos.Infra.OneSided.Centered
public import ThermalChaos.Infra.OneSided.Psi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-- OI1. For `lam ≤ 0`, `4|lam| b ≤ 1`, `m < n ≤ N`: `zStep X m y ≤ 4|lam| q m b ≤ 1 ≤ Λ` for ALL `y` (`centered ≥ −2b`, `lam ≤ 0`).  The positive sign
has no such bound (`centered ≤` is not controlled by `b`; only `|c| ≤` in `L¹`).  25 lines. -/
theorem oi_zStep_le {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) (hlam : lam ≤ 0) (hsmall : 4 * |lam| * b ≤ 1)
    (X : Fin n → α) (m : Fin n) (y : α) : zStep ν h N lam X m y ≤ 1 := by
  have hc : ∀ i : Fin n, -2 * b ≤ centered ν h (X i) y := fun i => ((ob_centered_basic ν h b v hh).2 (X i) y).2
  have hsum0 : ∑ i ∈ Finset.Iio m, (-2 * b) ≤ ∑ i ∈ Finset.Iio m, centered ν h (X i) y :=
    Finset.sum_le_sum (fun i _ => hc i)
  have hsum : ((m : ℕ) : ℝ) * (-2 * b) ≤ ∑ i ∈ Finset.Iio m, centered ν h (X i) y := by
    rw [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul] at hsum0
    exact hsum0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmN : (m : ℝ) ≤ N := by
    have := m.isLt
    exact_mod_cast (show (m : ℕ) ≤ N by omega)
  have hqnn : 0 ≤ q N := by unfold q; positivity
  have hmq : (m : ℝ) * q N ≤ 1 := by
    unfold q
    rw [← div_eq_mul_inv, div_le_one hNpos]
    exact hmN
  have hl : |lam| = -lam := abs_of_nonpos hlam
  have hb0 : 0 ≤ b := hh.b_nonneg
  have hc0 : 2 * lam * q N ≤ 0 := by nlinarith
  have key : 2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) y
      ≤ 2 * lam * q N * (((m : ℕ) : ℝ) * (-2 * b)) :=
    mul_le_mul_of_nonpos_left hsum hc0
  unfold zStep
  have e : 2 * lam * q N * (((m : ℕ) : ℝ) * (-2 * b)) = 4 * |lam| * b * ((m : ℝ) * q N) := by
    rw [hl]
    ring
  have hnn : 0 ≤ 4 * |lam| * b := by positivity
  have : 4 * |lam| * b * ((m : ℝ) * q N) ≤ 4 * |lam| * b := by
    nlinarith
  linarith

/-- OI2 (frozen `negative_restriction`): the restricted event is everything for `lam ≤ 0`. -/
theorem negative_restriction_proof {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ)
    (hlam : lam ≤ 0) (hΛ : 1 ≤ Λ) (hsmall : 4*|lam| *b ≤ 1) :
    restrictedEvent ν h N lam Λ n = univ := by
  apply Set.eq_univ_of_forall
  intro X m
  exact le_trans (oi_zStep_le ν h b v hh N n hN hn lam hlam hsmall X m (X m)) hΛ

/-- OC1. Properties of `zStep`: jointly measurable in `(X, y)`; for fixed `X` integrable in `y` with mean zero (`ob_centered_row`);
depends on `X` only through `X i`, `i < m` (`Finset.Iio m`).  40 lines. -/
theorem oc_zStep {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) (N n : ℕ) (lam : ℝ) :
    (∀ m : Fin n, Measurable (fun p : (Fin n → α) × α => zStep ν h N lam p.1 m p.2)) ∧
    (∀ (m : Fin n) (X : Fin n → α), Integrable (zStep ν h N lam X m) ν ∧ ∫ y, zStep ν h N lam X m y ∂ν = 0) ∧
    (∀ (m : Fin n) (X X' : Fin n → α), (∀ i, i < m → X i = X' i) → zStep ν h N lam X m = zStep ν h N lam X' m) := by
  have hc := (ob_centered_basic ν h b v hh).1
  refine ⟨?_, ?_, ?_⟩
  · intro m
    unfold zStep
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    have hpair : Measurable (fun p : (Fin n → α) × α => ((p.1 i), p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hc.comp hpair
  · intro m X
    constructor
    · unfold zStep
      apply Integrable.const_mul
      exact integrable_finsetSum _ (fun i _ => (ob_centered_row ν h b v hh (X i)).1)
    · unfold zStep
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => (ob_centered_row ν h b v hh (X i)).1)]
      simp [(ob_centered_row ν h b v hh _).2.1]
  · intro m X X' hX
    unfold zStep
    funext y
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by rw [hX i (Finset.mem_Iio.mp hi)])

/-- OC2. One conditional step.  For `z` measurable, integrable, `∫ z = 0`, `Λ ≥ 1`, `A = 4 e^Λ`:
`∫⁻ y, ofReal (if z y ≤ Λ then exp (z y − A ∫ψ(z)) else 0) ≤ 1`.
Proof: OA5 integrated (`ψ∘z` integrable by `ψ ≤ |·|`): `∫ 1_{z≤Λ}e^z ≤ 1 + 0 + A F` with `F = ∫ψ(z)`, then `(1 + AF) e^{−AF} ≤ 1`
(`Real.add_one_le_exp`).  Lintegral avoids integrability hypotheses.  40 lines. -/
theorem oc_one_step {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (z : α → ℝ) (hz : Measurable z)
    (hzi : Integrable z ν) (hz0 : ∫ y, z y ∂ν = 0) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∫⁻ y, ENNReal.ofReal (if z y ≤ Λ then Real.exp (z y - (4 * Real.exp Λ) * ∫ w, psi (z w) ∂ν) else 0) ∂ν ≤ 1 := by
  have hpsiint : Integrable (fun w => psi (z w)) ν := by
    refine Integrable.mono' hzi.abs ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((oa_psi_smooth_convex.2.1.continuous.measurable).comp hz).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (oa_psi_basic (z w)).1]
      exact (oa_psi_basic (z w)).2.1
  have hG : ∀ y, 0 ≤ 1 + z y + (4 * Real.exp Λ) * psi (z y) := by
    intro y
    have hA : 0 ≤ (4 * Real.exp Λ) * psi (z y) :=
      mul_nonneg (by positivity) (oa_psi_basic (z y)).1
    by_cases hy : z y ≤ Λ
    · have := oa_psi_exp Λ hΛ (z y)
      rw [if_pos hy] at this
      linarith [Real.exp_pos (z y)]
    · push_neg at hy
      linarith
  have hGi : Integrable (fun y => 1 + z y + (4 * Real.exp Λ) * psi (z y)) ν :=
    ((integrable_const (1 : ℝ)).add hzi).add (hpsiint.const_mul (4 * Real.exp Λ))
  have hGint : ∫ y, (1 + z y + (4 * Real.exp Λ) * psi (z y)) ∂ν
      = 1 + (4 * Real.exp Λ) * ∫ w, psi (z w) ∂ν := by
    have hA1' : Integrable (fun _ : α => (1 : ℝ)) ν := integrable_const 1
    have hA1 : Integrable (fun y => (1 : ℝ) + z y) ν := hA1'.add hzi
    rw [integral_add hA1 (hpsiint.const_mul (4 * Real.exp Λ)), integral_add hA1' hzi,
      integral_const_mul, hz0]
    simp
  generalize hF : ∫ w, psi (z w) ∂ν = F at hGint ⊢
  have hpt : ∀ y, (if z y ≤ Λ then Real.exp (z y - (4 * Real.exp Λ) * F) else 0)
      ≤ Real.exp (-((4 * Real.exp Λ) * F)) * (1 + z y + (4 * Real.exp Λ) * psi (z y)) := by
    intro y
    by_cases hy : z y ≤ Λ
    · rw [if_pos hy]
      have hoa := oa_psi_exp Λ hΛ (z y)
      rw [if_pos hy] at hoa
      calc Real.exp (z y - (4 * Real.exp Λ) * F)
          = Real.exp (-((4 * Real.exp Λ) * F)) * Real.exp (z y) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-((4 * Real.exp Λ) * F)) * (1 + z y + (4 * Real.exp Λ) * psi (z y)) :=
            mul_le_mul_of_nonneg_left hoa (Real.exp_nonneg _)
    · rw [if_neg hy]
      exact mul_nonneg (Real.exp_nonneg _) (hG y)
  have hint : Integrable (fun y => Real.exp (-((4 * Real.exp Λ) * F)) * (1 + z y + (4 * Real.exp Λ) * psi (z y))) ν :=
    hGi.const_mul _
  calc ∫⁻ y, ENNReal.ofReal (if z y ≤ Λ then Real.exp (z y - (4 * Real.exp Λ) * F) else 0) ∂ν
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-((4 * Real.exp Λ) * F)) * (1 + z y + (4 * Real.exp Λ) * psi (z y))) ∂ν :=
        lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (hpt y))
    _ = ENNReal.ofReal (∫ y, Real.exp (-((4 * Real.exp Λ) * F)) * (1 + z y + (4 * Real.exp Λ) * psi (z y)) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun y => mul_nonneg (Real.exp_nonneg _) (hG y))).symm
    _ ≤ 1 := by
        rw [integral_const_mul, hGint, ENNReal.ofReal_le_one]
        have h1 : Real.exp (-((4 * Real.exp Λ) * F)) * Real.exp ((4 * Real.exp Λ) * F) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((4 * Real.exp Λ) * F))
          (Real.exp_nonneg (-((4 * Real.exp Λ) * F)))]

/-- OC3. Last-coordinate Fubini for `Measure.pi` on `Fin (n+1)` (Mathlib `measurePreserving_piFinSuccAbove` with `i = Fin.last n`, and
`Fin.snoc`): `∫⁻ f ∂pi_{n+1} = ∫⁻ X', ∫⁻ y, f (Fin.snoc X' y) ∂ν ∂pi_n`.  30 lines. -/
theorem oc_lintegral_snoc {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X, f X ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫⁻ X', ∫⁻ y, f (Fin.snoc X' y) ∂ν ∂(Measure.pi fun _ : Fin n => ν) := by
  have hT := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have hg : Measurable (fun p : α × (Fin n → α) => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm p)) :=
    hf.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm.measurable
  have h1 := hT.lintegral_comp hg
  have hsymm : ∀ (y : α) (X' : Fin n → α),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) (Fin.last n)).symm (y, X') = Fin.snoc X' y := by
    intro y X'
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [Fin.insertNthEquiv]
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [h1, lintegral_prod_symm _ hg.aemeasurable]
  simp only [hsymm]

/-- OC4. Induction on `n`.  The integrand over `Fin (n+1)` is `Π_{m ≤ n} 1_{z_m ≤ Λ} e^{z_m(X_m) − A F_m(X_{<m})}`; the factor `m = n` is the only
one depending on the last coordinate through `X_n` (`zStep` of earlier `m` uses only `X_i`, `i < m`, OC1), and the conditional integral of that
factor is `≤ 1` (OC2).  Statement for a general step family, proved once: if `a : Fin n → (Fin n → α) → α → ℝ≥0∞` with
`a m X y` depending only on `X i`, `i < m`, and `∫⁻ y, a m X y ∂ν ≤ 1` for every `X`, then `∫⁻ X, Π_m a m X (X m) ≤ 1`.
Hidden: measurability of each `a m`.  `n = 0`: empty product `= 1`, integral of the constant `1` on a probability space.  70 lines. -/
theorem oc_product_le_one {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (a : Fin n → (Fin n → α) → α → ℝ≥0∞) (hm : ∀ m, Measurable (Function.uncurry (a m)))
    (hdep : ∀ m X X', (∀ i, i < m → X i = X' i) → a m X = a m X')
    (h1 : ∀ m X, ∫⁻ y, a m X y ∂ν ≤ 1) :
    ∫⁻ X, ∏ m, a m X (X m) ∂(Measure.pi fun _ : Fin n => ν) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmeas : Measurable (fun X : Fin (n + 1) → α => ∏ m, a m X (X m)) := by
      apply Finset.measurable_prod
      intro m _
      exact (hm m).comp (measurable_id.prodMk (measurable_pi_apply m))
    have hsn : ∀ (X' : Fin n → α) (x x' : α) (i : Fin (n + 1)), i ≠ Fin.last n →
        (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x i) = Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x' i := by
      intro X' x x' i hi
      induction i using Fin.lastCases with
      | last => exact absurd rfl hi
      | cast k => simp [Fin.snoc_castSucc]
    have hsnY : ∀ X' : Fin n → α, Measurable (fun y : α => (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y : Fin (n + 1) → α)) := by
      intro X'
      refine measurable_pi_iff.mpr (fun j => ?_)
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact measurable_id
      | cast k => simp only [Fin.snoc_castSucc]; exact measurable_const
    have hsnJ : Measurable (fun p : (Fin n → α) × α => (Fin.snoc (α := fun _ : Fin (n + 1) => α) p.1 p.2 : Fin (n + 1) → α)) := by
      refine measurable_pi_iff.mpr (fun j => ?_)
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact measurable_snd
      | cast k => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply k).comp measurable_fst
    let a' : Fin n → (Fin n → α) → α → ℝ≥0∞ := fun m X' x => a (Fin.castSucc m) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x) x
    have hm' : ∀ m, Measurable (Function.uncurry (a' m)) := by
      intro m
      exact (hm (Fin.castSucc m)).comp (hsnJ.prodMk measurable_snd)
    have hdep' : ∀ m X X', (∀ i, i < m → X i = X' i) → a' m X = a' m X' := by
      intro m X X' hX
      funext x
      show a (Fin.castSucc m) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X x) x = a (Fin.castSucc m) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x) x
      refine congrFun (hdep (Fin.castSucc m) _ _ ?_) x
      intro i hi
      induction i using Fin.lastCases with
      | last => exact absurd hi (not_lt.mpr (Fin.le_last _))
      | cast k => simp only [Fin.snoc_castSucc]; exact hX k (Fin.castSucc_lt_castSucc_iff.mp hi)
    obtain ⟨x0⟩ := Measure.nonempty_of_neZero ν
    have hlast : ∀ X' : Fin n → α, ∫⁻ y, a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) y ∂ν ≤ 1 := by
      intro X'
      have e : ∀ y, a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) y = a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x0) y := fun y =>
        congrFun (hdep (Fin.last n) _ _ (fun i hi => hsn X' y x0 i (ne_of_lt hi))) y
      rw [lintegral_congr e]
      exact h1 (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' x0)
    have h1' : ∀ m X, ∫⁻ y, a' m X y ∂ν ≤ 1 := by
      intro m X
      have e : ∀ y, a' m X y = a (Fin.castSucc m) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X x0) y := fun y =>
        congrFun (hdep (Fin.castSucc m) _ _
          (fun i hi => hsn X y x0 i (ne_of_lt (lt_of_lt_of_le hi (Fin.le_last _))))) y
      rw [lintegral_congr e]
      exact h1 (Fin.castSucc m) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X x0)
    have hprod : ∀ (X' : Fin n → α) (y : α),
        ∏ m : Fin (n + 1), a m (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) ((Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) m)
          = (∏ m : Fin n, a' m X' (X' m)) * a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) y := by
      intro X' y
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro m _
        simp only [a', Fin.snoc_castSucc]
        exact congrFun (hdep (Fin.castSucc m) _ _
          (fun i hi => hsn X' y (X' m) i (ne_of_lt (lt_of_lt_of_le hi (Fin.le_last _))))) (X' m)
      · simp only [Fin.snoc_last]
    rw [oc_lintegral_snoc ν n (fun X => ∏ m, a m X (X m)) hmeas]
    refine le_trans (lintegral_mono (fun X' => ?_)) (ih a' hm' hdep' h1')
    calc ∫⁻ y, ∏ m, a m (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) ((Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) m) ∂ν
        = ∫⁻ y, (∏ m : Fin n, a' m X' (X' m)) * a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) y ∂ν :=
          lintegral_congr (fun y => hprod X' y)
      _ = (∏ m : Fin n, a' m X' (X' m)) * ∫⁻ y, a (Fin.last n) (Fin.snoc (α := fun _ : Fin (n + 1) => α) X' y) y ∂ν :=
          lintegral_const_mul _ ((hm (Fin.last n)).comp ((hsnY X').prodMk measurable_id))
      _ ≤ (∏ m : Fin n, a' m X' (X' m)) * 1 := mul_le_mul' le_rfl (hlast X')
      _ = ∏ m : Fin n, a' m X' (X' m) := mul_one _

/-- OC-sum identity: `2 lam B(X) = Σ_m zStep X m (X m)` (regrouping the pairs `i < j` by the larger index). -/
theorem oc_bk_sum {α : Type u} [MeasurableSpace α] (ν : Measure α) (h : α → α → ℝ) (N n : ℕ) (lam : ℝ) (X : Fin n → α) :
    2 * lam * Bkernel ν h N X = ∑ m, zStep ν h N lam X m (X m) := by
  have swap := Finset.sum_comm' (s := Finset.univ) (t := fun i : Fin n => Finset.Ioi i) (t' := Finset.univ)
    (s' := fun j : Fin n => Finset.Iio j) (f := fun i j => centered ν h (X i) (X j))
    (by intro x y; simp)
  calc 2 * lam * Bkernel ν h N X
      = 2 * lam * q N * ∑ i, ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) := by unfold Bkernel; ring
    _ = 2 * lam * q N * ∑ m, ∑ i ∈ Finset.Iio m, centered ν h (X i) (X m) := by rw [swap]
    _ = ∑ m, 2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) (X m) := by rw [Finset.mul_sum]
    _ = ∑ m, zStep ν h N lam X m (X m) := rfl

/-- P1: sequential conditioning for the restricted exponential. Nonnegative
integral avoids a default value if integrability has not yet been proved. -/
theorem restricted_martingale_proof {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ) (hΛ : 1 ≤ Λ) :
    MeasurableSet (restrictedEvent ν h N lam Λ n) ∧
    (∫⁻ X in restrictedEvent ν h N lam Λ n,
      ENNReal.ofReal (Real.exp (2*lam*Bkernel ν h N X -
        (4*Real.exp Λ)*remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤ 1 := by
  obtain ⟨hzj, hzI, hdz⟩ := oc_zStep ν h b v hh N n lam
  have hpsi : Measurable psi := oa_psi_smooth_convex.2.1.continuous.measurable
  have hF : ∀ m : Fin n, Measurable (fun X : Fin n → α => ∫ w, psi (zStep ν h N lam X m w) ∂ν) := by
    intro m
    have hJ : Measurable (fun q : (Fin n → α) × α => psi (zStep ν h N lam q.1 m q.2)) :=
      hpsi.comp (hzj m)
    exact (hJ.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  let a : Fin n → (Fin n → α) → α → ℝ≥0∞ := fun m X y =>
    ENNReal.ofReal (if zStep ν h N lam X m y ≤ Λ then
      Real.exp (zStep ν h N lam X m y - (4 * Real.exp Λ) * ∫ w, psi (zStep ν h N lam X m w) ∂ν) else 0)
  have hm : ∀ m, Measurable (Function.uncurry (a m)) := by
    intro m
    have hz : Measurable (fun p : (Fin n → α) × α => zStep ν h N lam p.1 m p.2) := hzj m
    have hset : MeasurableSet {p : (Fin n → α) × α | zStep ν h N lam p.1 m p.2 ≤ Λ} :=
      measurableSet_le hz measurable_const
    have hexp : Measurable (fun p : (Fin n → α) × α =>
        Real.exp (zStep ν h N lam p.1 m p.2 - (4 * Real.exp Λ) * ∫ w, psi (zStep ν h N lam p.1 m w) ∂ν)) := by
      apply Real.measurable_exp.comp
      exact hz.sub (((hF m).comp measurable_fst).const_mul _)
    exact ENNReal.measurable_ofReal.comp (Measurable.ite hset hexp measurable_const)
  have hdep : ∀ m X X', (∀ i, i < m → X i = X' i) → a m X = a m X' := by
    intro m X X' hX
    funext y
    show ENNReal.ofReal (if zStep ν h N lam X m y ≤ Λ then
      Real.exp (zStep ν h N lam X m y - (4 * Real.exp Λ) * ∫ w, psi (zStep ν h N lam X m w) ∂ν) else 0)
      = ENNReal.ofReal (if zStep ν h N lam X' m y ≤ Λ then
      Real.exp (zStep ν h N lam X' m y - (4 * Real.exp Λ) * ∫ w, psi (zStep ν h N lam X' m w) ∂ν) else 0)
    rw [hdz m X X' hX]
  have h1 : ∀ m X, ∫⁻ y, a m X y ∂ν ≤ 1 := by
    intro m X
    have hzm : Measurable (fun y => zStep ν h N lam X m y) :=
      (hzj m).comp (measurable_const.prodMk measurable_id)
    exact oc_one_step ν (zStep ν h N lam X m) hzm (hzI m X).1 (hzI m X).2 Λ hΛ
  have hE : MeasurableSet (restrictedEvent ν h N lam Λ n) := by
    have hset : restrictedEvent ν h N lam Λ n
        = ⋂ m : Fin n, {X : Fin n → α | zStep ν h N lam X m (X m) ≤ Λ} := by
      ext X
      simp [restrictedEvent]
    rw [hset]
    refine MeasurableSet.iInter (fun m => measurableSet_le ?_ measurable_const)
    exact (hzj m).comp (measurable_id.prodMk (measurable_pi_apply m))
  have hpt : ∀ X : Fin n → α,
      (restrictedEvent ν h N lam Λ n).indicator (fun X => ENNReal.ofReal (Real.exp (2*lam*Bkernel ν h N X -
        (4*Real.exp Λ)*remainder ν h N lam X))) X = ∏ m, a m X (X m) := by
    intro X
    by_cases hX : ∀ m, zStep ν h N lam X m (X m) ≤ Λ
    · have hXE : X ∈ restrictedEvent ν h N lam Λ n := hX
      rw [Set.indicator_of_mem hXE]
      have hfac : ∀ m, a m X (X m) = ENNReal.ofReal (Real.exp (zStep ν h N lam X m (X m)
          - (4 * Real.exp Λ) * ∫ w, psi (zStep ν h N lam X m w) ∂ν)) := by
        intro m
        show ENNReal.ofReal (if zStep ν h N lam X m (X m) ≤ Λ then _ else 0) = _
        rw [if_pos (hX m)]
      rw [Finset.prod_congr rfl (fun m _ => hfac m), ← ENNReal.ofReal_prod_of_nonneg (fun m _ => Real.exp_nonneg _),
        ← Real.exp_sum]
      congr 1
      rw [oc_bk_sum ν h N n lam X, Finset.sum_sub_distrib, remainder, Finset.mul_sum]
    · push_neg at hX
      obtain ⟨m0, hm0⟩ := hX
      rw [Set.indicator_of_notMem (fun hXE => absurd ((show (∀ m, zStep ν h N lam X m (X m) ≤ Λ) from hXE) m0) (not_le.mpr hm0))]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ m0)
      show ENNReal.ofReal (if zStep ν h N lam X m0 (X m0) ≤ Λ then _ else 0) = 0
      rw [if_neg (not_le.mpr hm0), ENNReal.ofReal_zero]
  refine ⟨hE, ?_⟩
  rw [← lintegral_indicator hE]
  exact le_trans (le_of_eq (lintegral_congr hpt)) (oc_product_le_one ν n a hm hdep h1)

end ThermalChaos.OneSidedProofs
