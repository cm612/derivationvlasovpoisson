module

public import RieszChaos.ProofsB.ZeroSub.Zsp5Op
public import RieszChaos.ProofsB.VarSup.ProcessPairEnvelope

/-! # zsp_5: the abstract centring and `L²` bound -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- `∫ g² ≤ C²` and measurability give `MemLp`. -/
theorem zsp5_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C ^ 2)) :
    MemLp g 2 μ ∧ ∫ x, (g x) ^ 2 ∂μ ≤ C ^ 2 := by
  have e : ∀ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (g x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e] at h
  have hi : Integrable (fun x => g x ^ 2) μ := by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sq_nonneg _)]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).1 h

/-- Fubini for a kernel with an integrable majorant, when one of the inner integrals vanishes. -/
theorem zsp5_fubini0 {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G m : X → X → ℝ} (hG : Measurable (Function.uncurry G))
    (hm : Integrable (Function.uncurry m) (μ.prod μ)) (hle : ∀ z w, |G z w| ≤ m z w)
    (h0 : ∀ w, ∫ z, G z w ∂μ = 0) :
    Integrable (fun z => ∫ w, G z w ∂μ) μ ∧ ∫ z, ∫ w, G z w ∂μ ∂μ = 0 := by
  have hi : Integrable (Function.uncurry G) (μ.prod μ) :=
    hm.mono' hG.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hle p.1 p.2)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp [h0]

/-- The abstract centring and `L²` bound of `H Q + Q^* H`. -/
theorem zsp5_abstract {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H Q : X → X → ℝ} {b : X → ℝ} (hH : Measurable (Function.uncurry H))
    (hQ : Measurable (Function.uncurry Q)) (hb : Measurable b) (hb0 : ∀ z, 0 ≤ b z)
    (hbi : Integrable b μ) (hHb : ∀ z w, |H z w| ≤ b z * b w)
    (hHc : (∀ z, ∫ w, H z w ∂μ = 0) ∧ (∀ w, ∫ z, H z w ∂μ = 0))
    (hQc : (∀ z, ∫ w, Q z w ∂μ = 0) ∧ (∀ w, ∫ z, Q z w ∂μ = 0))
    (hJ : Integrable (fun p : X × X => Q p.1 p.2 * b p.1) (μ.prod μ))
    (hS : ∀ y, Integrable (fun w => Q w y * b w) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hop : ∀ a : X → ℝ≥0∞, Measurable a →
      ∫⁻ y, (∫⁻ w, ‖Q w y‖ₑ * a w ∂μ) ^ 2 ∂μ ≤ ENNReal.ofReal (B ^ 2) * ∫⁻ w, a w ^ 2 ∂μ)
    {L : ℝ} (hL : 0 ≤ L) (hHm : MemLp (Function.uncurry H) 2 (μ.prod μ))
    (hHn : ∫ p, (H p.1 p.2) ^ 2 ∂μ.prod μ ≤ L ^ 2) :
    let G := fun z z' => (∫ w, H z w * Q w z' ∂μ) + ∫ w, Q w z * H w z' ∂μ
    MemLp (Function.uncurry G) 2 (μ.prod μ) ∧
      ((∀ z, ∫ z', G z z' ∂μ = 0) ∧ (∀ z', ∫ z, G z z' ∂μ = 0)) ∧
      ∫ p, (G p.1 p.2) ^ 2 ∂μ.prod μ ≤ (2 * B * L) ^ 2 := by
  intro G
  have hQ1 : ∀ y, Measurable fun w => Q w y := fun y =>
    hQ.comp (measurable_id.prodMk measurable_const)
  have hQ2 : ∀ z, Measurable fun y => Q z y := fun z =>
    hQ.comp (measurable_const.prodMk measurable_id)
  have hH1 : ∀ y, Measurable fun w => H w y := fun y =>
    hH.comp (measurable_id.prodMk measurable_const)
  have hH2 : ∀ z, Measurable fun y => H z y := fun z =>
    hH.comp (measurable_const.prodMk measurable_id)
  -- the two terms
  have hsm1 : Measurable fun p : X × X => ∫ w, H p.1 w * Q w p.2 ∂μ := by
    have h : Measurable fun q : (X × X) × X => H q.1.1 q.2 * Q q.2 q.1.2 :=
      (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hQ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hsm2 : Measurable fun p : X × X => ∫ w, Q w p.1 * H w p.2 ∂μ := by
    have h : Measurable fun q : (X × X) × X => Q q.2 q.1.1 * H q.2 q.1.2 :=
      (hQ.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).mul
        (hH.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  -- the `L²` norm of `H`
  have hHl : ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂μ.prod μ ≤ ENNReal.ofReal (L ^ 2) := by
    have e : ∀ p : X × X, ‖H p.1 p.2‖ₑ ^ 2 = ENNReal.ofReal (H p.1 p.2 ^ 2) := fun p => by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hi : Integrable (fun p : X × X => H p.1 p.2 ^ 2) (μ.prod μ) := hHm.integrable_sq
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hHn
  have hHm2 : Measurable fun p : X × X => ‖H p.1 p.2‖ₑ ^ 2 := (hH.enorm).pow_const 2
  have hBL : 0 ≤ B * L := mul_nonneg hB hL
  have hsplit : ENNReal.ofReal ((B * L) ^ 2) = ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (L ^ 2) := by
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  -- first term
  have h1 : ∫⁻ p, ‖∫ w, H p.1 w * Q w p.2 ∂μ‖ₑ ^ 2 ∂μ.prod μ ≤ ENNReal.ofReal ((B * L) ^ 2) := by
    rw [lintegral_prod _ (show AEMeasurable (fun p : X × X =>
      ‖∫ w, H p.1 w * Q w p.2 ∂μ‖ₑ ^ 2) (μ.prod μ) from (hsm1.enorm.pow_const 2).aemeasurable)]
    have hz : ∀ z, ∫⁻ y, ‖∫ w, H z w * Q w y ∂μ‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (B ^ 2) * ∫⁻ w, ‖H z w‖ₑ ^ 2 ∂μ := by
      intro z
      refine le_trans (lintegral_mono fun y => pow_le_pow_left₀ zero_le ?_ 2)
        (hop (fun w => ‖H z w‖ₑ) (hH2 z).enorm)
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun w => ?_)
      rw [enorm_mul, mul_comm]
    refine (lintegral_mono hz).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod _ hHm2.aemeasurable,
      hsplit]
    exact mul_le_mul_right hHl _
  have h2 : ∫⁻ p, ‖∫ w, Q w p.1 * H w p.2 ∂μ‖ₑ ^ 2 ∂μ.prod μ ≤ ENNReal.ofReal ((B * L) ^ 2) := by
    rw [lintegral_prod_symm _ (show AEMeasurable (fun p : X × X =>
      ‖∫ w, Q w p.1 * H w p.2 ∂μ‖ₑ ^ 2) (μ.prod μ) from (hsm2.enorm.pow_const 2).aemeasurable)]
    have hz : ∀ y, ∫⁻ z, ‖∫ w, Q w z * H w y ∂μ‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (B ^ 2) * ∫⁻ w, ‖H w y‖ₑ ^ 2 ∂μ := by
      intro y
      refine le_trans (lintegral_mono fun z => pow_le_pow_left₀ zero_le ?_ 2)
        (hop (fun w => ‖H w y‖ₑ) (hH1 y).enorm)
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun w => ?_)
      rw [enorm_mul]
    refine (lintegral_mono hz).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod_symm _ hHm2.aemeasurable,
      hsplit]
    exact mul_le_mul_right hHl _
  obtain ⟨m1, n1⟩ := zsp5_memLp hsm1 hBL h1
  obtain ⟨m2, n2⟩ := zsp5_memLp hsm2 hBL h2
  have hG : MemLp (Function.uncurry G) 2 (μ.prod μ) := m1.add m2
  refine ⟨hG, ⟨fun z => ?_, fun y => ?_⟩, ?_⟩
  · -- centring in the second variable
    have hbb1 : Integrable (Function.uncurry fun y w => b z * (|Q w y| * b w)) (μ.prod μ) := by
      refine ((hJ.norm.swap).const_mul (b z)).congr (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hb0 _)]
    have A := zsp5_fubini0 (μ := μ) (G := fun y w => H z w * Q w y)
      (m := fun y w => b z * (|Q w y| * b w))
      (((hH2 z).comp measurable_snd).mul (hQ.comp measurable_swap)) hbb1
      (fun y w => by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (hHb z w) (abs_nonneg _)).trans_eq ?_
        ring)
      (fun w => by rw [integral_const_mul, hQc.1 w, mul_zero])
    have hbb2 : Integrable (Function.uncurry fun y w => |Q w z * b w| * b y) (μ.prod μ) := by
      refine (hbi.mul_prod (hS z).norm).congr (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, Real.norm_eq_abs]
      ring
    have B' := zsp5_fubini0 (μ := μ) (G := fun y w => Q w z * H w y)
      (m := fun y w => |Q w z * b w| * b y)
      (((hQ1 z).comp measurable_snd).mul (hH.comp measurable_swap)) hbb2
      (fun y w => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hb0 w), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hHb w y) (abs_nonneg _))
      (fun w => by rw [integral_const_mul, hHc.1 w, mul_zero])
    change ∫ y, ((∫ w, H z w * Q w y ∂μ) + ∫ w, Q w z * H w y ∂μ) ∂μ = 0
    rw [integral_add A.1 B'.1, A.2, B'.2, add_zero]
  · -- centring in the first variable
    have hbb1 : Integrable (Function.uncurry fun z w => b z * |Q w y * b w|) (μ.prod μ) :=
      hbi.mul_prod (hS y).norm
    have A := zsp5_fubini0 (μ := μ) (G := fun z w => H z w * Q w y)
      (m := fun z w => b z * |Q w y * b w|)
      (hH.mul ((hQ1 y).comp measurable_snd)) hbb1
      (fun z w => by
        rw [abs_mul, abs_mul, abs_of_nonneg (hb0 w)]
        refine (mul_le_mul_of_nonneg_right (hHb z w) (abs_nonneg _)).trans_eq ?_
        ring)
      (fun w => by rw [integral_mul_const, hHc.2 w, zero_mul])
    have hbb2 : Integrable (Function.uncurry fun z w => (|Q w z| * b w) * b y) (μ.prod μ) := by
      refine ((hJ.norm.swap).mul_const (b y)).congr (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hb0 _)]
    have B' := zsp5_fubini0 (μ := μ) (G := fun z w => Q w z * H w y)
      (m := fun z w => (|Q w z| * b w) * b y)
      ((hQ.comp measurable_swap).mul ((hH1 y).comp measurable_snd)) hbb2
      (fun z w => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hHb w y) (abs_nonneg _))
      (fun w => by rw [integral_mul_const, hQc.1 w, zero_mul])
    change ∫ z, ((∫ w, H z w * Q w y ∂μ) + ∫ w, Q w z * H w y ∂μ) ∂μ = 0
    rw [integral_add A.1 B'.1, A.2, B'.2, add_zero]
  · have i1 : Integrable (fun p : X × X => (∫ w, H p.1 w * Q w p.2 ∂μ) ^ 2) (μ.prod μ) :=
      m1.integrable_sq
    have i2 : Integrable (fun p : X × X => (∫ w, Q w p.1 * H w p.2 ∂μ) ^ 2) (μ.prod μ) :=
      m2.integrable_sq
    have i3 : Integrable (fun p : X × X => (G p.1 p.2) ^ 2) (μ.prod μ) := hG.integrable_sq
    refine (integral_mono (g := fun p : X × X => 2 * (∫ w, H p.1 w * Q w p.2 ∂μ) ^ 2 +
      2 * (∫ w, Q w p.1 * H w p.2 ∂μ) ^ 2) i3 ((i1.const_mul 2).add (i2.const_mul 2))
      (fun p => ?_)).trans ?_
    · simp only [G]
      nlinarith [sq_nonneg ((∫ w, H p.1 w * Q w p.2 ∂μ) - ∫ w, Q w p.1 * H w p.2 ∂μ)]
    · rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      nlinarith [n1, n2]

end RieszChaos.ProofsB
