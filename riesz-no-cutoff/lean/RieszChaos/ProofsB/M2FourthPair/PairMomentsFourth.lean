module

public import RieszChaos.ProofsB.M2FourthPair.PairMomentsCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.M2PairFourth

universe u v

section IidMoments

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

lemma measurable_iid_sum {n : ℕ} {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun Z : Fin n → X => ∑ i : Fin n, f (Z i)) :=
  Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))

lemma abs_iid_sum_le {n : ℕ} {f : X → ℝ} {L : ℝ} (hL : ∀ x, |f x| ≤ L) (hL0 : 0 ≤ L) :
    ∀ Z : Fin n → X, |∑ i : Fin n, f (Z i)| ≤ (n : ℝ) * L := by
  intro Z
  calc |∑ i : Fin n, f (Z i)| ≤ ∑ i : Fin n, |f (Z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
    _ = (n : ℝ) * L := by simp

lemma integrable_iid_sum_pow {n : ℕ} {f : X → ℝ} (hf : Measurable f) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x, |f x| ≤ L) (k : ℕ) :
    Integrable (fun Z : Fin n → X => (∑ i : Fin n, f (Z i)) ^ k)
      (Measure.pi fun _ : Fin n => μ) := by
  refine integrable_of_bounded_prob (C := ((n : ℝ) * L) ^ k)
    ((measurable_iid_sum hf).pow_const k) (by positivity) (fun Z => ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_iid_sum_le hL hL0 Z) k

lemma peel_iid_sum_fourth {n : ℕ} {f : X → ℝ} (hf : Measurable f) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x, |f x| ≤ L) :
    ∫ Z : Fin (n + 1) → X, (∑ i : Fin (n + 1), f (Z i)) ^ 4
        ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ p : X × (Fin n → X),
        (∑ i : Fin (n + 1),
          f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) ^ 4
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
  peel_integral n (fun Z : Fin (n + 1) → X => (∑ i : Fin (n + 1), f (Z i)) ^ 4)
    (integrable_iid_sum_pow (μ := μ) (n := n + 1) hf hL0 hL 4)

set_option maxHeartbeats 790000 in
/-- Fourth moment of an i.i.d. centred sum. -/
lemma iid_sum_fourth (f : X → ℝ) (hf : Measurable f) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x, |f x| ≤ L) (hcent : ∫ x, f x ∂μ = 0) :
    ∀ n : ℕ, ∫ Z : Fin n → X, (∑ i : Fin n, f (Z i)) ^ 4
        ∂(Measure.pi fun _ : Fin n => μ) =
      (n : ℝ) * ∫ x, (f x) ^ 4 ∂μ +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (∫ x, (f x) ^ 2 ∂μ) ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hfirst := iid_sum_first f hf hL0 hL hcent n
    have hsecond := iid_sum_second f hf hL0 hL hcent n
    have hmeas : Measurable (fun rest : Fin n → X => ∑ i : Fin n, f (rest i)) :=
      Finset.measurable_sum _ (fun i _ => hf.comp (measurable_pi_apply i))
    -- boundedness of `f` and of the partial sum `S`
    have hf_bd : ∀ x, |f x| ≤ L := hL
    have hS_bd : ∀ rest : Fin n → X, |∑ i : Fin n, f (rest i)| ≤ (n : ℝ) * L := by
      intro rest
      calc |∑ i : Fin n, f (rest i)| ≤ ∑ i : Fin n, |f (rest i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hL _)
        _ = (n : ℝ) * L := by simp
    have hfL : Integrable f μ :=
      integrable_of_bounded_prob (C := L) hf hL0 hf_bd
    let m2 : ℝ := ∫ x, (f x) ^ 2 ∂μ
    let m4 : ℝ := ∫ x, (f x) ^ 4 ∂μ
    have hm2_nn : 0 ≤ m2 := integral_nonneg fun x => sq_nonneg _
    have hm4_nn : 0 ≤ m4 := integral_nonneg fun x => by positivity
    -- integrability of the pieces on the product
    let G1 : X × (Fin n → X) → ℝ := fun p => (f p.1) ^ 4
    let G2 : X × (Fin n → X) → ℝ := fun p => 4 * (f p.1) ^ 3 * (∑ i : Fin n, f (p.2 i))
    let G3 : X × (Fin n → X) → ℝ := fun p => 6 * (f p.1) ^ 2 * (∑ i : Fin n, f (p.2 i)) ^ 2
    let G4 : X × (Fin n → X) → ℝ := fun p => 4 * f p.1 * (∑ i : Fin n, f (p.2 i)) ^ 3
    let G5 : X × (Fin n → X) → ℝ := fun p => (∑ i : Fin n, f (p.2 i)) ^ 4
    have hprod : IsProbabilityMeasure (μ.prod (Measure.pi fun _ : Fin n => μ)) := inferInstance
    have hG1m : Measurable G1 := (hf.pow_const 4).comp measurable_fst
    have hG2m : Measurable G2 := by
      have h1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
      exact (measurable_const.mul (h1.pow_const 3)).mul (hmeas.comp measurable_snd)
    have hG3m : Measurable G3 := by
      have h1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
      exact (measurable_const.mul (h1.pow_const 2)).mul
        ((hmeas.comp measurable_snd).pow_const 2)
    have hG4m : Measurable G4 := by
      have h1 : Measurable (fun p : X × (Fin n → X) => f p.1) := hf.comp measurable_fst
      exact (measurable_const.mul h1).mul ((hmeas.comp measurable_snd).pow_const 3)
    have hG5m : Measurable G5 := (hmeas.comp measurable_snd).pow_const 4
    have hG1i : Integrable G1 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := L ^ 4) hG1m (by positivity) (fun p => ?_)
      simp only [G1]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f p.1) ^ 4)]
      have h := pow_le_pow_left₀ (abs_nonneg (f p.1)) (hL p.1) 4
      rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f p.1) ^ 4)] at h
      exact h
    have hG2i : Integrable G2 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := 4 * L ^ 3 * ((n : ℝ) * L)) hG2m
        (by positivity) (fun p => ?_)
      simp only [G2]
      have h1 : |f p.1| ≤ L := hL p.1
      have h2 : |∑ i : Fin n, f (p.2 i)| ≤ (n : ℝ) * L := hS_bd p.2
      have h3 : |4 * (f p.1) ^ 3 * (∑ i : Fin n, f (p.2 i))| =
          4 * |f p.1| ^ 3 * |∑ i : Fin n, f (p.2 i)| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      rw [h3]
      have h4 : |f p.1| ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
      have hpos : 0 ≤ 4 * L ^ 3 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h2
        (abs_nonneg _) hpos
    have hG3i : Integrable G3 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := 6 * L ^ 2 * ((n : ℝ) * L) ^ 2) hG3m
        (by positivity) (fun p => ?_)
      simp only [G3]
      have h1 : |f p.1| ≤ L := hL p.1
      have h2 : |∑ i : Fin n, f (p.2 i)| ≤ (n : ℝ) * L := hS_bd p.2
      have h3 : |6 * (f p.1) ^ 2 * (∑ i : Fin n, f (p.2 i)) ^ 2| =
          6 * |f p.1| ^ 2 * |∑ i : Fin n, f (p.2 i)| ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
      rw [h3]
      have h4 : |f p.1| ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h5 : |∑ i : Fin n, f (p.2 i)| ^ 2 ≤ ((n : ℝ) * L) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) h5
        (by positivity) (by positivity)
    have hG4i : Integrable G4 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := 4 * L * ((n : ℝ) * L) ^ 3) hG4m
        (by positivity) (fun p => ?_)
      simp only [G4]
      have h1 : |f p.1| ≤ L := hL p.1
      have h2 : |∑ i : Fin n, f (p.2 i)| ≤ (n : ℝ) * L := hS_bd p.2
      have h3 : |4 * f p.1 * (∑ i : Fin n, f (p.2 i)) ^ 3| =
          4 * |f p.1| * |∑ i : Fin n, f (p.2 i)| ^ 3 := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      rw [h3]
      have h5 : |∑ i : Fin n, f (p.2 i)| ^ 3 ≤ ((n : ℝ) * L) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) h2 3
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h5
        (by positivity) (by positivity)
    have hG5i : Integrable G5 (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
      refine integrable_of_bounded_prob (C := ((n : ℝ) * L) ^ 4) hG5m
        (by positivity) (fun p => ?_)
      simp only [G5]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (∑ i : Fin n, f (p.2 i)) ^ 4)]
      have h := pow_le_pow_left₀ (abs_nonneg (∑ i : Fin n, f (p.2 i))) (hS_bd p.2) 4
      rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (∑ i : Fin n, f (p.2 i)) ^ 4)] at h
      exact h
    -- peel and expand
    rw [peel_iid_sum_fourth hf hL0 hL]
    have hsplit : ∀ (p : X × (Fin n → X)),
        (∑ i : Fin (n + 1), f (Fin.cons (α := fun _ : Fin (n + 1) => X) p.1 p.2 i)) ^ 4 =
          G1 p + G2 p + G3 p + G4 p + G5 p := by
      intro p
      rw [Fin.sum_univ_succ]
      change (f p.1 + ∑ i : Fin n, f (p.2 i)) ^ 4 = _
      simp only [G1, G2, G3, G4, G5]
      ring
    simp_rw [hsplit]
    -- split the five-term integral
    have hstep34 : (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p + G4 p + G5 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p + G4 p
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G5 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := fun p : X × (Fin n → X) => G1 p + G2 p + G3 p + G4 p)
        (g := fun p : X × (Fin n → X) => G5 p)
        (hG1i.add hG2i |>.add hG3i |>.add hG4i) hG5i
    have hstep23 : (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p + G4 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G4 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := fun p : X × (Fin n → X) => G1 p + G2 p + G3 p)
        (g := fun p : X × (Fin n → X) => G4 p)
        (hG1i.add hG2i |>.add hG3i) hG4i
    have hstep12 : (∫ p : X × (Fin n → X), G1 p + G2 p + G3 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p + G2 p
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G3 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := fun p : X × (Fin n → X) => G1 p + G2 p)
        (g := fun p : X × (Fin n → X) => G3 p) (hG1i.add hG2i) hG3i
    have hstep01 : (∫ p : X × (Fin n → X), G1 p + G2 p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)))
        = (∫ p : X × (Fin n → X), G1 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))) +
          ∫ p : X × (Fin n → X), G2 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      integral_add (f := G1) (g := G2) hG1i hG2i
    rw [hstep34, hstep23, hstep12, hstep01]
    -- identify each integral
    have hI1 : ∫ p : X × (Fin n → X), G1 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = m4 := by
      have h := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => (f x) ^ 4) (fun _ => (1 : ℝ))
      simpa [G1, m4] using h
    have hI2 : ∫ p : X × (Fin n → X), G2 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = 0 := by
      have hfun : G2 = fun p : X × (Fin n → X) =>
          (4 * (f p.1) ^ 3) * (∑ i : Fin n, f (p.2 i)) := by
        funext p; rfl
      rw [hfun]
      have h := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => 4 * (f x) ^ 3) (fun rest => ∑ i : Fin n, f (rest i))
      rw [show ∫ p : X × (Fin n → X), (4 * (f p.1) ^ 3) * (∑ i : Fin n, f (p.2 i))
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = _ from h]
      rw [hfirst, mul_zero]
    have hI3 : ∫ p : X × (Fin n → X), G3 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = 6 * m2 * ((n : ℝ) * m2) := by
      have hfun : G3 = fun p : X × (Fin n → X) =>
          (6 * (f p.1) ^ 2) * ((∑ i : Fin n, f (p.2 i)) ^ 2) := by
        funext p; rfl
      rw [hfun]
      have h := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => 6 * (f x) ^ 2) (fun rest => (∑ i : Fin n, f (rest i)) ^ 2)
      rw [show ∫ p : X × (Fin n → X), (6 * (f p.1) ^ 2) * ((∑ i : Fin n, f (p.2 i)) ^ 2)
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = _ from h]
      rw [integral_const_mul, hsecond]
    have hI4 : ∫ p : X × (Fin n → X), G4 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = 0 := by
      have hfun : G4 = fun p : X × (Fin n → X) =>
          (4 * f p.1) * ((∑ i : Fin n, f (p.2 i)) ^ 3) := by
        funext p; rfl
      rw [hfun]
      have h := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun x => 4 * f x) (fun rest => (∑ i : Fin n, f (rest i)) ^ 3)
      rw [show ∫ p : X × (Fin n → X), (4 * f p.1) * ((∑ i : Fin n, f (p.2 i)) ^ 3)
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = _ from h]
      rw [integral_const_mul, hcent, mul_zero, zero_mul]
    have hI5 : ∫ p : X × (Fin n → X), G5 p ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
        = ∫ rest : Fin n → X, (∑ i : Fin n, f (rest i)) ^ 4
            ∂(Measure.pi fun _ : Fin n => μ) := by
      have hfun : G5 = fun p : X × (Fin n → X) =>
          (1 : ℝ) * (∑ i : Fin n, f (p.2 i)) ^ 4 := by
        funext p; simp [G5]
      rw [hfun]
      have h := integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n => μ)
        (fun _ : X => (1 : ℝ)) (fun rest => (∑ i : Fin n, f (rest i)) ^ 4)
      rw [show ∫ p : X × (Fin n → X), (1 : ℝ) * (∑ i : Fin n, f (p.2 i)) ^ 4
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) = _ from h]
      rw [integral_const, probReal_univ, one_smul, one_mul]
    rw [hI1, hI2, hI3, hI4, hI5, ih]
    simp only [m2, m4]
    push_cast
    ring


lemma integrable_abs_pow {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hfm : Measurable f) {C : ℝ} (hC0 : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) (k : ℕ) :
    Integrable (fun y => (f y) ^ k) ν := by
  refine integrable_of_bounded_prob (C := C ^ k) (hfm.pow_const k) (by positivity) (fun y => ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb y) k

/-- Real Hölder with exponents `4` and `4/3`:
`∫ |f| |g|³ ≤ (∫ f⁴)^{1/4} (∫ g⁴)^{3/4}`. -/
lemma integral_abs_mul_cube_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {f g : Y → ℝ} (hfm : AEMeasurable f ν) (hgm : AEMeasurable g ν)
    (hf4 : Integrable (fun y => (f y) ^ 4) ν) (hg4 : Integrable (fun y => (g y) ^ 4) ν)
    (hint : Integrable (fun y => |f y| * |g y| ^ 3) ν) :
    ∫ y, |f y| * |g y| ^ 3 ∂ν ≤
      (∫ y, (f y) ^ 4 ∂ν) ^ (1 / 4 : ℝ) * (∫ y, (g y) ^ 4 ∂ν) ^ (3 / 4 : ℝ) := by
  have hf4eq0 : (fun y => |f y| ^ 4) = fun y => (f y) ^ 4 := by
    funext y; rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (f y) ^ 4)]
  have hg4eq0 : (fun y => |g y| ^ 4) = fun y => (g y) ^ 4 := by
    funext y; rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (g y) ^ 4)]
  have hf4' : Integrable (fun y => |f y| ^ 4) ν := by rw [hf4eq0]; exact hf4
  have hg4' : Integrable (fun y => |g y| ^ 4) ν := by rw [hg4eq0]; exact hg4
  have hFm : AEMeasurable (fun y => ENNReal.ofReal |f y|) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hfm.abs
  have hGm : AEMeasurable (fun y => ENNReal.ofReal (|g y| ^ 3)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hgm.abs.pow_const 3)
  have hpq : (4 : ℝ).HolderConjugate (4 / 3) := by rw [Real.holderConjugate_iff]; norm_num
  have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (f := fun y => ENNReal.ofReal |f y|) (g := fun y => ENNReal.ofReal (|g y| ^ 3))
    hFm hGm
  have hpow1 : (fun y => (ENNReal.ofReal |f y|) ^ (4 : ℝ)) =
      fun y => ENNReal.ofReal (|f y| ^ 4) := by
    funext y
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num
  have hpow2 : (fun y => (ENNReal.ofReal (|g y| ^ 3)) ^ (4 / 3 : ℝ)) =
      fun y => ENNReal.ofReal (|g y| ^ 4) := by
    funext y
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast (|g y|) 3, ← Real.rpow_mul (abs_nonneg (g y))]
    norm_num
  rw [hpow1, hpow2] at hHold
  have hmul : ∀ y, ENNReal.ofReal |f y| * ENNReal.ofReal (|g y| ^ 3) =
      ENNReal.ofReal (|f y| * |g y| ^ 3) := fun y =>
    (ENNReal.ofReal_mul (abs_nonneg (f y))).symm
  simp only [Pi.mul_apply] at hHold
  simp_rw [hmul] at hHold
  have hli1 : ∫⁻ y, ENNReal.ofReal (|f y| ^ 4) ∂ν =
      ENNReal.ofReal (∫ y, |f y| ^ 4 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hf4' (Eventually.of_forall fun y => by positivity)).symm
  have hli2 : ∫⁻ y, ENNReal.ofReal (|g y| ^ 4) ∂ν =
      ENNReal.ofReal (∫ y, |g y| ^ 4 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hg4' (Eventually.of_forall fun y => by positivity)).symm
  have hli3 : ∫⁻ y, ENNReal.ofReal (|f y| * |g y| ^ 3) ∂ν =
      ENNReal.ofReal (∫ y, |f y| * |g y| ^ 3 ∂ν) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity)).symm
  rw [hli1, hli2, hli3] at hHold
  have hFnn : 0 ≤ ∫ y, |f y| ^ 4 ∂ν := integral_nonneg fun y => by positivity
  have hGnn : 0 ≤ ∫ y, |g y| ^ 4 ∂ν := integral_nonneg fun y => by positivity
  have h1 : ENNReal.ofReal ((∫ y, |f y| ^ 4 ∂ν) ^ (1 / 4 : ℝ)) =
      (ENNReal.ofReal (∫ y, |f y| ^ 4 ∂ν)) ^ (1 / 4 : ℝ) :=
    (ENNReal.ofReal_rpow_of_nonneg hFnn (by norm_num)).symm
  have h2 : ENNReal.ofReal ((∫ y, |g y| ^ 4 ∂ν) ^ (3 / 4 : ℝ)) =
      (ENNReal.ofReal (∫ y, |g y| ^ 4 ∂ν)) ^ (3 / 4 : ℝ) :=
    (ENNReal.ofReal_rpow_of_nonneg hGnn (by norm_num)).symm
  rw [show (1 / ((4 : ℝ) / 3)) = (3 / 4 : ℝ) by norm_num] at hHold
  rw [← h1, ← h2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hFnn _)] at hHold
  have hRHS0 : 0 ≤ (∫ y, |f y| ^ 4 ∂ν) ^ (1 / 4 : ℝ) *
      (∫ y, |g y| ^ 4 ∂ν) ^ (3 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hFnn _) (Real.rpow_nonneg hGnn _)
  have hle := (ENNReal.ofReal_le_ofReal_iff hRHS0).mp hHold
  have hf4eq : ∫ y, |f y| ^ 4 ∂ν = ∫ y, (f y) ^ 4 ∂ν := by
    apply integral_congr_ae; filter_upwards with y; rw [← abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (f y)^4)]
  have hg4eq : ∫ y, |g y| ^ 4 ∂ν = ∫ y, (g y) ^ 4 ∂ν := by
    apply integral_congr_ae; filter_upwards with y; rw [← abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (g y)^4)]
  rwa [hf4eq, hg4eq] at hle

end IidMoments

end RieszChaos.ProofsB.M2PairFourth
