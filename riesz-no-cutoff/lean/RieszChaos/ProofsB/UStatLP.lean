module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Tactic

@[expose] public section

namespace RieszChaos.ProofsB



lemma two_rpow_two_sub_ge_one {p : ℝ} (hp2 : p ≤ 2) : (1 : ℝ) ≤ 2 ^ (2 - p) := by
  have h : (0 : ℝ) ≤ 2 - p := by linarith
  calc (1 : ℝ) = 2 ^ (0 : ℝ) := by simp
    _ ≤ 2 ^ (2 - p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma unit_rpow_le_nonneg {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {t : ℝ} (ht : 0 ≤ t) :
    |1 + t| ^ p ≤ 1 + p * t + 2 ^ (2 - p) * |t| ^ p := by
  have hp0 : 0 < p := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ (2 - p) := two_rpow_two_sub_ge_one hp2
  have hα0 : (0 : ℝ) ≤ p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  have htp : |1 + t| = 1 + t := abs_of_nonneg (by linarith)
  have htp2 : |t| = t := abs_of_nonneg ht
  rw [htp, htp2]
  suffices hle : (1 + t) ^ p ≤ 1 + p * t + t ^ p by
    have hpow_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
    have hC := mul_le_mul_of_nonneg_right hC1 hpow_nonneg
    linarith
  let f : ℝ → ℝ := fun x => 1 + p * x + x ^ p - (1 + x) ^ p
  have hf0 : f 0 = 0 := by
    simp [f, Real.zero_rpow hp0.ne']
  have hc1 : Continuous (fun x : ℝ => 1 + p * x) := by fun_prop
  have hc2 : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp0.le
  have hc3 : Continuous (fun x : ℝ => (1 + x) ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp (by fun_prop)
  have hcont : ContinuousOn f (Set.Ici (0 : ℝ)) :=
    ((hc1.add hc2).sub hc3).continuousOn
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt f (p * (1 + x ^ (p - 1) - (1 + x) ^ (p - 1))) x := by
    intro x hx
    have hd1 : HasDerivAt (fun y : ℝ => 1 + p * y) p x := by
      simpa using ((hasDerivAt_id x).const_mul p).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd3 : HasDerivAt (fun y : ℝ => (1 + y) ^ p) (p * (1 + x) ^ (p - 1)) x := by
      have hinner : HasDerivAt (fun y : ℝ => 1 + y) (1 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hpos : (0 : ℝ) < 1 + x := by linarith
      have h := (Real.hasDerivAt_rpow_const (x := 1 + x) (p := p) (Or.inl hpos.ne')).comp x hinner
      simpa [Function.comp_def] using h
    have hd := (hd1.add hd2).sub hd3
    convert hd using 1
    ring
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (0 : ℝ))) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    have hd := hderiv x hx0
    rw [hd.deriv]
    have hsub : (1 + x) ^ (p - 1) ≤ 1 ^ (p - 1) + x ^ (p - 1) :=
      Real.rpow_add_le_add_rpow (by norm_num) hx0.le hα0 hα1
    rw [Real.one_rpow] at hsub
    have hnn : 0 ≤ 1 + x ^ (p - 1) - (1 + x) ^ (p - 1) := by linarith
    exact mul_nonneg hp0.le hnn
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hderiv_nonneg
  have hge : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hf0] at hge
  have : f t = 1 + p * t + t ^ p - (1 + t) ^ p := rfl
  linarith



lemma unit_rpow_le_le_one {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) ^ p ≤ 1 - p * s + 2 ^ (2 - p) * s ^ p := by
  have hp0 : 0 < p := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ (2 - p) := two_rpow_two_sub_ge_one hp2
  have hα0 : (0 : ℝ) ≤ p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  let k : ℝ → ℝ := fun x => (1 - x) ^ p - (1 - p * x + 2 ^ (2 - p) * x ^ p)
  have hk0 : k 0 = 0 := by
    dsimp [k]
    simp [Real.zero_rpow hp0.ne']
  have hcont : ContinuousOn k (Set.Icc (0 : ℝ) 1) := by
    have hc1 : Continuous (fun x : ℝ => (1 - x) ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp (by fun_prop)
    have hc2 : Continuous (fun x : ℝ => 1 - p * x + 2 ^ (2 - p) * x ^ p) := by
      have hx : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp0.le
      fun_prop
    exact (hc1.sub hc2).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt k (p * (1 - (1 - x) ^ (p - 1) - 2 ^ (2 - p) * x ^ (p - 1))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have h1x : 0 < 1 - x := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => (1 - y) ^ p)
        (p * (1 - x) ^ (p - 1) * (-1)) x := by
      have hinner : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
        have := (hasDerivAt_id x).const_sub (1 : ℝ)
        simpa using this
      have h := (Real.hasDerivAt_rpow_const (x := 1 - x) (p := p) (Or.inl h1x.ne')).comp x hinner
      simpa [Function.comp_def] using h
    have hd2 : HasDerivAt (fun y : ℝ => 1 - p * y) (-p) x := by
      have h := ((hasDerivAt_id x).const_mul p).const_sub (1 : ℝ)
      simpa using h
    have hd3 : HasDerivAt (fun y : ℝ => 2 ^ (2 - p) * y ^ p)
        (2 ^ (2 - p) * (p * x ^ (p - 1))) x := by
      have h := (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx0.ne')).const_mul (2 ^ (2 - p))
      simpa [mul_assoc] using h
    have hd := hd1.sub (hd2.add hd3)
    convert hd using 1
    ring
  have hdiff : DifferentiableOn ℝ k (interior (Set.Icc (0 : ℝ) 1)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), deriv k x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hxle : x ≤ 1 := hx1.le
    have hd := hderiv x hx
    rw [hd.deriv]
    have hsub : (1 : ℝ) ≤ (1 - x) ^ (p - 1) + x ^ (p - 1) := by
      have h := Real.rpow_add_le_add_rpow (a := 1 - x) (b := x) (by linarith) hx0.le hα0 hα1
      have hone : (1 - x) + x = (1 : ℝ) := by ring
      rw [hone, Real.one_rpow] at h
      exact h
    have hxpow_nn : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx0.le _
    have hCpow : x ^ (p - 1) ≤ 2 ^ (2 - p) * x ^ (p - 1) := by
      calc x ^ (p - 1) = 1 * x ^ (p - 1) := (one_mul _).symm
        _ ≤ 2 ^ (2 - p) * x ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hC1 hxpow_nn
    have hge : 1 ≤ (1 - x) ^ (p - 1) + 2 ^ (2 - p) * x ^ (p - 1) := by linarith
    have hnn : 1 - (1 - x) ^ (p - 1) - 2 ^ (2 - p) * x ^ (p - 1) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos hp0.le hnn
  have hanti : AntitoneOn k (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff hderiv_nonpos
  have hle : k s ≤ k 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  rw [hk0] at hle
  dsimp [k] at hle
  linarith

lemma unit_rpow_le_ge_one {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {s : ℝ} (hs1 : 1 ≤ s) :
    (s - 1) ^ p ≤ 1 - p * s + 2 ^ (2 - p) * s ^ p := by
  have hp0 : 0 < p := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ (2 - p) := two_rpow_two_sub_ge_one hp2
  have hα0 : (0 : ℝ) ≤ p - 1 := by linarith
  have hα1 : p - 1 ≤ 1 := by linarith
  let r : ℝ → ℝ := fun x => 1 - p * x + 2 ^ (2 - p) * x ^ p - (x - 1) ^ p
  have hr1 : 0 ≤ r 1 := by
    dsimp [r]
    have hpow : (1 : ℝ) ^ p = 1 := Real.one_rpow p
    have hsub : (1 - 1 : ℝ) ^ p = 0 := by
      rw [sub_self, Real.zero_rpow hp0.ne']
    rw [hpow, hsub, sub_zero, mul_one]
    nlinarith
  have hcont : ContinuousOn r (Set.Ici (1 : ℝ)) := by
    have hc1 : Continuous (fun x : ℝ => 1 - p * x) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => 2 ^ (2 - p) * x ^ p) :=
      (Real.continuous_rpow_const hp0.le).const_mul _
    have hc3 : Continuous (fun x : ℝ => (x - 1) ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp (by fun_prop)
    exact ((hc1.add hc2).sub hc3).continuousOn
  have hderiv : ∀ x : ℝ, 1 < x →
      HasDerivAt r (p * (2 ^ (2 - p) * x ^ (p - 1) - 1 - (x - 1) ^ (p - 1))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => 1 - p * y) (-p) x := by
      have h := ((hasDerivAt_id x).const_mul p).const_sub (1 : ℝ)
      simpa using h
    have hd2 : HasDerivAt (fun y : ℝ => 2 ^ (2 - p) * y ^ p)
        (2 ^ (2 - p) * (p * x ^ (p - 1))) x := by
      have h := (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx0.ne')).const_mul (2 ^ (2 - p))
      simpa [mul_assoc] using h
    have hd3 : HasDerivAt (fun y : ℝ => (y - 1) ^ p) (p * (x - 1) ^ (p - 1)) x := by
      have hinner : HasDerivAt (fun y : ℝ => y - 1) (1 : ℝ) x := by
        simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
      have h := (Real.hasDerivAt_rpow_const (x := x - 1) (p := p) (Or.inl hxm1.ne')).comp x hinner
      simpa [Function.comp_def] using h
    have hd := (hd1.add hd2).sub hd3
    convert hd using 1
    ring
  have hdiff : DifferentiableOn ℝ r (interior (Set.Ici (1 : ℝ))) := by
    intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv r x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hx
    have hd := hderiv x hx1
    rw [hd.deriv]
    -- concavity midpoint
    have hconc := Real.concaveOn_rpow (p := p - 1) hα0 hα1
    have hxm1_nn : 0 ≤ x - 1 := by linarith
    have hmid := hconc.2 (Set.mem_Ici.mpr hxm1_nn)
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at hmid
    have harg : (1 / 2 : ℝ) * (x - 1) + 1 / 2 * 1 = x / 2 := by ring
    rw [harg] at hmid
    have hpow_le : (x / 2) ^ (p - 1) = x ^ (p - 1) * (1 / 2 : ℝ) ^ (p - 1) := by
      rw [Real.div_rpow (by linarith) (by norm_num), one_div, Real.inv_rpow (by norm_num)]
      ring
    rw [hpow_le] at hmid
    have hCeq : 2 ^ (2 - p) = 2 * (1 / 2 : ℝ) ^ (p - 1) := by
      have hhalf : (1 / 2 : ℝ) ^ (p - 1) = (2 ^ (p - 1))⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num)]
      rw [hhalf]
      have h2ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
      rw [show 2 - p = 1 + (-(p - 1)) by ring, Real.rpow_add (by norm_num)]
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_one]
    have hineq : 1 + (x - 1) ^ (p - 1) ≤ 2 ^ (2 - p) * x ^ (p - 1) := by
      rw [hCeq]
      nlinarith
    have hnn : 0 ≤ 2 ^ (2 - p) * x ^ (p - 1) - 1 - (x - 1) ^ (p - 1) := by linarith
    exact mul_nonneg hp0.le hnn
  have hmono : MonotoneOn r (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont hdiff hderiv_nonneg
  have hge : r 1 ≤ r s := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs1) hs1
  dsimp [r] at hge ⊢
  linarith

lemma unit_rpow_le {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (t : ℝ) :
    |1 + t| ^ p ≤ 1 + p * t + 2 ^ (2 - p) * |t| ^ p := by
  rcases lt_or_ge t 0 with htneg | htge
  · set s : ℝ := -t with hsdef
    have hspos : 0 < s := by simp [s]; linarith
    have ht_eq : t = -s := by simp [s]
    have hta : |t| = s := by rw [ht_eq, abs_neg, abs_of_nonneg hspos.le]
    rw [hta, ht_eq]
    rw [show (1 : ℝ) + -s = 1 - s by ring, show p * -s = -(p * s) by ring]
    rcases le_total s 1 with hs1 | hs1
    · have habs : |1 - s| = 1 - s := abs_of_nonneg (by linarith)
      rw [habs]
      exact unit_rpow_le_le_one hp1 hp2 hspos.le hs1
    · have habs : |1 - s| = s - 1 := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      exact unit_rpow_le_ge_one hp1 hp2 hs1
  · exact unit_rpow_le_nonneg hp1 hp2 htge



lemma abs_add_rpow_le_tangent {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * (a * |a| ^ (p - 2)) * b + 2 ^ (2 - p) * |b| ^ p := by
  have hp0 : 0 < p := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ (2 - p) := two_rpow_two_sub_ge_one hp2
  have hbpow_nn : 0 ≤ |b| ^ p := Real.rpow_nonneg (abs_nonneg b) p
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_add, abs_zero, zero_mul]
    rw [show (0 : ℝ) ^ p = 0 from Real.zero_rpow hp0.ne']
    have hle : |b| ^ p ≤ 2 ^ (2 - p) * |b| ^ p := by
      calc |b| ^ p = 1 * |b| ^ p := (one_mul _).symm
        _ ≤ 2 ^ (2 - p) * |b| ^ p := mul_le_mul_of_nonneg_right hC1 hbpow_nn
    linarith
  · have hapos : 0 < |a| := abs_pos.mpr ha
    set t : ℝ := b / a with htdef
    have hba : a * t = b := by rw [htdef]; field_simp [ha]
    have habs : |a + b| = |a| * |1 + t| := by
      have : a + b = a * (1 + t) := by rw [← hba]; ring
      rw [this, abs_mul]
    have hmain : |a + b| ^ p = |a| ^ p * |1 + t| ^ p := by
      rw [habs, Real.mul_rpow (abs_nonneg a) (abs_nonneg (1 + t))]
    have hunit := unit_rpow_le hp1 hp2 t
    have hposa : 0 ≤ |a| ^ p := Real.rpow_nonneg (abs_nonneg a) p
    have hstep : |a| ^ p * |1 + t| ^ p ≤
        |a| ^ p * (1 + p * t + 2 ^ (2 - p) * |t| ^ p) :=
      mul_le_mul_of_nonneg_left hunit hposa
    have hterm1 : |a| ^ p * t = a * |a| ^ (p - 2) * b := by
      have hpadd : |a| ^ p = |a| ^ (p - 2) * |a| ^ (2 : ℝ) := by
        rw [← Real.rpow_add hapos (p - 2) 2]
        congr 1; ring
      have hsq : |a| ^ (2 : ℝ) = |a| ^ 2 := by norm_num
      rw [hpadd, hsq, htdef]
      have hsqabs : |a| ^ 2 = a * a := by rw [sq_abs]; ring
      rw [hsqabs]
      field_simp [ha]
    have hterm2 : |a| ^ p * |t| ^ p = |b| ^ p := by
      rw [← Real.mul_rpow (x := |a|) (y := |t|) (z := p) (abs_nonneg a) (abs_nonneg t)]
      congr 1
      have htabs : |a| * |t| = |b| := by
        rw [htdef, abs_div]
        field_simp [hapos.ne']
      rw [htabs]
    calc |a + b| ^ p = |a| ^ p * |1 + t| ^ p := hmain
      _ ≤ |a| ^ p * (1 + p * t + 2 ^ (2 - p) * |t| ^ p) := hstep
      _ = |a| ^ p + p * (|a| ^ p * t) + 2 ^ (2 - p) * (|a| ^ p * |t| ^ p) := by ring
      _ = |a| ^ p + p * (a * |a| ^ (p - 2)) * b + 2 ^ (2 - p) * |b| ^ p := by
          rw [hterm1, hterm2]
          ring




open MeasureTheory
open scoped BigOperators ENNReal NNReal

private lemma integrable_add_pointwise {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := by
  refine (hf.add hg).congr ?_
  filter_upwards with x
  rfl

lemma abs_add_rpow_le_two {p : ℝ} (hp1 : 1 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : |a + b| ^ p ≤ (|a| + |b|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 : (|a| + |b|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    let x : NNReal := ⟨|a|, abs_nonneg a⟩
    let y : NNReal := ⟨|b|, abs_nonneg b⟩
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow x y hp1
    have hx : (x : ℝ) = |a| := rfl
    have hy : (y : ℝ) = |b| := rfl
    have hcoe : ((x + y : NNReal) : ℝ) = |a| + |b| := by simp [hx, hy]
    calc (|a| + |b|) ^ p = ((x + y : NNReal) : ℝ) ^ p := by rw [hcoe]
      _ = (((x + y) ^ p : NNReal) : ℝ) := by rw [NNReal.coe_rpow]
      _ ≤ ((2 : NNReal) ^ (p - 1) * (x ^ p + y ^ p) : NNReal) := by
          exact_mod_cast h
      _ = (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
          simp [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_rpow, hx, hy]
  exact h2.trans h3

lemma m15_integrable_of_integrable_abs_rpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : ℝ} (hp1 : 1 ≤ p)
    {g : X → ℝ} (hg_meas : Measurable g) (hg : Integrable (fun x => |g x| ^ p) μ) :
    Integrable g μ := by
  have hmeas : AEStronglyMeasurable g μ := hg_meas.aestronglyMeasurable
  have hmajor : Integrable (fun x => 1 + |g x| ^ p) μ :=
    (integrable_const (1 : ℝ)).add hg
  refine Integrable.mono hmajor hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hnonneg : 0 ≤ 1 + |g x| ^ p := by positivity
  rw [abs_of_nonneg hnonneg]
  set y : ℝ := |g x| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have hle : y ≤ 1 + y ^ p := by
    by_cases h : 1 ≤ y
    · have h1 : y ^ (1 : ℝ) ≤ y ^ p := by
        exact Real.rpow_le_rpow_of_exponent_le h hp1
      rw [Real.rpow_one] at h1
      have h2 : 0 ≤ y ^ p := Real.rpow_nonneg hy0 p
      linarith
    · push Not at h
      have h2 : 0 ≤ y ^ p := Real.rpow_nonneg hy0 p
      linarith
  simpa [hy] using hle

/-- Integrability with respect to `Measure.pi` of a product of integrable coordinate functions. -/
lemma integrable_comp_eval_pi {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} {E : Type*} [NormedAddCommGroup E] {f : X → E}
    (hf : Integrable f μ) (i : Fin n) :
    Integrable (fun Z : Fin n → X => f (Z i)) (Measure.pi (fun _ : Fin n => μ)) := by
  have hf' : Integrable f (Measure.map (fun Z : Fin n → X => Z i) (Measure.pi (fun _ : Fin n => μ))) := by
    rw [measurePreserving_eval (fun _ : Fin n => μ) i |>.map_eq]
    exact hf
  exact hf'.comp_measurable (measurable_pi_apply i)

lemma pi_fin_succ_integral_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (n : ℕ)
    (F : (Fin (n+1) → X) → ℝ) :
    ∫ Z : Fin (n+1) → X, F Z ∂(Measure.pi fun _ : Fin (n+1) => μ)
      = ∫ p : X × (Fin n → X),
          F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm p)
          ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
  have hMP := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← hMP.integral_comp' (f := e.symm)]

lemma sum_piFinSucc_apply {X : Type*} [MeasurableSpace X] (n : ℕ) (f : X → ℝ)
    (x : X) (z : Fin n → X) :
    (∑ i : Fin (n+1), f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm (x, z) i))
      = f x + ∑ i : Fin n, f (z i) := by
  rw [Fin.sum_univ_succ]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]



lemma integral_abs_add_rpow_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {g : X → ℝ} (hg_meas : Measurable g)
    (hg_mem : Integrable (fun x => |g x| ^ p) μ)
    (hg_mean : ∫ x, g x ∂μ = 0) (a : ℝ) :
    Integrable (fun x => |g x + a| ^ p) μ ∧
    ∫ x, |g x + a| ^ p ∂μ ≤ |a| ^ p + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hg_int : Integrable g μ := m15_integrable_of_integrable_abs_rpow hp1 hg_meas hg_mem
  have hC0 : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  -- integrability of the LHS
  have hmajor : Integrable (fun x => (2 : ℝ) ^ (p - 1) * (|g x| ^ p + |a| ^ p)) μ := by
    have h1 : Integrable (fun x => (2 : ℝ) ^ (p - 1) * |g x| ^ p) μ := hg_mem.const_mul _
    have h2 : Integrable (fun x => (2 : ℝ) ^ (p - 1) * |a| ^ p) μ :=
      (integrable_const (|a| ^ p)).const_mul _
    refine (integrable_add_pointwise h1 h2).congr ?_
    filter_upwards with x
    ring
  have hLHS_int : Integrable (fun x => |g x + a| ^ p) μ := by
    refine Integrable.mono hmajor ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hm : Measurable (fun x => |g x + a| ^ p) :=
        (Real.continuous_rpow_const hp0.le).measurable.comp
          (continuous_abs.measurable.comp (hg_meas.add_const a))
      exact hm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_of_nonneg (mul_nonneg hC0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) p)))]
      exact abs_add_rpow_le_two hp1 (g x) a
  -- integrability of RHS majorant
  have hcoef : Integrable (fun x => p * (a * |a| ^ (p - 2)) * g x) μ :=
    hg_int.const_mul _
  have hRHS_int : Integrable (fun x => |a| ^ p + p * (a * |a| ^ (p - 2)) * g x +
      (2 : ℝ) ^ (2 - p) * |g x| ^ p) μ := by
    have h1 : Integrable (fun x => |a| ^ p + p * (a * |a| ^ (p - 2)) * g x) μ :=
      integrable_add_pointwise (integrable_const (|a| ^ p)) hcoef
    have h2 : Integrable (fun x => (2 : ℝ) ^ (2 - p) * |g x| ^ p) μ := hg_mem.const_mul _
    exact integrable_add_pointwise h1 h2
  refine ⟨hLHS_int, ?_⟩
  have hmono := integral_mono hLHS_int hRHS_int (fun x => by
    simpa [add_comm] using abs_add_rpow_le_tangent hp1 hp2 a (g x))
  have hRHS_eq : ∫ x, (|a| ^ p + p * (a * |a| ^ (p - 2)) * g x +
      (2 : ℝ) ^ (2 - p) * |g x| ^ p) ∂μ =
      |a| ^ p + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ := by
    have h1 : Integrable (fun x => |a| ^ p + p * (a * |a| ^ (p - 2)) * g x) μ :=
      integrable_add_pointwise (integrable_const (|a| ^ p)) hcoef
    have h2 : Integrable (fun x => (2 : ℝ) ^ (2 - p) * |g x| ^ p) μ := hg_mem.const_mul _
    rw [integral_add h1 h2]
    have h3 : ∫ x, (|a| ^ p + p * (a * |a| ^ (p - 2)) * g x) ∂μ =
        |a| ^ p := by
      rw [integral_add (integrable_const (|a| ^ p)) hcoef]
      rw [integral_const, integral_const_mul, hg_mean, mul_zero, add_zero]
      simp
    rw [h3, integral_const_mul]
  rw [hRHS_eq] at hmono
  exact hmono

lemma iid_sum_abs_rpow_integral_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {g : X → ℝ} (hg_meas : Measurable g)
    (hg_mem : Integrable (fun x => |g x| ^ p) μ)
    (hg_mean : ∫ x, g x ∂μ = 0) :
    ∀ n : ℕ,
      Integrable (fun Z : Fin n → X => |∑ i : Fin n, g (Z i)| ^ p)
        (Measure.pi fun _ : Fin n => μ) ∧
      ∫ Z : Fin n → X, |∑ i : Fin n, g (Z i)| ^ p ∂(Measure.pi fun _ : Fin n => μ)
        ≤ (2 : ℝ) ^ (2 - p) * (n : ℝ) * ∫ x, |g x| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  intro n
  induction n with
  | zero =>
    have hzero : (fun Z : Fin 0 → X => |∑ i : Fin 0, g (Z i)| ^ p) = fun _ => (0 : ℝ) := by
      funext Z
      simp [Real.zero_rpow hp0.ne']
    constructor
    · rw [hzero]; exact integrable_zero _ _ _
    · rw [hzero]
      simp
  | succ n ih =>
    let μn := Measure.pi (fun _ : Fin n => μ)
    let μs := Measure.pi (fun _ : Fin (n+1) => μ)
    let S : (Fin n → X) → ℝ := fun z => ∑ i : Fin n, g (z i)
    let G : (Fin (n+1) → X) → ℝ := fun Z => |∑ i : Fin (n+1), g (Z i)| ^ p
    let F : X × (Fin n → X) → ℝ := fun q => |g q.1 + S q.2| ^ p
    have hS_meas : Measurable S := by
      exact Finset.measurable_sum _ fun i _ => hg_meas.comp (measurable_pi_apply i)
    -- G composed with e.symm is F
    have hGcomp : (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm) = F := by
      funext q
      have hq := sum_piFinSucc_apply (X := X) n g q.1 q.2
      simp only [Function.comp_apply, G, F, S]
      rw [hq]
    -- integrability of coordinate pieces on product
    have hg_prod : Integrable (fun q : X × (Fin n → X) => |g q.1| ^ p) (μ.prod μn) := by
      have hmap : Measure.map Prod.fst (μ.prod μn) = μ := by
        rw [Measure.map_fst_prod]
        simp [μn]
      have hgmap : Integrable (fun x => |g x| ^ p) (Measure.map Prod.fst (μ.prod μn)) := by
        rw [hmap]; exact hg_mem
      exact hgmap.comp_measurable measurable_fst
    have hS_prod : Integrable (fun q : X × (Fin n → X) => |S q.2| ^ p) (μ.prod μn) := by
      have hmap : Measure.map Prod.snd (μ.prod μn) = μn := by
        rw [Measure.map_snd_prod]
        simp
      have hSmap : Integrable (fun z => |S z| ^ p) (Measure.map Prod.snd (μ.prod μn)) := by
        rw [hmap]; exact ih.1
      exact hSmap.comp_measurable measurable_snd
    -- integrability of F
    have hF_int : Integrable F (μ.prod μn) := by
      have hmajor : Integrable (fun q : X × (Fin n → X) =>
          (2 : ℝ) ^ (p - 1) * (|g q.1| ^ p + |S q.2| ^ p)) (μ.prod μn) := by
        have h1 : Integrable (fun q => (2 : ℝ) ^ (p - 1) * |g q.1| ^ p) (μ.prod μn) :=
          hg_prod.const_mul _
        have h2 : Integrable (fun q => (2 : ℝ) ^ (p - 1) * |S q.2| ^ p) (μ.prod μn) :=
          hS_prod.const_mul _
        refine (integrable_add_pointwise h1 h2).congr ?_
        filter_upwards with q
        ring
      refine Integrable.mono hmajor ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have hm : Measurable F := by
          have hsum : Measurable (fun q : X × (Fin n → X) => g q.1 + S q.2) :=
            (hg_meas.comp measurable_fst).add (hS_meas.comp measurable_snd)
          exact ((Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp hsum))
        exact hm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)))]
        exact abs_add_rpow_le_two hp1 (g q.1) (S q.2)
    -- transfer integrability back to μs
    have hMP := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have hG_int : Integrable G μs := by
      have hiff := hMP.integrable_comp_emb (g := G)
        (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm)
      rw [← hiff]
      rw [hGcomp]
      exact hF_int
    constructor
    · exact hG_int
    · -- integral bound
      have hInt_eq : ∫ Z : Fin (n+1) → X, G Z ∂μs = ∫ q : X × (Fin n → X), F q ∂(μ.prod μn) := by
        rw [pi_fin_succ_integral_eq μ n G]
        change ∫ q : X × (Fin n → X),
          (G ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm) q
          ∂(μ.prod μn) = ∫ q : X × (Fin n → X), F q ∂(μ.prod μn)
        rw [hGcomp]
      rw [hInt_eq]
      rw [integral_prod_symm F hF_int]
      -- now ∫ z, ∫ x, |g x + S z|^p
      have hinner : ∀ z : Fin n → X,
          Integrable (fun x : X => |g x + S z| ^ p) μ ∧
          ∫ x : X, |g x + S z| ^ p ∂μ ≤
            |S z| ^ p + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ :=
        fun z => integral_abs_add_rpow_le hp1 hp2 hg_meas hg_mem hg_mean (S z)
      -- integrability of inner integral as function of z
      have hinner_int : Integrable (fun z : Fin n → X => ∫ x : X, |g x + S z| ^ p ∂μ) μn :=
        hF_int.integral_prod_right
      -- bound the outer integral
      have hJ_nn : 0 ≤ ∫ x, |g x| ^ p ∂μ := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) p
      have hrhs_int : Integrable (fun z : Fin n → X => |S z| ^ p +
          (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ) μn :=
        integrable_add_pointwise ih.1 (integrable_const _)
      have hmono_z : ∫ z : Fin n → X, (∫ x : X, |g x + S z| ^ p ∂μ) ∂μn ≤
          ∫ z : Fin n → X, (|S z| ^ p + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ) ∂μn :=
        integral_mono hinner_int hrhs_int (fun z => (hinner z).2)
      have hrhs_eval : ∫ z : Fin n → X, (|S z| ^ p +
            (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ) ∂μn =
          (∫ z : Fin n → X, |S z| ^ p ∂μn) + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ := by
        change ∫ z : Fin n → X, (|∑ i, g (z i)| ^ p +
            (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ) ∂μn =
          (∫ z : Fin n → X, |∑ i, g (z i)| ^ p ∂μn) +
            (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ
        rw [integral_add ih.1 (integrable_const _)]
        rw [integral_const]
        simp [μn]
      calc ∫ z : Fin n → X, (∫ x : X, F (x, z) ∂μ) ∂μn
          ≤ ∫ z : Fin n → X, (|S z| ^ p +
              (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ) ∂μn := hmono_z
        _ = (∫ z : Fin n → X, |S z| ^ p ∂μn) + (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ := hrhs_eval
        _ ≤ (2 : ℝ) ^ (2 - p) * (n : ℝ) * ∫ x, |g x| ^ p ∂μ +
              (2 : ℝ) ^ (2 - p) * ∫ x, |g x| ^ p ∂μ := by
            gcongr
            exact ih.2
        _ = (2 : ℝ) ^ (2 - p) * ((n + 1 : ℕ) : ℝ) * ∫ x, |g x| ^ p ∂μ := by
            push_cast; ring




open MeasureTheory
open scoped BigOperators ENNReal NNReal

lemma integral_pi_eval_real' {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {n : ℕ} (j : Fin n) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ Z : Fin n → X, f (Z j) ∂(Measure.pi fun _ : Fin n => μ) = ∫ x, f x ∂μ := by
  have hmap := (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq
  have hmap' : Measure.map (fun Z : Fin n → X => Z j) (Measure.pi fun _ : Fin n => μ) = μ := by
    simpa using hmap
  have hmeas : Measurable (fun Z : Fin n → X => Z j) := measurable_pi_apply j
  have hfmap : AEStronglyMeasurable f
      (Measure.map (fun Z : Fin n → X => Z j) (Measure.pi fun _ : Fin n => μ)) := by
    rw [hmap']; exact hf.aestronglyMeasurable
  conv_rhs => rw [← hmap']
  rw [integral_map hmeas.aemeasurable hfmap]

lemma abs_integral_rpow_le_integral_abs_rpow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : ℝ} (hp1 : 1 ≤ p)
    {f : X → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x => |f x| ^ p) μ) :
    |∫ x, f x ∂μ| ^ p ≤ ∫ x, |f x| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hf_int : Integrable f μ := m15_integrable_of_integrable_abs_rpow hp1 hf_meas hf
  have h1 : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := abs_integral_le_integral_abs
  have h2 : |∫ x, f x ∂μ| ^ p ≤ (∫ x, |f x| ∂μ) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
  have hfabs : Integrable (fun x => |f x|) μ := hf_int.norm
  have hJ := ConvexOn.map_integral_le (μ := μ) (s := Set.Ici (0 : ℝ))
    (f := fun x => |f x|) (g := fun y : ℝ => y ^ p)
    (convexOn_rpow hp1)
    ((Real.continuous_rpow_const hp0.le).continuousOn)
    isClosed_Ici
    (Filter.Eventually.of_forall fun x => Set.mem_Ici.mpr (abs_nonneg _))
    hfabs hf
  exact h2.trans hJ

lemma sum_offdiag_succ (n : ℕ) (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i ≠ j then f i j else 0)
      = (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i.succ j.succ else 0)
        + (∑ j : Fin n, f 0 j.succ)
        + (∑ i : Fin n, f i.succ 0) := by
  rw [Fin.sum_univ_succ]
  have h0 : (∑ j : Fin (n+1), if (0 : Fin (n+1)) ≠ j then f 0 j else 0)
      = ∑ j : Fin n, f 0 j.succ := by
    rw [Fin.sum_univ_succ]
    simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_eq_left (Fin.succ_ne_zero x).symm]
  have hsucc : ∀ i : Fin n,
      (∑ j : Fin (n+1), if i.succ ≠ j then f i.succ j else 0)
      = f i.succ 0 + ∑ j : Fin n, if i ≠ j then f i.succ j.succ else 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    rw [ite_eq_left (Fin.succ_ne_zero i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · have hs : i.succ ≠ j.succ := fun e => h (Fin.succ_inj.mp e)
      simp [h, hs]
  rw [h0]
  simp_rw [hsucc]
  rw [Finset.sum_add_distrib]
  abel

/-- Integrability of `|∑ i ∈ s, f i x|^p` from integrability of each term. -/
lemma integrable_abs_finset_sum_rpow {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp1 : 1 ≤ p) (s : Finset ι) {f : ι → X → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf : ∀ i ∈ s, Integrable (fun x => |f i x| ^ p) μ) :
    Integrable (fun x => |∑ i ∈ s, f i x| ^ p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hzero : (fun x : X => |∑ i ∈ (∅ : Finset ι), f i x| ^ p) = fun _ => (0 : ℝ) := by
        funext x; simp [Real.zero_rpow (by linarith : p ≠ 0)]
      rw [hzero]; exact integrable_zero _ _ _
  | insert a s ha ih =>
      have hfa : Integrable (fun x => |f a x| ^ p) μ := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun x => |∑ i ∈ s, f i x| ^ p) μ :=
        ih (fun i hi => hf_meas i (Finset.mem_insert_of_mem hi))
          (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hmajor : Integrable (fun x => (2 : ℝ) ^ (p - 1) * (|f a x| ^ p +
          |∑ i ∈ s, f i x| ^ p)) μ := by
        have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
        have h1 := hfa.const_mul ((2 : ℝ) ^ (p - 1))
        have h2 := hfs.const_mul ((2 : ℝ) ^ (p - 1))
        have h := integrable_add_pointwise h1 h2
        refine h.congr ?_
        filter_upwards with x
        ring
      simp only [Finset.sum_insert ha]
      refine Integrable.mono hmajor ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hm : Measurable (fun x => |f a x + ∑ i ∈ s, f i x| ^ p) := by
          have hfa_m : Measurable (f a) := hf_meas a (Finset.mem_insert_self a s)
          have hsum_m : Measurable (fun x => ∑ i ∈ s, f i x) :=
            Finset.measurable_sum s fun i hi => hf_meas i (Finset.mem_insert_of_mem hi)
          have hadd : Measurable (fun x => f a x + ∑ i ∈ s, f i x) := hfa_m.add hsum_m
          exact (Real.continuous_rpow_const (by linarith : (0:ℝ) ≤ p)).measurable.comp
            (continuous_abs.measurable.comp hadd)
        exact hm.aestronglyMeasurable
      · have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
          abs_of_nonneg (mul_nonneg hA0
            (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (abs_nonneg _) p)))]
        exact abs_add_rpow_le_two hp1 (f a x) (∑ i ∈ s, f i x)


section PairKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {p : ℝ}


private lemma measurable_pair_fst_eval {n : ℕ} (j : Fin n) :
    Measurable (fun q : X × (Fin n → X) => (q.1, q.2 j)) := by fun_prop

private lemma measurable_pair_snd_eval {n : ℕ} (j : Fin n) :
    Measurable (fun q : X × (Fin n → X) => (q.2 j, q.1)) := by fun_prop

private lemma measurable_abs_rpow (hp0 : 0 < p) {Y : Type*} [MeasurableSpace Y]
    {f : Y → ℝ} (hf : Measurable f) : Measurable (fun y => |f y| ^ p) :=
  (Real.continuous_rpow_const hp0.le).measurable.comp (continuous_abs.measurable.comp hf)

lemma integrable_coord_K_left (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} (j : Fin n) {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ) :
    Integrable (fun q : X × (Fin n → X) => |K q.1 (q.2 j)| ^ p)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hp0 : 0 < p := by linarith
  have hfun_meas : Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j)) := by
    have h := hK_meas.comp (measurable_pair_fst_eval (X := X) j)
    simpa [Function.uncurry, Function.comp_def] using h
  have hmeas : AEStronglyMeasurable (fun q : X × (Fin n → X) => |K q.1 (q.2 j)| ^ p)
      (μ.prod ν) :=
    (measurable_abs_rpow hp0 hfun_meas).aestronglyMeasurable
  have hsec : ∀ᵐ x ∂μ, Integrable (fun z : Fin n → X => |K x (z j)| ^ p) ν := by
    filter_upwards with x
    exact integrable_comp_eval_pi μ (hsec_l x) j
  have hu : Integrable (fun x : X => ∫ z : Fin n → X, ‖|K x (z j)| ^ p‖ ∂ν) μ := by
    have hbase : Integrable (fun x : X => ∫ y : X, ‖|K x y| ^ p‖ ∂μ) μ :=
      hK_mem.integral_norm_prod_left
    refine hbase.congr ?_
    filter_upwards with x
    have hnorm : (fun z : Fin n → X => ‖|K x (z j)| ^ p‖) = fun z => |K x (z j)| ^ p := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hnormX : (fun y : X => ‖|K x y| ^ p‖) = fun y => |K x y| ^ p := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    rw [hnormX, hnorm]
    exact (integral_pi_eval_real' μ j (hsec_l x)).symm
  exact (integrable_prod_iff hmeas).mpr ⟨hsec, hu⟩

lemma integrable_coord_K_right (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} (j : Fin n) {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ) :
    Integrable (fun q : X × (Fin n → X) => |K (q.2 j) q.1| ^ p)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hp0 : 0 < p := by linarith
  have hfun_meas : Measurable (fun q : X × (Fin n → X) => K (q.2 j) q.1) := by
    have h := hK_meas.comp (measurable_pair_snd_eval (X := X) j)
    simpa [Function.uncurry, Function.comp_def] using h
  have hmeas : AEStronglyMeasurable (fun q : X × (Fin n → X) => |K (q.2 j) q.1| ^ p)
      (μ.prod ν) :=
    (measurable_abs_rpow hp0 hfun_meas).aestronglyMeasurable
  have hsec : ∀ᵐ x ∂μ, Integrable (fun z : Fin n → X => |K (z j) x| ^ p) ν := by
    filter_upwards with x
    exact integrable_comp_eval_pi μ (hsec_r x) j
  have hu : Integrable (fun x : X => ∫ z : Fin n → X, ‖|K (z j) x| ^ p‖ ∂ν) μ := by
    have hbase : Integrable (fun x : X => ∫ y : X, ‖|K y x| ^ p‖ ∂μ) μ := by
      have h := hK_mem.swap.integral_norm_prod_left
      simpa using h
    refine hbase.congr ?_
    filter_upwards with x
    have hnorm : (fun z : Fin n → X => ‖|K (z j) x| ^ p‖) = fun z => |K (z j) x| ^ p := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hnormX : (fun y : X => ‖|K y x| ^ p‖) = fun y => |K y x| ^ p := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    rw [hnormX, hnorm]
    exact (integral_pi_eval_real' μ j (hsec_r x)).symm
  exact (integrable_prod_iff hmeas).mpr ⟨hsec, hu⟩

lemma integrable_coord_K_pair (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} (j : Fin n) {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ) :
    Integrable (fun q : X × (Fin n → X) => |K q.1 (q.2 j) + K (q.2 j) q.1| ^ p)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hp0 : 0 < p := by linarith
  have hL := integrable_coord_K_left μ hp1 hp2 j hK_meas hK_mem hsec_l
  have hR := integrable_coord_K_right μ hp1 hp2 j hK_meas hK_mem hsec_r
  have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
  have hmajor : Integrable (fun q : X × (Fin n → X) =>
      (2 : ℝ) ^ (p - 1) * (|K q.1 (q.2 j)| ^ p + |K (q.2 j) q.1| ^ p)) (μ.prod ν) := by
    have h1 := hL.const_mul ((2 : ℝ) ^ (p - 1))
    have h2 := hR.const_mul ((2 : ℝ) ^ (p - 1))
    refine (integrable_add_pointwise h1 h2).congr ?_
    filter_upwards with q
    ring
  have hsum_meas : Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j) + K (q.2 j) q.1) := by
    have h1 : Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j)) :=
      (by
        have h := hK_meas.comp (measurable_pair_fst_eval (X := X) j)
        simpa [Function.uncurry, Function.comp_def] using h)
    have h2 : Measurable (fun q : X × (Fin n → X) => K (q.2 j) q.1) :=
      (by
        have h := hK_meas.comp (measurable_pair_snd_eval (X := X) j)
        simpa [Function.uncurry, Function.comp_def] using h)
    exact h1.add h2
  refine Integrable.mono hmajor (measurable_abs_rpow hp0 hsum_meas).aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
    abs_of_nonneg (mul_nonneg hA0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (abs_nonneg _) p)))]
  exact abs_add_rpow_le_two hp1 (K q.1 (q.2 j)) (K (q.2 j) q.1)

/-- The kernel `h(x,z) = ∑_j (K(x,z_j) + K(z_j,x))` appearing when one
coordinate is split off the off-diagonal ordered pair sum. -/
noncomputable def pairSplitKernel {n : ℕ} (K : X → X → ℝ) (q : X × (Fin n → X)) : ℝ :=
  ∑ j : Fin n, (K q.1 (q.2 j) + K (q.2 j) q.1)

lemma measurable_pairSplitKernel {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) :
    Measurable (pairSplitKernel (X := X) (n := n) K) := by
  unfold pairSplitKernel
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j)) := by
    have h := hK_meas.comp (measurable_pair_fst_eval (X := X) j)
    simpa [Function.uncurry, Function.comp_def] using h
  have h2 : Measurable (fun q : X × (Fin n → X) => K (q.2 j) q.1) := by
    have h := hK_meas.comp (measurable_pair_snd_eval (X := X) j)
    simpa [Function.uncurry, Function.comp_def] using h
  exact h1.add h2

lemma integrable_pairSplitKernel_rpow (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ) :
    Integrable (fun q : X × (Fin n → X) => |pairSplitKernel (X := X) (n := n) K q| ^ p)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  let ν := Measure.pi fun _ : Fin n => μ
  have hp0 : 0 < p := by linarith
  have hf_meas : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j) + K (q.2 j) q.1) := by
    intro j _
    have h1 : Measurable (fun q : X × (Fin n → X) => K q.1 (q.2 j)) :=
      (by
        have h := hK_meas.comp (measurable_pair_fst_eval (X := X) j)
        simpa [Function.uncurry, Function.comp_def] using h)
    have h2 : Measurable (fun q : X × (Fin n → X) => K (q.2 j) q.1) :=
      (by
        have h := hK_meas.comp (measurable_pair_snd_eval (X := X) j)
        simpa [Function.uncurry, Function.comp_def] using h)
    exact h1.add h2
  have hf_int : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun q : X × (Fin n → X) => |K q.1 (q.2 j) + K (q.2 j) q.1| ^ p) (μ.prod ν) := by
    intro j _
    exact integrable_coord_K_pair μ hp1 hp2 j hK_meas hK_mem hsec_l hsec_r
  have h := integrable_abs_finset_sum_rpow (μ := μ.prod ν) hp1 Finset.univ hf_meas hf_int
  simpa [pairSplitKernel] using h

lemma measurable_pairSplitKernel_section {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) (z : Fin n → X) :
    Measurable (fun x : X => pairSplitKernel (X := X) (n := n) K (x, z)) := by
  unfold pairSplitKernel
  refine Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable (fun x : X => K x (z j)) := by
    have hpair : Measurable (fun x : X => (x, z j)) := by fun_prop
    have h := hK_meas.comp hpair
    simpa [Function.uncurry, Function.comp_def] using h
  have h2 : Measurable (fun x : X => K (z j) x) := by
    have hpair : Measurable (fun x : X => (z j, x)) := by fun_prop
    have h := hK_meas.comp hpair
    simpa [Function.uncurry, Function.comp_def] using h
  exact h1.add h2

lemma integrable_pairSplitKernel_section_rpow (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ) (z : Fin n → X) :
    Integrable (fun x : X => |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p) μ := by
  have hp0 : 0 < p := by linarith
  have hf_meas : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Measurable (fun x : X => K x (z j) + K (z j) x) := by
    intro j _
    have h1 : Measurable (fun x : X => K x (z j)) := by
      have hpair : Measurable (fun x : X => (x, z j)) := by fun_prop
      have h := hK_meas.comp hpair
      simpa [Function.uncurry, Function.comp_def] using h
    have h2 : Measurable (fun x : X => K (z j) x) := by
      have hpair : Measurable (fun x : X => (z j, x)) := by fun_prop
      have h := hK_meas.comp hpair
      simpa [Function.uncurry, Function.comp_def] using h
    exact h1.add h2
  have hf_int : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x : X => |K x (z j) + K (z j) x| ^ p) μ := by
    intro j _
    have hL := hsec_r (z j)
    have hR := hsec_l (z j)
    have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) _
    have hmajor : Integrable (fun x : X =>
        (2 : ℝ) ^ (p - 1) * (|K x (z j)| ^ p + |K (z j) x| ^ p)) μ := by
      have h1 := hL.const_mul ((2 : ℝ) ^ (p - 1))
      have h2 := hR.const_mul ((2 : ℝ) ^ (p - 1))
      refine (integrable_add_pointwise h1 h2).congr ?_
      filter_upwards with x; ring
    have hsum_meas : Measurable (fun x : X => K x (z j) + K (z j) x) := hf_meas j (Finset.mem_univ j)
    refine Integrable.mono hmajor (measurable_abs_rpow hp0 hsum_meas).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      abs_of_nonneg (mul_nonneg hA0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (abs_nonneg _) p)))]
    exact abs_add_rpow_le_two hp1 (K x (z j)) (K (z j) x)
  have h := integrable_abs_finset_sum_rpow (μ := μ) hp1 Finset.univ hf_meas hf_int
  simpa [pairSplitKernel] using h

lemma pairSplitKernel_mean_zero (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ)
    (hK_center_l : ∀ x, ∫ y, K x y ∂μ = 0)
    (hK_center_r : ∀ y, ∫ x, K x y ∂μ = 0)
    (z : Fin n → X) :
    ∫ x : X, pairSplitKernel (X := X) (n := n) K (x, z) ∂μ = 0 := by
  have hp0 : 0 < p := by linarith
  have hsec1_int : ∀ j : Fin n, Integrable (fun x : X => K x (z j)) μ := by
    intro j
    have hm : Measurable (fun x : X => K x (z j)) := by
      have hpair : Measurable (fun x : X => (x, z j)) := by fun_prop
      have h := hK_meas.comp hpair
      simpa [Function.uncurry, Function.comp_def] using h
    exact m15_integrable_of_integrable_abs_rpow hp1 hm (hsec_r (z j))
  have hsec2_int : ∀ j : Fin n, Integrable (fun x : X => K (z j) x) μ := by
    intro j
    have hm : Measurable (fun x : X => K (z j) x) := by
      have hpair : Measurable (fun x : X => (z j, x)) := by fun_prop
      have h := hK_meas.comp hpair
      simpa [Function.uncurry, Function.comp_def] using h
    exact m15_integrable_of_integrable_abs_rpow hp1 hm (hsec_l (z j))
  unfold pairSplitKernel
  rw [integral_finsetSum _ (fun j _ => integrable_add_pointwise (hsec1_int j) (hsec2_int j))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_add (hsec1_int j) (hsec2_int j), hK_center_r (z j), hK_center_l (z j), add_zero]

lemma pairSplitKernel_rpow_integral_le (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ)
    (hK_center_l : ∀ x, ∫ y, K x y ∂μ = 0)
    (hK_center_r : ∀ y, ∫ x, K x y ∂μ = 0) :
    ∫ q : X × (Fin n → X), |pairSplitKernel (X := X) (n := n) K q| ^ p
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ))
      ≤ 4 * (n : ℝ) * ∫ q : X × X, |K q.1 q.2| ^ p ∂(μ.prod μ) := by
  let ν := Measure.pi fun _ : Fin n => μ
  let A : ℝ := (2 : ℝ) ^ (p - 1)
  let B : ℝ := (2 : ℝ) ^ (2 - p)
  let J : ℝ := ∫ q : X × X, |K q.1 q.2| ^ p ∂(μ.prod μ)
  have hp0 : 0 < p := by linarith
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hAB : A * B = 2 := by
    dsimp [A, B]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h : p - 1 + (2 - p) = (1 : ℝ) := by ring
    rw [h, Real.rpow_one]
  -- bound on g_x sections
  have hgx_bound : ∀ x : X,
      ∫ y : X, |K x y + K y x| ^ p ∂μ ≤
        A * (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ) := by
    intro x
    have hmajor : Integrable (fun y : X => A * (|K x y| ^ p + |K y x| ^ p)) μ := by
      have h1 := (hsec_l x).const_mul A
      have h2 := (hsec_r x).const_mul A
      refine (integrable_add_pointwise h1 h2).congr ?_
      filter_upwards with y; ring
    have hg_meas : Measurable (fun y : X => K x y + K y x) := by
      have h1 : Measurable (fun y : X => K x y) := by
        have hpair : Measurable (fun y : X => (x, y)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      have h2 : Measurable (fun y : X => K y x) := by
        have hpair : Measurable (fun y : X => (y, x)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      exact h1.add h2
    have hg_int : Integrable (fun y : X => |K x y + K y x| ^ p) μ := by
      refine Integrable.mono hmajor (measurable_abs_rpow hp0 hg_meas).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_of_nonneg (mul_nonneg hA0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) p)))]
      exact abs_add_rpow_le_two hp1 (K x y) (K y x)
    have hlin := integral_mono hg_int hmajor (fun y => abs_add_rpow_le_two hp1 (K x y) (K y x))
    calc ∫ y : X, |K x y + K y x| ^ p ∂μ
        ≤ ∫ y : X, A * (|K x y| ^ p + |K y x| ^ p) ∂μ := hlin
      _ = A * (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ) := by
          rw [integral_const_mul, integral_add (hsec_l x) (hsec_r x)]
  -- pointwise bound in x via iid lemma
  have hL_bound : ∀ x : X,
      (∫ Z : Fin n → X, |pairSplitKernel (X := X) (n := n) K (x, Z)| ^ p ∂ν)
        ≤ B * (n : ℝ) *
          (A * (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ)) := by
    intro x
    have hg_meas : Measurable (fun y : X => K x y + K y x) := by
      have h1 : Measurable (fun y : X => K x y) := by
        have hpair : Measurable (fun y : X => (x, y)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      have h2 : Measurable (fun y : X => K y x) := by
        have hpair : Measurable (fun y : X => (y, x)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      exact h1.add h2
    have hg_Lp : Integrable (fun y : X => |K x y + K y x| ^ p) μ := by
      have hmajor : Integrable (fun y : X => A * (|K x y| ^ p + |K y x| ^ p)) μ := by
        have h1 := (hsec_l x).const_mul A
        have h2 := (hsec_r x).const_mul A
        refine (integrable_add_pointwise h1 h2).congr ?_
        filter_upwards with y; ring
      refine Integrable.mono hmajor (measurable_abs_rpow hp0 hg_meas).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_of_nonneg (mul_nonneg hA0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) p)))]
      exact abs_add_rpow_le_two hp1 (K x y) (K y x)
    have hg_mean : ∫ y : X, (K x y + K y x) ∂μ = 0 := by
      have h1 : Measurable (fun y : X => K x y) := by
        have hpair : Measurable (fun y : X => (x, y)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      have h2 : Measurable (fun y : X => K y x) := by
        have hpair : Measurable (fun y : X => (y, x)) := by fun_prop
        have h := hK_meas.comp hpair
        simpa [Function.uncurry, Function.comp_def] using h
      have hi1 := m15_integrable_of_integrable_abs_rpow hp1 h1 (hsec_l x)
      have hi2 := m15_integrable_of_integrable_abs_rpow hp1 h2 (hsec_r x)
      rw [integral_add hi1 hi2, hK_center_l x, hK_center_r x, add_zero]
    have hx := (iid_sum_abs_rpow_integral_le μ hp1 hp2 hg_meas hg_Lp hg_mean n).2
    have hsum_eq : (fun Z : Fin n → X => |∑ i : Fin n, (K x (Z i) + K (Z i) x)| ^ p)
        = fun Z : Fin n → X => |pairSplitKernel (X := X) (n := n) K (x, Z)| ^ p := by
      funext Z
      simp [pairSplitKernel]
    rw [hsum_eq] at hx
    have hlein := hgx_bound x
    have hBn0 : 0 ≤ B * (n : ℝ) := mul_nonneg hB0 (Nat.cast_nonneg n)
    have hx' : (∫ Z : Fin n → X, |pairSplitKernel (X := X) (n := n) K (x, Z)| ^ p ∂ν)
        ≤ (B * (n : ℝ)) * ∫ y : X, |K x y + K y x| ^ p ∂μ := by
      have hB_eq : B = (2 : ℝ) ^ (2 - p) := rfl
      rw [hB_eq]
      calc (∫ Z : Fin n → X, |pairSplitKernel (X := X) (n := n) K (x, Z)| ^ p ∂ν)
          ≤ (2 : ℝ) ^ (2 - p) * (n : ℝ) *
              ∫ y : X, |K x y + K y x| ^ p ∂μ := hx
        _ = (2 : ℝ) ^ (2 - p) * (n : ℝ) *
              ∫ y : X, |K x y + K y x| ^ p ∂μ := rfl
    refine hx'.trans ?_
    exact mul_le_mul_of_nonneg_left hlein hBn0
  -- L and U integrability
  let L : X → ℝ := fun x => ∫ Z : Fin n → X, |pairSplitKernel (X := X) (n := n) K (x, Z)| ^ p ∂ν
  let U : X → ℝ := fun x => A * (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ)
  have hsplit_meas : Measurable (fun q : X × (Fin n → X) => |pairSplitKernel (X := X) (n := n) K q| ^ p) :=
    measurable_abs_rpow hp0 (measurable_pairSplitKernel hK_meas)
  have hL_asm : AEStronglyMeasurable L μ := by
    simpa [L] using hsplit_meas.aestronglyMeasurable.integral_prod_right'
  have hu1_int : Integrable (fun x : X => ∫ y : X, |K x y| ^ p ∂μ) μ := by
    have hbase := hK_mem.integral_norm_prod_left
    refine hbase.congr ?_
    filter_upwards with x
    have hfun_eq : (fun y : X => ‖|K x y| ^ p‖) = fun y => |K x y| ^ p := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    rw [hfun_eq]
  have hu2_int : Integrable (fun x : X => ∫ y : X, |K y x| ^ p ∂μ) μ := by
    have hbase := hK_mem.swap.integral_norm_prod_left
    have hbase' : Integrable (fun x : X => ∫ y : X, ‖|K y x| ^ p‖ ∂μ) μ := by
      simpa [Function.comp_def] using hbase
    refine hbase'.congr ?_
    filter_upwards with x
    have hfun_eq : (fun y : X => ‖|K y x| ^ p‖) = fun y => |K y x| ^ p := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    rw [hfun_eq]
  have hU_int : Integrable U μ := by
    dsimp [U]
    have h := integrable_add_pointwise hu1_int hu2_int
    exact h.const_mul A
  have hJ_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hL_major_int : Integrable (fun x : X => B * (n : ℝ) * U x) μ :=
    hU_int.const_mul _
  have hL_int : Integrable L μ := by
    refine Integrable.mono hL_major_int hL_asm ?_
    filter_upwards with x
    have hL_nn : 0 ≤ L x :=
      integral_nonneg fun Z => Real.rpow_nonneg (abs_nonneg _) p
    have hU_nn : 0 ≤ U x := by
      dsimp [U]
      exact mul_nonneg hA0 (add_nonneg
        (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) p)
        (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) p))
    have hmajor_nn : 0 ≤ B * (n : ℝ) * U x := mul_nonneg (mul_nonneg hB0 (Nat.cast_nonneg n)) hU_nn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL_nn, abs_of_nonneg hmajor_nn]
    exact hL_bound x
  -- evaluate integral of U
  have hU_integral : ∫ x : X, U x ∂μ = 2 * A * J := by
    have h1 : ∫ x : X, (∫ y : X, |K x y| ^ p ∂μ) ∂μ = J := by
      dsimp [J]
      exact (integral_prod (fun q : X × X => |K q.1 q.2| ^ p) hK_mem).symm
    have h2 : ∫ x : X, (∫ y : X, |K y x| ^ p ∂μ) ∂μ = J := by
      have h1' : ∫ x : X, (∫ y : X, |K y x| ^ p ∂μ) ∂μ =
          ∫ q : X × X, |K q.2 q.1| ^ p ∂(μ.prod μ) :=
        (integral_prod (fun q : X × X => |K q.2 q.1| ^ p) hK_mem.swap).symm
      rw [h1']
      have hswap := integral_prod_swap (μ := μ) (ν := μ)
        (f := fun q : X × X => |K q.1 q.2| ^ p)
      dsimp [J]
      simpa using hswap
    have hsum : ∫ x : X, (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ) ∂μ = J + J := by
      rw [integral_add hu1_int hu2_int, h1, h2]
    calc ∫ x : X, U x ∂μ
        = A * ∫ x : X, (∫ y : X, |K x y| ^ p ∂μ + ∫ y : X, |K y x| ^ p ∂μ) ∂μ := by
            dsimp [U]
            rw [integral_const_mul]
      _ = A * (J + J) := by rw [hsum]
      _ = 2 * A * J := by ring
  -- integrate the pointwise bound
  have hmain : ∫ q : X × (Fin n → X), |pairSplitKernel (X := X) (n := n) K q| ^ p ∂(μ.prod ν)
      = ∫ x : X, L x ∂μ := by
    have hint := integrable_pairSplitKernel_rpow (μ := μ) (n := n) hp1 hp2 hK_meas hK_mem hsec_l hsec_r
    exact integral_prod (fun q : X × (Fin n → X) => |pairSplitKernel (X := X) (n := n) K q| ^ p) hint
  have hbound_int : ∫ x : X, L x ∂μ ≤ ∫ x : X, B * (n : ℝ) * U x ∂μ :=
    integral_mono hL_int hL_major_int (fun x => hL_bound x)
  have hmajor_eval : ∫ x : X, B * (n : ℝ) * U x ∂μ =
      B * (n : ℝ) * (2 * A * J) := by
    rw [integral_const_mul, hU_integral]
  rw [hmain]
  calc ∫ x : X, L x ∂μ
      ≤ ∫ x : X, B * (n : ℝ) * U x ∂μ := hbound_int
    _ = B * (n : ℝ) * (2 * A * J) := hmajor_eval
    _ = 4 * (n : ℝ) * J := by
        have : B * (n : ℝ) * (2 * A * J) = (2 * (A * B)) * (n : ℝ) * J := by ring
        rw [this, hAB]
        ring

lemma piFinSuccAbove_symm_eq_cons {n : ℕ} (x : X) (z : Fin n → X) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm (x, z) =
      Fin.cons x z := by
  ext i
  cases i using Fin.cases with
  | zero => simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.cons_zero]
  | succ j => simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.cons_succ]

noncomputable def offdiagPairSum {n : ℕ} (K : X → X → ℝ) (Z : Fin n → X) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then K (Z i) (Z j) else 0

lemma offdiagPairSum_succ {n : ℕ} (K : X → X → ℝ) (x : X) (z : Fin n → X) :
    offdiagPairSum K (Fin.cons x z) =
      offdiagPairSum K z + pairSplitKernel K (x, z) := by
  let w : Fin (n+1) → X := Fin.cons (α := fun _ : Fin (n+1) => X) x z
  have hw0 : w 0 = x := by simp [w]
  have hws : ∀ i : Fin n, w i.succ = z i := by intro i; simp [w]
  have h := sum_offdiag_succ n (fun i j => K (w i) (w j))
  have h' : offdiagPairSum K w =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then K (z i) (z j) else 0) +
        (∑ j : Fin n, K x (z j)) + (∑ i : Fin n, K (z i) x) := by
    simpa [offdiagPairSum, hw0, hws] using h
  have hsplit : pairSplitKernel K (x, z) =
      (∑ j : Fin n, K x (z j)) + (∑ i : Fin n, K (z i) x) := by
    dsimp [pairSplitKernel]
    rw [Finset.sum_add_distrib]
  rw [show offdiagPairSum K (Fin.cons x z) = offdiagPairSum K w from rfl, h', hsplit]
  dsimp [offdiagPairSum]
  ring

lemma measurable_offdiagPairSum {n : ℕ} {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K)) :
    Measurable (offdiagPairSum (X := X) (n := n) K) := by
  unfold offdiagPairSum
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases hij : i ≠ j
  · have htrue : (fun Z : Fin n → X => if i ≠ j then K (Z i) (Z j) else 0)
        = fun Z : Fin n → X => K (Z i) (Z j) := by
      funext Z
      rw [if_pos hij]
    rw [htrue]
    have hpair : Measurable (fun Z : Fin n → X => (Z i, Z j)) := by fun_prop
    have h := hK_meas.comp hpair
    simpa [Function.uncurry, Function.comp_def] using h
  · have hzero : (fun Z : Fin n → X => if i ≠ j then K (Z i) (Z j) else 0) = fun _ => 0 := by
      funext Z; exact if_neg hij
    rw [hzero]
    exact measurable_const

lemma offdiagPairSum_rpow_integral_le (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {K : X → X → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_mem : Integrable (fun q : X × X => |K q.1 q.2| ^ p) (μ.prod μ))
    (hsec_l : ∀ x, Integrable (fun y => |K x y| ^ p) μ)
    (hsec_r : ∀ y, Integrable (fun x => |K x y| ^ p) μ)
    (hK_center_l : ∀ x, ∫ y, K x y ∂μ = 0)
    (hK_center_r : ∀ y, ∫ x, K x y ∂μ = 0) :
    ∀ n : ℕ,
      Integrable (fun Z : Fin n → X => |offdiagPairSum (X := X) (n := n) K Z| ^ p)
        (Measure.pi fun _ : Fin n => μ) ∧
      ∫ Z : Fin n → X, |offdiagPairSum (X := X) (n := n) K Z| ^ p
          ∂(Measure.pi fun _ : Fin n => μ)
        ≤ 4 * (n : ℝ) ^ 2 * ∫ q : X × X, |K q.1 q.2| ^ p ∂(μ.prod μ) := by
  have hp0 : 0 < p := by linarith
  let A : ℝ := (2 : ℝ) ^ (p - 1)
  let B : ℝ := (2 : ℝ) ^ (2 - p)
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by norm_num) _
  have hB_le_two : B ≤ 2 := by
    dsimp [B]
    have h1 : 2 - p ≤ (1 : ℝ) := by linarith
    calc (2 : ℝ) ^ (2 - p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = 2 := by rw [Real.rpow_one]
  have hp0' : 0 < p := hp0
  intro n
  induction n with
  | zero =>
    have hzero : (fun Z : Fin 0 → X => |offdiagPairSum (X := X) (n := 0) K Z| ^ p) = fun _ => (0 : ℝ) := by
      funext Z
      simp [offdiagPairSum, Real.zero_rpow hp0.ne']
    constructor
    · rw [hzero]; exact integrable_zero _ _ _
    · rw [hzero]; simp
  | succ n ih =>
    let μn := Measure.pi fun _ : Fin n => μ
    let μs := Measure.pi fun _ : Fin (n+1) => μ
    let Tn : (Fin n → X) → ℝ := fun Z => offdiagPairSum (X := X) (n := n) K Z
    let Tns : (Fin (n+1) → X) → ℝ := fun Z => offdiagPairSum (X := X) (n := n+1) K Z
    let F : X × (Fin n → X) → ℝ :=
      fun q => |Tn q.2 + pairSplitKernel (X := X) (n := n) K q| ^ p
    have hT_meas : Measurable Tn := measurable_offdiagPairSum hK_meas
    have hF_meas : Measurable F := by
      have h1 : Measurable (fun q : X × (Fin n → X) => Tn q.2) := hT_meas.comp measurable_snd
      have h2 : Measurable (fun q : X × (Fin n → X) => pairSplitKernel (X := X) (n := n) K q) :=
        measurable_pairSplitKernel hK_meas
      exact (measurable_abs_rpow hp0 (h1.add h2))
    -- integrability of F on the product
    have hT_snd_int : Integrable (fun q : X × (Fin n → X) => |Tn q.2| ^ p) (μ.prod μn) := by
      have hmap : Measure.map Prod.snd (μ.prod μn) = μn := by
        rw [Measure.map_snd_prod]
        simp
      have hbase : Integrable (fun z => |Tn z| ^ p) (Measure.map Prod.snd (μ.prod μn)) := by
        rw [hmap]; exact ih.1
      exact hbase.comp_measurable measurable_snd
    have hH_prod_int : Integrable (fun q : X × (Fin n → X) =>
        |pairSplitKernel (X := X) (n := n) K q| ^ p) (μ.prod μn) :=
      integrable_pairSplitKernel_rpow (μ := μ) (n := n) hp1 hp2 hK_meas hK_mem hsec_l hsec_r
    have hF_int : Integrable F (μ.prod μn) := by
      have hmajor : Integrable (fun q : X × (Fin n → X) =>
          (2 : ℝ) ^ (p - 1) * (|Tn q.2| ^ p + |pairSplitKernel (X := X) (n := n) K q| ^ p))
          (μ.prod μn) := by
        have h1 := hT_snd_int.const_mul ((2 : ℝ) ^ (p - 1))
        have h2 := hH_prod_int.const_mul ((2 : ℝ) ^ (p - 1))
        refine (integrable_add_pointwise h1 h2).congr ?_
        filter_upwards with q
        ring
      have hF_asm : AEStronglyMeasurable F (μ.prod μn) := hF_meas.aestronglyMeasurable
      refine Integrable.mono hmajor hF_asm ?_
      filter_upwards with q
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_of_nonneg (mul_nonneg hA0 (add_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_nonneg (abs_nonneg _) p)))]
      exact abs_add_rpow_le_two hp1 (Tn q.2) (pairSplitKernel (X := X) (n := n) K q)
    -- transfer integrability and integral to μs
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have hMP := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    have hcomp_eq : (fun Z : Fin (n+1) → X => |Tns Z| ^ p) ∘ e.symm = F := by
      funext q
      obtain ⟨x, z⟩ := q
      have hsymm : e.symm (x, z) = Fin.cons x z := by
        dsimp [e]
        exact piFinSuccAbove_symm_eq_cons (X := X) x z
      have hsucc : Tns (Fin.cons x z) = Tn z + pairSplitKernel (X := X) (n := n) K (x, z) := by
        dsimp [Tns, Tn]
        exact offdiagPairSum_succ K x z
      simp only [Function.comp_apply, hsymm, hsucc, F]
    have hTn1_int : Integrable (fun Z : Fin (n+1) → X => |Tns Z| ^ p) μs := by
      have hiff := hMP.integrable_comp_emb (g := fun Z : Fin (n+1) → X => |Tns Z| ^ p)
        (MeasurableEquiv.measurableEmbedding e.symm)
      rw [← hiff]
      rw [hcomp_eq]
      exact hF_int
    constructor
    · exact hTn1_int
    · -- integral estimate
      have hInt_eq : ∫ Z : Fin (n+1) → X, |Tns Z| ^ p ∂μs
          = ∫ q : X × (Fin n → X), F q ∂(μ.prod μn) := by
        have hMPint := hMP.integral_comp' (f := e.symm) (g := fun Z : Fin (n+1) → X => |Tns Z| ^ p)
        -- hMPint : ∫ q, |Tns (e.symm q)|^p ∂prod = ∫ Z, |Tns Z|^p ∂μs
        rw [← hMPint]
        change ∫ q : X × (Fin n → X),
          ((fun Z : Fin (n+1) → X => |Tns Z| ^ p) ∘ e.symm) q ∂(μ.prod μn) = _
        rw [hcomp_eq]
      rw [hInt_eq]
      rw [integral_prod_symm F hF_int]
      -- pointwise in z
      have hz_bound : ∀ z : Fin n → X,
          Integrable (fun x : X => |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p) μ ∧
          ∫ x : X, |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ ≤
            |Tn z| ^ p + B * ∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ := by
        intro z
        have hg_meas : Measurable (fun x : X => pairSplitKernel (X := X) (n := n) K (x, z)) :=
          measurable_pairSplitKernel_section hK_meas z
        have hg_Lp : Integrable (fun x : X => |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p) μ :=
          integrable_pairSplitKernel_section_rpow (μ := μ) hp1 hp2 hK_meas hsec_l hsec_r z
        have hg_mean : ∫ x : X, pairSplitKernel (X := X) (n := n) K (x, z) ∂μ = 0 :=
          pairSplitKernel_mean_zero (μ := μ) hp1 hp2 hK_meas hsec_l hsec_r hK_center_l hK_center_r z
        have hbase := integral_abs_add_rpow_le (μ := μ) hp1 hp2 hg_meas hg_Lp hg_mean (Tn z)
        have hcomm : (fun x : X => |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p)
            = fun x : X => |pairSplitKernel (X := X) (n := n) K (x, z) + Tn z| ^ p := by
          funext x; rw [add_comm]
        refine ⟨?_, ?_⟩
        · rw [hcomm]; exact hbase.1
        · rw [hcomm]
          have hBdef : B = (2 : ℝ) ^ (2 - p) := rfl
          simpa [hBdef] using hbase.2
      -- integrability of both outer integrands
      have hleft_int : Integrable (fun z : Fin n → X =>
          ∫ x : X, |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) μn := by
        have h := hF_int.integral_prod_right
        simpa [F] using h
      have hHz_int : Integrable (fun z : Fin n → X =>
          ∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) μn :=
        hH_prod_int.integral_prod_right
      have hright_int : Integrable (fun z : Fin n → X =>
          |Tn z| ^ p + B * ∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) μn :=
        integrable_add_pointwise ih.1 (hHz_int.const_mul B)
      have hmono_z : ∫ z : Fin n → X,
            (∫ x : X, |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn ≤
          ∫ z : Fin n → X,
            (|Tn z| ^ p + B * ∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn :=
        integral_mono hleft_int hright_int (fun z => (hz_bound z).2)
      have hrhs_eval : ∫ z : Fin n → X,
            (|Tn z| ^ p + B * ∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn
          = (∫ z : Fin n → X, |Tn z| ^ p ∂μn) +
              B * ∫ q : X × (Fin n → X), |pairSplitKernel (X := X) (n := n) K q| ^ p ∂(μ.prod μn) := by
        have hHz_int_eq : ∫ z : Fin n → X,
            (∫ x : X, |pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn
            = ∫ q : X × (Fin n → X),
                |pairSplitKernel (X := X) (n := n) K q| ^ p ∂(μ.prod μn) :=
          (integral_prod_symm (fun q : X × (Fin n → X) =>
            |pairSplitKernel (X := X) (n := n) K q| ^ p) hH_prod_int).symm
        rw [integral_add ih.1 (hHz_int.const_mul B), integral_const_mul, hHz_int_eq]
      let J : ℝ := ∫ q : X × X, |K q.1 q.2| ^ p ∂(μ.prod μ)
      have hJ_nn : 0 ≤ J := by
        dsimp [J]
        exact integral_nonneg fun q => Real.rpow_nonneg (abs_nonneg _) p
      have hsplit_bound := pairSplitKernel_rpow_integral_le (μ := μ) (n := n) hp1 hp2 hK_meas hK_mem
        hsec_l hsec_r hK_center_l hK_center_r
      -- assemble
      have hstep : ∫ z : Fin n → X,
            (∫ x : X, |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn ≤
          4 * (n : ℝ) ^ 2 * J + B * (4 * (n : ℝ) * J) := by
        have hEq := hrhs_eval
        have h1 := hmono_z
        rw [hEq] at h1
        have hb1 : (∫ z : Fin n → X, |Tn z| ^ p ∂μn) ≤ 4 * (n : ℝ) ^ 2 * J := ih.2
        have hb2 : B * ∫ q : X × (Fin n → X),
            |pairSplitKernel (X := X) (n := n) K q| ^ p ∂(μ.prod μn) ≤ B * (4 * (n : ℝ) * J) := by
          exact mul_le_mul_of_nonneg_left hsplit_bound hB0
        linarith
      have hBstep : 4 * (n : ℝ) ^ 2 * J + B * (4 * (n : ℝ) * J) ≤
          4 * ((n + 1 : ℕ) : ℝ) ^ 2 * J := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hBmul : B * (4 * (n : ℝ) * J) ≤ 8 * (n : ℝ) * J := by
          have h1 : B * (4 * (n : ℝ) * J) ≤ 2 * (4 * (n : ℝ) * J) :=
            mul_le_mul_of_nonneg_right hB_le_two (by positivity)
          nlinarith
        have hsq_le : 4 * (n : ℝ) ^ 2 * J + 8 * (n : ℝ) * J ≤
            4 * ((n + 1 : ℕ) : ℝ) ^ 2 * J := by
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_one]
          rw [hcast]
          have hexp : 4 * ((n : ℝ) + 1) ^ 2 * J =
              4 * (n : ℝ) ^ 2 * J + 8 * (n : ℝ) * J + 4 * J := by ring
          rw [hexp]
          have h4J : 0 ≤ 4 * J := by positivity
          linarith
        linarith
      calc ∫ z : Fin n → X,
            (∫ x : X, |Tn z + pairSplitKernel (X := X) (n := n) K (x, z)| ^ p ∂μ) ∂μn
          ≤ 4 * (n : ℝ) ^ 2 * J + B * (4 * (n : ℝ) * J) := hstep
        _ ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 * J := hBstep
        _ = 4 * ((n + 1 : ℕ) : ℝ) ^ 2 *
              ∫ q : X × X, |K q.1 q.2| ^ p ∂(μ.prod μ) := rfl

end PairKernel


end RieszChaos.ProofsB
