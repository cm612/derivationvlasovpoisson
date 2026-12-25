module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open Real Set

namespace RieszChaos.ProofsB

lemma hasDerivAt_const_sub_id (c : ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => c - x) (-1 : ℝ) s := by
  convert (hasDerivAt_const s (c : ℝ)).sub (hasDerivAt_id s) using 1
  · funext x; simp
  · norm_num

lemma hasDerivAt_const_sub_const_mul (c p : ℝ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => c - p * x) (-p) s := by
  convert (hasDerivAt_const s (c : ℝ)).sub ((hasDerivAt_id s).const_mul p) using 1
  · funext x; simp
  · ring

lemma vb_pow_one_add_nonneg {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : 0 ≤ t) :
    (1 + t) ^ p ≤ 1 + p * t + 2 * t ^ p := by
  set h : ℝ → ℝ := fun s => 1 + p * s + 2 * s ^ p - (1 + s) ^ p with hh
  have hp0 : 0 ≤ p := le_of_lt (by linarith)
  have hcont : ContinuousOn h (Set.Ici 0) := by
    have h1 : Continuous (fun s : ℝ => (1 + s) ^ p) :=
      (Real.continuous_rpow_const hp0).comp (continuous_const.add continuous_id)
    have h2 : Continuous (fun s : ℝ => s ^ p) := Real.continuous_rpow_const hp0
    have h3 : Continuous (fun s : ℝ => 1 + p * s + 2 * s ^ p) := by fun_prop
    exact (h3.sub h1).continuousOn
  have hderiv : ∀ s ∈ interior (Set.Ici 0),
      HasDerivAt h (p * (1 + 2 * s ^ (p - 1) - (1 + s) ^ (p - 1))) s := by
    rw [interior_Ici]
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hpow : HasDerivAt (fun s : ℝ => s ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs0)
    have hbase : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have hshift : HasDerivAt (fun s : ℝ => (1 + s) ^ p) (1 * p * (1 + s) ^ (p - 1)) s :=
      hbase.rpow_const (Or.inr (le_of_lt hp1))
    have hlin : HasDerivAt (fun s : ℝ => 1 + p * s) p s := by
      simpa using ((hasDerivAt_id s).const_mul p).const_add 1
    have hc : HasDerivAt (fun s : ℝ => 2 * s ^ p) (2 * (p * s ^ (p - 1))) s :=
      hpow.const_mul 2
    have hhder := (hlin.add hc).sub hshift
    have hval : p + 2 * (p * s ^ (p - 1)) - 1 * p * (1 + s) ^ (p - 1) =
        p * (1 + 2 * s ^ (p - 1) - (1 + s) ^ (p - 1)) := by ring
    rw [hval] at hhder
    refine hhder.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [hh, Pi.add_apply, Pi.sub_apply]
  have hdiff : DifferentiableOn ℝ h (interior (Set.Ici 0)) := by
    intro s hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Ici 0), 0 ≤ deriv h s := by
    intro s hs
    rw [(hderiv s hs).deriv]
    rw [interior_Ici] at hs
    have hq0 : 0 ≤ p - 1 := by linarith
    have hq1 : p - 1 ≤ 1 := by linarith
    have hsub : (1 + s) ^ (p - 1) ≤ 1 ^ (p - 1) + s ^ (p - 1) := by
      have := Real.rpow_add_le_add_rpow (a := (1 : ℝ)) (b := s) (p := p - 1)
        (by norm_num) (le_of_lt hs) hq0 hq1
      simpa using this
    rw [Real.one_rpow] at hsub
    have hsnonneg : 0 ≤ s ^ (p - 1) := Real.rpow_nonneg (le_of_lt hs) _
    have hinner : 0 ≤ 1 + 2 * s ^ (p - 1) - (1 + s) ^ (p - 1) := by linarith
    exact mul_nonneg (by linarith) hinner
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff hnonneg
  have h0 : h 0 = 0 := by
    simp [hh, Real.zero_rpow (by linarith : p ≠ 0)]
  have hle : h 0 ≤ h t := hmono (by simp) ht ht
  have hnonneg_t : 0 ≤ h t := by simpa [h0] using hle
  simp only [hh] at hnonneg_t
  linarith

lemma vb_pow_one_sub_le {p s : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) ^ p ≤ 1 - p * s + 2 * s ^ p := by
  set g : ℝ → ℝ := fun s => 1 - p * s + 2 * s ^ p - (1 - s) ^ p with hg
  have hp0 : 0 ≤ p := le_of_lt (by linarith)
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : Continuous (fun s : ℝ => (1 - s) ^ p) :=
      (Real.continuous_rpow_const hp0).comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun s : ℝ => s ^ p) := Real.continuous_rpow_const hp0
    have h3 : Continuous (fun s : ℝ => 1 - p * s + 2 * s ^ p) := by fun_prop
    exact (h3.sub h1).continuousOn
  have hderiv : ∀ s ∈ interior (Set.Icc 0 1),
      HasDerivAt g (p * (2 * s ^ (p - 1) + (1 - s) ^ (p - 1) - 1)) s := by
    rw [interior_Icc]
    intro s hs
    have hs0' : 0 < s := hs.1
    have hs1' : s < 1 := hs.2
    have hpow : HasDerivAt (fun s : ℝ => s ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs0'))
    have hbase : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) s :=
      hasDerivAt_const_sub_id 1 s
    have hshift : HasDerivAt (fun s : ℝ => (1 - s) ^ p) ((-1) * p * (1 - s) ^ (p - 1)) s :=
      hbase.rpow_const (Or.inl (by linarith : (1 - s) ≠ 0))
    have hlin : HasDerivAt (fun s : ℝ => 1 - p * s) (-p) s :=
      hasDerivAt_const_sub_const_mul 1 p s
    have hc : HasDerivAt (fun s : ℝ => 2 * s ^ p) (2 * (p * s ^ (p - 1))) s :=
      hpow.const_mul 2
    have hgder := (hlin.add hc).sub hshift
    have hval : -p + 2 * (p * s ^ (p - 1)) - (-1) * p * (1 - s) ^ (p - 1) =
        p * (2 * s ^ (p - 1) + (1 - s) ^ (p - 1) - 1) := by ring
    rw [hval] at hgder
    refine hgder.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [hg, Pi.add_apply, Pi.sub_apply]
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) := by
    intro s hs
    exact (hderiv s hs).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc 0 1), 0 ≤ deriv g s := by
    intro s hs
    rw [(hderiv s hs).deriv]
    rw [interior_Icc] at hs
    have hs0' : 0 < s := hs.1
    have hs1' : s < 1 := hs.2
    have hq1 : p - 1 ≤ 1 := by linarith
    have hs1le : s ≤ s ^ (p - 1) :=
      Real.self_le_rpow_of_le_one (le_of_lt hs0') (le_of_lt hs1') hq1
    have h1s : 1 - s ≤ (1 - s) ^ (p - 1) :=
      Real.self_le_rpow_of_le_one (by linarith) (by linarith) hq1
    have hinner : 0 ≤ 2 * s ^ (p - 1) + (1 - s) ^ (p - 1) - 1 := by linarith
    exact mul_nonneg (by linarith) hinner
  have hmono : MonotoneOn g (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff hnonneg
  have h0 : g 0 = 0 := by
    simp [hg, Real.zero_rpow (by linarith : p ≠ 0)]
  have hle : g 0 ≤ g s := hmono (by simp) ⟨hs0, hs1⟩ hs0
  have hnonneg_s : 0 ≤ g s := by simpa [h0] using hle
  simp only [hg] at hnonneg_s
  linarith

lemma vb_pow_one_sub_ge_one {p s : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : 1 ≤ s) :
    (s - 1) ^ p ≤ 1 - p * s + 2 * s ^ p := by
  have h1 : (s - 1) ^ p ≤ s ^ p := by
    apply Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h2 : 0 ≤ 1 - p * s + s ^ p := by
    set k : ℝ → ℝ := fun u => 1 - p * u + u ^ p with hk
    have hkmono : MonotoneOn k (Set.Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      · have hkcont : Continuous k := by
          have h1' : Continuous (fun u : ℝ => u ^ p) :=
            Real.continuous_rpow_const (le_of_lt (by linarith))
          have h2' : Continuous (fun u : ℝ => 1 - p * u + u ^ p) := by fun_prop
          simpa [hk] using h2'
        exact hkcont.continuousOn
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := hu
        have hpow : HasDerivAt (fun v : ℝ => v ^ p) (p * u ^ (p - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl (by linarith : u ≠ 0))
        have hlin : HasDerivAt (fun v : ℝ => 1 - p * v) (-p) u :=
          hasDerivAt_const_sub_const_mul 1 p u
        have hkder : HasDerivAt k (-p + p * u ^ (p - 1)) u := by
          refine (hlin.add hpow).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
          simp [hk, Pi.add_apply]
        exact hkder.hasDerivWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu1 : 1 < u := hu
        have hup : 1 ≤ u ^ (p - 1) := by
          have := Real.one_le_rpow (le_of_lt hu1) (by linarith : 0 ≤ p - 1)
          simpa using this
        have : 0 ≤ p * u ^ (p - 1) - p := by nlinarith
        simpa [sub_eq_add_neg, add_comm] using this
    have hk1le : k 1 ≤ k s := hkmono (by simp) (by simpa using hs) hs
    have hk1v : k 1 = 2 - p := by
      simp [hk]
      ring
    have hk1nonneg : 0 ≤ k 1 := by rw [hk1v]; linarith
    have : 0 ≤ k s := le_trans hk1nonneg hk1le
    simpa [hk] using this
  linarith

lemma vb_abs_one_add {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    |1 + t| ^ p ≤ 1 + p * t + 2 * |t| ^ p := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 + t), abs_of_nonneg ht]
    exact vb_pow_one_add_nonneg hp1 hp2 ht
  · have htneg : t < 0 := lt_of_not_ge ht
    set s : ℝ := -t with hsdef
    have hs0 : 0 ≤ s := by linarith
    have hlin : 1 + p * t = 1 - p * s := by linarith
    have habst : |t| = s := by
      rw [show t = -s by linarith, abs_neg, abs_of_nonneg hs0]
    rw [hlin, habst]
    have habs1 : |1 + t| = |1 - s| := by congr 1; linarith
    rw [habs1]
    by_cases hs1 : s ≤ 1
    · have h := vb_pow_one_sub_le hp1 hp2 hs0 hs1
      have habs : |1 - s| = 1 - s := abs_of_nonneg (by linarith)
      rw [habs]; exact h
    · have hsge : 1 ≤ s := le_of_not_ge hs1
      have h := vb_pow_one_sub_ge_one hp1 hp2 hsge
      have habs : |1 - s| = s - 1 := by
        rw [show 1 - s = -(s - 1) by ring, abs_neg, abs_of_nonneg (by linarith)]
      rw [habs]; exact h

lemma vb_scalar_nonneg (p : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) {c d : ℝ} (hc : 0 ≤ c) :
    |c + d| ^ p ≤ c ^ p + p * c ^ (p - 1) * d + 2 * |d| ^ p := by
  by_cases hc0 : c = 0
  · subst c
    have hzero : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith : p - 1 ≠ 0)
    have hzero' : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith : p ≠ 0)
    rw [hzero, hzero']
    have h0 : 0 ≤ |d| ^ p := Real.rpow_nonneg (abs_nonneg d) _
    simp only [zero_add, zero_mul, add_zero]
    linarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    set t : ℝ := d / c with ht
    have hd : d = t * c := by
      rw [ht]; field_simp [hcpos.ne']
    have h1 : |c + d| = c * |1 + t| := by
      rw [hd]
      have hce : c + t * c = c * (1 + t) := by ring
      rw [hce, abs_mul, abs_of_pos hcpos]
    have hcpow : c ^ (p - 1) * c = c ^ p := by
      calc c ^ (p - 1) * c = c ^ (p - 1) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = c ^ (p - 1 + 1) := (Real.rpow_add hcpos (p - 1) 1).symm
        _ = c ^ p := by ring_nf
    have hcd : c ^ (p - 1) * d = c ^ p * t := by
      rw [hd]
      calc c ^ (p - 1) * (t * c) = (c ^ (p - 1) * c) * t := by ring
        _ = c ^ p * t := by rw [hcpow]
    have hdabs : |d| ^ p = c ^ p * |t| ^ p := by
      rw [hd, abs_mul, abs_of_pos hcpos]
      have hmul : (|t| * c) ^ p = |t| ^ p * c ^ p :=
        Real.mul_rpow (abs_nonneg t) hcpos.le
      rw [hmul]; ring
    have htarget := vb_abs_one_add (p := p) (t := t) hp1 hp2
    have hmain : c ^ p * |1 + t| ^ p ≤ c ^ p * (1 + p * t + 2 * |t| ^ p) :=
      mul_le_mul_of_nonneg_left htarget (Real.rpow_nonneg hc p)
    have hcp_nonneg : 0 ≤ c ^ p := Real.rpow_nonneg hc p
    calc |c + d| ^ p = (c * |1 + t|) ^ p := by rw [h1]
      _ = c ^ p * |1 + t| ^ p := Real.mul_rpow hc (abs_nonneg _)
      _ ≤ c ^ p * (1 + p * t + 2 * |t| ^ p) := hmain
      _ = c ^ p + p * c ^ (p - 1) * d + 2 * |d| ^ p := by
          calc c ^ p * (1 + p * t + 2 * |t| ^ p)
              = c ^ p + p * (c ^ (p - 1) * d) + 2 * |d| ^ p := by
                rw [hcd, hdabs]; ring
            _ = c ^ p + p * c ^ (p - 1) * d + 2 * |d| ^ p := by ring

lemma vb_scalar_abs (p a b : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    |a + b| ^ p ≤ |a| ^ p + p * |a| ^ (p - 1) * (if 0 ≤ a then b else -b) + 2 * |b| ^ p := by
  by_cases ha : a = 0
  · subst a
    have hzero : (0 : ℝ) ^ (p - 1) = 0 := Real.zero_rpow (by linarith : p - 1 ≠ 0)
    have hzero' : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith : p ≠ 0)
    simp only [abs_zero, hzero, hzero', zero_mul, ite_true, add_zero, zero_add]
    have h0 : 0 ≤ |b| ^ p := Real.rpow_nonneg (abs_nonneg b) _
    linarith
  · have hc := vb_scalar_nonneg p hp1 hp2 (c := |a|) (d := if 0 ≤ a then b else -b) (abs_nonneg a)
    have habs : |a + b| = abs ( |a| + (if 0 ≤ a then b else -b)) := by
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · have hnot : ¬ 0 ≤ a := by linarith
        simp only [hnot, ite_false]
        rw [abs_of_neg hneg]
        rw [show -a + -b = -(a + b) by ring, abs_neg]
      · have hle : 0 ≤ a := le_of_lt hpos
        simp only [hle, ite_true]
        rw [abs_of_pos hpos]
    have hdabs : |if 0 ≤ a then b else -b| = |b| := by
      by_cases hle : 0 ≤ a
      · simp [hle]
      · simp [hle]
    calc |a + b| ^ p = abs ( |a| + (if 0 ≤ a then b else -b)) ^ p := by rw [habs]
      _ ≤ |a| ^ p + p * |a| ^ (p - 1) * (if 0 ≤ a then b else -b) + 2 * |if 0 ≤ a then b else -b| ^ p := hc
      _ = |a| ^ p + p * |a| ^ (p - 1) * (if 0 ≤ a then b else -b) + 2 * |b| ^ p := by rw [hdabs]




open MeasureTheory

lemma two_add_rpow_le {p x y : ℝ} (hp1 : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ (2 : ℝ) ^ (p - 1) * (x ^ p + y ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (Finset.univ : Finset (Fin 2)))
    (f := fun i : Fin 2 => if i = 0 then x else y) hp1 (by
      intro i hi
      split_ifs <;> assumption)
  have hsum : (∑ i : Fin 2, (if i = 0 then x else y)) = x + y := by
    simp [Fin.sum_univ_two]
  have hpow : (∑ i : Fin 2, (if i = 0 then x else y) ^ p) = x ^ p + y ^ p := by
    simp [Fin.sum_univ_two]
  rw [hsum, hpow] at h
  simpa using h

lemma integrable_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {p : ℝ} (hp1 : 1 ≤ p)
    (hf_meas : Measurable f) (hf_int : Integrable (fun z => |f z| ^ p) μ) :
    Integrable f μ := by
  refine Integrable.mono' (g := fun z => 1 + |f z| ^ p)
    ((integrable_const 1).add hf_int) hf_meas.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have h0 : 0 ≤ |f z| := abs_nonneg _
  have hle : |f z| ≤ 1 + |f z| ^ p := by
    by_cases hle1 : |f z| ≤ 1
    · linarith [Real.rpow_nonneg h0 p]
    · have hge1 : 1 ≤ |f z| := le_of_not_ge hle1
      have hpow : |f z| ≤ |f z| ^ p := by
        simpa using Real.self_le_rpow_of_one_le hge1 hp1
      linarith
  exact hle

lemma abs_finset_sum_pow_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ} (hp1 : 1 ≤ p) :
    |∑ i ∈ s, f i| ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, |f i| ^ p := by
  have habs : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
    Finset.abs_sum_le_sum_abs f s
  have hsum_nonneg : ∀ i ∈ s, 0 ≤ |f i| := fun i _ => abs_nonneg _
  have hpow := Real.rpow_le_rpow (abs_nonneg _) habs (le_of_lt (lt_of_lt_of_le zero_lt_one hp1))
  have hconv := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := fun i => |f i|) hp1
    hsum_nonneg
  exact hpow.trans hconv

/-- Von Bahr--Esseen inequality for finite sums of independent mean-zero real
random variables with `1 ≤ p ≤ 2`: `E |∑ g_i|^p ≤ 2 ∑ E |g_i|^p`. -/
theorem vonBahrEsseen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (p : ℝ), 1 ≤ p → p ≤ 2 →
    ∀ (g : Fin n → Ω → ℝ),
      (∀ i, Measurable (g i)) →
      (∀ i, Integrable (fun z => |g i z| ^ p) μ) →
      (∀ i, ∫ z, g i z ∂μ = 0) →
      Integrable (fun Z : Fin n → Ω => |∑ i, g i (Z i)| ^ p)
          (Measure.pi fun _ => μ) ∧
        (∫ Z : Fin n → Ω, |∑ i, g i (Z i)| ^ p ∂(Measure.pi fun _ => μ))
          ≤ 2 * ∑ i, ∫ z, |g i z| ^ p ∂μ := by
  intro n
  induction n with
  | zero =>
      intro p hp1 hp2 g hg_meas hg_int hg_mean
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
      have hfun : (fun Z : Fin 0 → Ω => |∑ i : Fin 0, g i (Z i)| ^ p) =
          fun _ => (0 : ℝ) := by
        funext Z
        have hsum0 : (∑ i : Fin 0, g i (Z i)) = 0 := by simp
        rw [hsum0, abs_zero]
        exact Real.zero_rpow hp0.ne'
      constructor
      · rw [hfun]; exact integrable_const 0
      · rw [hfun]
        simp only [integral_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, le_refl]
  | succ n ih =>
      intro p hp1 hp2 g hg_meas hg_int hg_mean
      by_cases hp_one : p = 1
      · subst p
        simp only [Real.rpow_one]
        -- p = 1: direct triangle inequality
        have hg_abs_int : ∀ i : Fin (n + 1), Integrable (fun z : Ω => |g i z|) μ := by
          intro i
          have := hg_int i
          simpa [Real.rpow_one] using this
        have hcomp_int : ∀ i : Fin (n + 1),
            Integrable (fun Z : Fin (n + 1) → Ω => |g i (Z i)|) (Measure.pi fun _ => μ) := by
          intro i
          exact integrable_comp_eval (μ := fun _ : Fin (n + 1) => μ) (hg_abs_int i)
        have hsum_int : Integrable (fun Z : Fin (n + 1) → Ω => ∑ i, |g i (Z i)|)
            (Measure.pi fun _ => μ) :=
          integrable_finsetSum Finset.univ (fun i _ => hcomp_int i)
        have hsum_meas : Measurable (fun Z : Fin (n + 1) → Ω => ∑ i, g i (Z i)) :=
          Finset.measurable_fun_sum Finset.univ fun i _ =>
            (hg_meas i).comp (measurable_pi_apply i)
        have hF_meas : Measurable (fun Z : Fin (n + 1) → Ω => |∑ i, g i (Z i)|) :=
          continuous_abs.measurable.comp hsum_meas
        have hF_int : Integrable (fun Z : Fin (n + 1) → Ω => |∑ i, g i (Z i)|)
            (Measure.pi fun _ => μ) := by
          refine Integrable.mono' (g := fun Z => ∑ i, |g i (Z i)|) hsum_int
            hF_meas.aestronglyMeasurable ?_
          filter_upwards with Z
          rw [Real.norm_eq_abs]
          simpa using Finset.abs_sum_le_sum_abs (fun i => g i (Z i)) Finset.univ
        constructor
        · exact hF_int
        · have hle : (fun Z : Fin (n + 1) → Ω => |∑ i, g i (Z i)|) ≤
              fun Z => ∑ i, |g i (Z i)| := by
            intro Z
            simpa using Finset.abs_sum_le_sum_abs (fun i => g i (Z i)) Finset.univ
          calc ∫ Z : Fin (n + 1) → Ω, |∑ i, g i (Z i)| ∂(Measure.pi fun _ => μ)
              ≤ ∫ Z : Fin (n + 1) → Ω, ∑ i, |g i (Z i)| ∂(Measure.pi fun _ => μ) :=
                integral_mono hF_int hsum_int hle
            _ = ∑ i, ∫ Z : Fin (n + 1) → Ω, |g i (Z i)| ∂(Measure.pi fun _ => μ) := by
                rw [integral_finsetSum Finset.univ (fun i _ => hcomp_int i)]
            _ = ∑ i, ∫ z : Ω, |g i z| ∂μ := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                exact integral_comp_eval (μ := fun _ : Fin (n + 1) => μ)
                  (X := fun _ : Fin (n + 1) => Ω) (f := fun z => |g i z|)
                  (hg_abs_int i).aestronglyMeasurable
            _ ≤ 2 * ∑ i, ∫ z : Ω, |g i z| ∂μ := by
                have hnn : 0 ≤ ∑ i, ∫ z : Ω, |g i z| ∂μ := by
                  apply Finset.sum_nonneg
                  intro i hi
                  exact integral_nonneg fun z => abs_nonneg _
                linarith
      · have hp1' : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_one)
        let r : Fin (n + 1) := 0
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) r
        let g0 : Ω → ℝ := g 0
        have hg0_meas : Measurable g0 := hg_meas 0
        have hg0_int : Integrable (fun z => |g0 z| ^ p) μ := hg_int 0
        have hg0_mean : ∫ z, g0 z ∂μ = 0 := hg_mean 0
        have hg0_plain_int : Integrable g0 μ :=
          integrable_of_integrable_abs_rpow hp1 hg0_meas hg0_int
        have hgrest_meas : ∀ j : Fin n, Measurable (g (r.succAbove j)) :=
          fun j => hg_meas (r.succAbove j)
        have hgrest_int : ∀ j : Fin n, Integrable (fun z => |g (r.succAbove j) z| ^ p) μ :=
          fun j => hg_int (r.succAbove j)
        have hgrest_mean : ∀ j : Fin n, ∫ z, g (r.succAbove j) z ∂μ = 0 :=
          fun j => hg_mean (r.succAbove j)
        obtain ⟨hS_int, hS_bound⟩ :=
          ih p hp1 hp2 (fun j => g (r.succAbove j)) hgrest_meas hgrest_int hgrest_mean
        let S : (Fin n → Ω) → ℝ := fun W => ∑ j, g (r.succAbove j) (W j)
        have hS_eq : (fun W : Fin n → Ω => |S W| ^ p) =
            fun W : Fin n → Ω => |∑ j : Fin n, g (r.succAbove j) (W j)| ^ p := rfl
        have hS_meas : Measurable S := by
          apply Finset.measurable_fun_sum
          intro j _
          exact (hgrest_meas j).comp (measurable_pi_apply j)
        have hS_rpow_meas : Measurable (fun W : Fin n → Ω => |S W| ^ p) := by
          exact (continuous_abs.measurable.comp hS_meas).pow_const p
        have hS_int' : Integrable (fun W : Fin n → Ω => |S W| ^ p)
            (Measure.pi fun _ => μ) := by
          simpa [S] using hS_int
        let Φ : Ω × (Fin n → Ω) → ℝ := fun q => |g0 q.1 + S q.2| ^ p
        have hΦ_meas : Measurable Φ := by
          have hsum : Measurable (fun q : Ω × (Fin n → Ω) => g0 q.1 + S q.2) :=
            (hg0_meas.comp measurable_fst).add (hS_meas.comp measurable_snd)
          exact (continuous_abs.measurable.comp hsum).pow_const p
        have hF_eq : (fun Z : Fin (n + 1) → Ω => |∑ i : Fin (n + 1), g i (Z i)| ^ p) =
            fun Z => Φ (e Z) := by
          funext Z
          have hsum : (∑ i : Fin (n + 1), g i (Z i)) =
              g 0 (Z 0) + ∑ j : Fin n, g (r.succAbove j) (Z (r.succAbove j)) := by
            simpa using Fin.sum_univ_succAbove (fun i : Fin (n + 1) => g i (Z i)) r
          have he1 : (e Z).1 = Z 0 := by
            simp [e, r, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
          have he2 : (e Z).2 = fun j : Fin n => Z (r.succAbove j) := by
            funext j
            simp [e, r, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
          simp only [Φ, S, g0, he1, he2, hsum]
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) r
        have hΦ_int : Integrable Φ (μ.prod (Measure.pi fun _ => μ)) := by
          have hg0_prod : Integrable (fun q : Ω × (Fin n → Ω) => |g0 q.1| ^ p)
              (μ.prod (Measure.pi fun _ => μ)) := hg0_int.comp_fst _
          have hS_prod : Integrable (fun q : Ω × (Fin n → Ω) => |S q.2| ^ p)
              (μ.prod (Measure.pi fun _ => μ)) := by
            have := hS_int.comp_snd μ
            simpa [Function.comp_def, S] using this
          have hmajor : Integrable (fun q : Ω × (Fin n → Ω) =>
              (2 : ℝ) ^ (p - 1) * (|g0 q.1| ^ p + |S q.2| ^ p))
              (μ.prod (Measure.pi fun _ => μ)) :=
            (hg0_prod.add hS_prod).const_mul _
          refine Integrable.mono' hmajor hΦ_meas.aestronglyMeasurable ?_
          filter_upwards with q
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          have hle : |g0 q.1 + S q.2| ≤ |g0 q.1| + |S q.2| := abs_add_le _ _
          have hpow := Real.rpow_le_rpow (abs_nonneg _) hle (show (0:ℝ) ≤ p by linarith)
          have htwo := two_add_rpow_le (p := p) hp1 (abs_nonneg (g0 q.1)) (abs_nonneg (S q.2))
          exact hpow.trans htwo
        have hF_int : Integrable (fun Z : Fin (n + 1) → Ω =>
            |∑ i : Fin (n + 1), g i (Z i)| ^ p) (Measure.pi fun _ => μ) := by
          rw [hF_eq]
          exact (hmp.integrable_comp hΦ_meas.aestronglyMeasurable).mpr hΦ_int
        constructor
        · exact hF_int
        · rw [hF_eq, hmp.integral_comp' (f := e) Φ]
          rw [integral_prod_symm Φ hΦ_int]
          -- inner bound for each W
          have hC0_nonneg : 0 ≤ ∫ z : Ω, |g0 z| ^ p ∂μ :=
            integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
          have hinner : ∀ W : Fin n → Ω,
              (∫ x : Ω, |g0 x + S W| ^ p ∂μ) ≤ |S W| ^ p + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := by
            intro W
            by_cases hSW : 0 ≤ S W
            · have hpoint : ∀ x : Ω, |g0 x + S W| ^ p ≤
                  |S W| ^ p + p * |S W| ^ (p - 1) * g0 x + 2 * |g0 x| ^ p := by
                intro x
                have hcomm : |g0 x + S W| = |S W + g0 x| := by rw [add_comm]
                rw [hcomm]
                have h := vb_scalar_abs p (S W) (g0 x) hp1' hp2
                simpa [hSW, ite_true] using h
              have hL_int : Integrable (fun x : Ω => |g0 x + S W| ^ p) μ := by
                have hmajor : Integrable (fun x : Ω =>
                    (2 : ℝ) ^ (p - 1) * (|g0 x| ^ p + |S W| ^ p)) μ := by
                  have hconst : Integrable (fun _ : Ω => |S W| ^ p) μ := integrable_const _
                  exact (hg0_int.add hconst).const_mul _
                refine Integrable.mono' hmajor ?_ ?_
                · exact ((continuous_abs.measurable.comp
                    (hg0_meas.add_const (S W))).pow_const p).aestronglyMeasurable
                · filter_upwards with x
                  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
                  have hle : |g0 x + S W| ≤ |g0 x| + |S W| := abs_add_le _ _
                  have hpow := Real.rpow_le_rpow (abs_nonneg _) hle (show (0:ℝ) ≤ p by linarith)
                  have htwo := two_add_rpow_le (p := p) hp1 (abs_nonneg (g0 x)) (abs_nonneg (S W))
                  exact hpow.trans htwo
              have hmiddle_int : Integrable (fun x : Ω => p * |S W| ^ (p - 1) * g0 x) μ :=
                hg0_plain_int.const_mul _
              have hg0pow_int : Integrable (fun x : Ω => 2 * |g0 x| ^ p) μ :=
                hg0_int.const_mul 2
              have hconst_int : Integrable (fun _ : Ω => |S W| ^ p) μ := integrable_const _
              have hRHS_int : Integrable (fun x : Ω =>
                  |S W| ^ p + p * |S W| ^ (p - 1) * g0 x + 2 * |g0 x| ^ p) μ :=
                (hconst_int.add hmiddle_int).add hg0pow_int
              have hmono := integral_mono hL_int hRHS_int (fun x => hpoint x)
              have hAB_int : Integrable (fun x : Ω =>
                  |S W| ^ p + p * |S W| ^ (p - 1) * g0 x) μ :=
                hconst_int.add hmiddle_int
              have hRHS_eval : (∫ x : Ω,
                    |S W| ^ p + p * |S W| ^ (p - 1) * g0 x + 2 * |g0 x| ^ p ∂μ) =
                  |S W| ^ p + 0 + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := by
                change ∫ x : Ω, ((fun x : Ω => |S W| ^ p + p * |S W| ^ (p - 1) * g0 x) x
                  + (fun x : Ω => 2 * |g0 x| ^ p) x) ∂μ = _
                rw [integral_add hAB_int hg0pow_int]
                change (∫ x : Ω, ((fun _ : Ω => |S W| ^ p) x
                    + (fun x : Ω => p * |S W| ^ (p - 1) * g0 x) x) ∂μ)
                    + (∫ x : Ω, 2 * |g0 x| ^ p ∂μ) = _
                rw [integral_add hconst_int hmiddle_int,
                  integral_const_mul, hg0_mean, mul_zero,
                  integral_const_mul, integral_const]
                simp
              rw [hRHS_eval] at hmono
              simpa using hmono
            · have hSWneg : ¬ 0 ≤ S W := hSW
              have hSWneg' : S W < 0 := lt_of_not_ge hSWneg
              have hpoint : ∀ x : Ω, |g0 x + S W| ^ p ≤
                  |S W| ^ p + p * |S W| ^ (p - 1) * (-g0 x) + 2 * |g0 x| ^ p := by
                intro x
                have hcomm : |g0 x + S W| = |S W + g0 x| := by rw [add_comm]
                rw [hcomm]
                have h := vb_scalar_abs p (S W) (g0 x) hp1' hp2
                simpa [hSWneg, ite_false] using h
              have hL_int : Integrable (fun x : Ω => |g0 x + S W| ^ p) μ := by
                have hmajor : Integrable (fun x : Ω =>
                    (2 : ℝ) ^ (p - 1) * (|g0 x| ^ p + |S W| ^ p)) μ := by
                  have hconst : Integrable (fun _ : Ω => |S W| ^ p) μ := integrable_const _
                  exact (hg0_int.add hconst).const_mul _
                refine Integrable.mono' hmajor ?_ ?_
                · exact ((continuous_abs.measurable.comp
                    (hg0_meas.add_const (S W))).pow_const p).aestronglyMeasurable
                · filter_upwards with x
                  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
                  have hle : |g0 x + S W| ≤ |g0 x| + |S W| := abs_add_le _ _
                  have hpow := Real.rpow_le_rpow (abs_nonneg _) hle (show (0:ℝ) ≤ p by linarith)
                  have htwo := two_add_rpow_le (p := p) hp1 (abs_nonneg (g0 x)) (abs_nonneg (S W))
                  exact hpow.trans htwo
              have hmiddle_int : Integrable (fun x : Ω => p * |S W| ^ (p - 1) * (-g0 x)) μ :=
                hg0_plain_int.neg.const_mul _
              have hg0pow_int : Integrable (fun x : Ω => 2 * |g0 x| ^ p) μ :=
                hg0_int.const_mul 2
              have hconst_int : Integrable (fun _ : Ω => |S W| ^ p) μ := integrable_const _
              have hRHS_int : Integrable (fun x : Ω =>
                  |S W| ^ p + p * |S W| ^ (p - 1) * (-g0 x) + 2 * |g0 x| ^ p) μ :=
                (hconst_int.add hmiddle_int).add hg0pow_int
              have hmono := integral_mono hL_int hRHS_int (fun x => hpoint x)
              have hAB_int : Integrable (fun x : Ω =>
                  |S W| ^ p + p * |S W| ^ (p - 1) * (-g0 x)) μ :=
                hconst_int.add hmiddle_int
              have hRHS_eval : (∫ x : Ω,
                    |S W| ^ p + p * |S W| ^ (p - 1) * (-g0 x) + 2 * |g0 x| ^ p ∂μ) =
                  |S W| ^ p + 0 + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := by
                change ∫ x : Ω, ((fun x : Ω => |S W| ^ p + p * |S W| ^ (p - 1) * (-g0 x)) x
                  + (fun x : Ω => 2 * |g0 x| ^ p) x) ∂μ = _
                rw [integral_add hAB_int hg0pow_int]
                change (∫ x : Ω, ((fun _ : Ω => |S W| ^ p) x
                    + (fun x : Ω => p * |S W| ^ (p - 1) * (-g0 x)) x) ∂μ)
                    + (∫ x : Ω, 2 * |g0 x| ^ p ∂μ) = _
                rw [integral_add hconst_int hmiddle_int,
                  integral_const_mul, integral_neg, hg0_mean, neg_zero, mul_zero,
                  integral_const_mul, integral_const]
                simp
              rw [hRHS_eval] at hmono
              simpa using hmono
          -- integrate inner bound over W
          have hLHS_W_int : Integrable (fun W : Fin n → Ω =>
              ∫ x : Ω, |g0 x + S W| ^ p ∂μ) (Measure.pi fun _ => μ) := by
            have h := hΦ_int.integral_prod_right
            simpa [Φ] using h
          have hRHS_W_int : Integrable (fun W : Fin n → Ω =>
              |S W| ^ p + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ) (Measure.pi fun _ => μ) := by
            have hconst : Integrable (fun _ : Fin n → Ω => 2 * ∫ z : Ω, |g0 z| ^ p ∂μ)
                (Measure.pi fun _ => μ) := integrable_const _
            exact hS_int'.add hconst
          have houter := integral_mono hLHS_W_int hRHS_W_int (fun W => hinner W)
          have hRHS_outer : (∫ W : Fin n → Ω,
                (|S W| ^ p + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ) ∂(Measure.pi fun _ => μ)) =
              (∫ W : Fin n → Ω, |S W| ^ p ∂(Measure.pi fun _ => μ))
                + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := by
            rw [integral_add hS_int' (integrable_const _), integral_const]
            simp
          rw [hRHS_outer] at houter
          have hS_bound' : (∫ W : Fin n → Ω, |S W| ^ p ∂(Measure.pi fun _ => μ)) ≤
              2 * ∑ j : Fin n, ∫ z : Ω, |g (r.succAbove j) z| ^ p ∂μ := by
            have hS_fun : (fun W : Fin n → Ω => |S W| ^ p) =
                fun W => |∑ j : Fin n, g (r.succAbove j) (W j)| ^ p := rfl
            rw [hS_fun]
            exact hS_bound
          have hsum_split : (∑ i : Fin (n + 1), ∫ z : Ω, |g i z| ^ p ∂μ) =
              (∫ z : Ω, |g0 z| ^ p ∂μ) +
                ∑ j : Fin n, ∫ z : Ω, |g (r.succAbove j) z| ^ p ∂μ := by
            simpa [g0] using Fin.sum_univ_succAbove
              (fun i : Fin (n + 1) => ∫ z : Ω, |g i z| ^ p ∂μ) r
          calc (∫ W : Fin n → Ω, ∫ x : Ω, |g0 x + S W| ^ p ∂μ ∂(Measure.pi fun _ => μ))
              ≤ (∫ W : Fin n → Ω, |S W| ^ p ∂(Measure.pi fun _ => μ))
                  + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := houter
            _ ≤ 2 * (∑ j : Fin n, ∫ z : Ω, |g (r.succAbove j) z| ^ p ∂μ)
                  + 2 * ∫ z : Ω, |g0 z| ^ p ∂μ := by
                linarith [hS_bound']
            _ = 2 * ∑ i : Fin (n + 1), ∫ z : Ω, |g i z| ^ p ∂μ := by
                rw [hsum_split]; ring

end RieszChaos.ProofsB
