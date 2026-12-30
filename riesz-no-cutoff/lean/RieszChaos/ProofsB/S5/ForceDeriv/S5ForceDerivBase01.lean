module
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.ProofsB.S4.S4S1First
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Recovered auxiliary estimates for the scaled force derivative layer

Compiled auxiliary development recovered from the exhausted S5 higher-order
force member (`smy3c5f10/m1`: `TestScalar3.lean` and `TestForce.lean`):
derivative bounds for `predictionRadius`, `predictionQGamma`,
`predictionQAlpha`, `predictionQL`, the weighted `WB` calculus, the explicit
formula `predictionQ_eq_explicit`, and the kernel/cross-product identities.
It is copied with provenance and mechanical deprecation renames only.
-/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma iteratedDeriv_rpow_const_of_pos (q : ℝ) (m : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      iteratedDeriv m (fun y : ℝ => y ^ q) x =
        (∏ i ∈ Finset.range m, (q - (i : ℝ))) * x ^ (q - (m : ℝ)) := by
  induction m with
  | zero => intro x hx; simp
  | succ m ih =>
    intro x hx
    have heq : iteratedDeriv m (fun y : ℝ => y ^ q) =ᶠ[𝓝 x]
        fun y : ℝ => (∏ i ∈ Finset.range m, (q - (i : ℝ))) * y ^ (q - (m : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hderiv : HasDerivAt (fun y : ℝ => (∏ i ∈ Finset.range m, (q - (i : ℝ))) * y ^ (q - (m : ℝ)))
        ((∏ i ∈ Finset.range m, (q - (i : ℝ))) * ((q - (m : ℝ)) * x ^ ((q - (m : ℝ)) - 1))) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ (q - (m : ℝ)))
          ((q - (m : ℝ)) * x ^ ((q - (m : ℝ)) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx.ne')
      exact h1.const_mul _
    rw [hderiv.deriv, Finset.prod_range_succ]
    rw [show q - ((m + 1 : ℕ) : ℝ) = q - (m : ℝ) - 1 by push_cast; ring]
    ring

lemma iteratedDeriv_one_div_eq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => 1 / y) x = (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-(1 : ℤ) - (k : ℤ)) := by
  have h := iteratedDerivWithin_one_div (𝕜 := ℝ) k isOpen_univ
  have h' := h (Set.mem_univ x)
  rw [iteratedDerivWithin_univ] at h'
  simpa using h'

lemma iteratedDeriv_one_div_eq' (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ => 1 / y) x = (-1 : ℝ) ^ k * (k.factorial : ℝ) * x ^ (-(1 + (k:ℝ))) := by
  rw [iteratedDeriv_one_div_eq k x]
  have hz : x ^ (-(1 : ℤ) - (k : ℤ)) = x ^ (-(1 + (k : ℝ))) := by
    rw [← Real.rpow_intCast x (-(1 : ℤ) - (k : ℤ))]
    congr 1
    push_cast
    ring
  rw [hz]

lemma iteratedDeriv_one_div_one_add (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r : ℝ => 1 / (1 + r)) s =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (1 + s) ^ (-(1 + (k:ℝ))) := by
  have h := iteratedDeriv_comp_const_add (n := k) (f := fun y : ℝ => 1 / y) (s := 1)
  have h' := congrFun h s
  change iteratedDeriv k (fun r : ℝ => 1 / (1 + r)) s =
    iteratedDeriv k (fun y : ℝ => 1 / y) (1 + s) at h'
  rw [h', iteratedDeriv_one_div_eq' k (1 + s)]

lemma predScalar_u_deriv_bound (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ s : ℝ, 0 ≤ s → ∀ k : ℕ,
      |iteratedDeriv k (fun r : ℝ =>
          (predictionTheta row N lval ^ 2 + r) / (1 + r)) s| ≤
        (k.factorial : ℝ) * (1 + s) ^ (-(k : ℝ)) := by
  intro s hs k
  set θ2 := predictionTheta row N lval ^ 2
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
  have hθ2le : θ2 ≤ 1 := by nlinarith [sq_nonneg (predictionTheta row N lval)]
  have h1s : (0 : ℝ) < 1 + s := by linarith
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, neg_zero, Real.rpow_zero]
    have hnum : θ2 + s ≤ 1 + s := by linarith
    rw [abs_of_nonneg (div_nonneg (by positivity) h1s.le)]
    exact (div_le_one h1s).mpr hnum
  | succ k =>
    have hev : ∀ᶠ r in 𝓝 s, 0 < 1 + r := by
      have hcont : ContinuousAt (fun r : ℝ => (1 : ℝ) + r) s := by fun_prop
      exact hcont.eventually_mem (isOpen_Ioi.mem_nhds (show (0 : ℝ) < 1 + s from h1s))
    have heq : (fun r : ℝ => (θ2 + r) / (1 + r)) =ᶠ[𝓝 s]
        fun r : ℝ => (1 : ℝ) + (θ2 - 1) * (1 / (1 + r)) := by
      filter_upwards [hev] with r hr
      have hne : 1 + r ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [heq.iteratedDeriv_eq]
    have hconst : iteratedDeriv (k+1) (fun r : ℝ => (1 : ℝ) + (θ2 - 1) * (1 / (1 + r))) s =
        iteratedDeriv (k+1) (fun r : ℝ => (θ2 - 1) * (1 / (1 + r))) s :=
      iteratedDeriv_const_add (by positivity) (1 : ℝ)
    rw [hconst, iteratedDeriv_const_mul_field, iteratedDeriv_one_div_one_add]
    have hfac : (0 : ℝ) ≤ ((k+1).factorial : ℝ) := by positivity
    have hpowpos : 0 < (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ))) :=
      Real.rpow_pos_of_pos h1s _
    have habs : |(θ2 - 1) * (((-1 : ℝ) ^ (k+1) * ((k+1).factorial : ℝ)) *
        (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ))))| =
        |θ2 - 1| * (((k+1).factorial : ℝ) * (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ)))) := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hfac, abs_of_pos hpowpos]
    rw [habs]
    have hΔ : |θ2 - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg (predictionTheta row N lval)]
    calc |θ2 - 1| * (((k+1).factorial : ℝ) * (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ))))
        ≤ 1 * (((k+1).factorial : ℝ) * (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ)))) := by
          gcongr
      _ = ((k+1).factorial : ℝ) * (1 + s) ^ (-(1 + ((k+1 : ℕ) : ℝ))) := by ring
      _ ≤ ((k+1).factorial : ℝ) * (1 + s) ^ (-((k+1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hfac
          exact Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 1 + s)
            (by push_cast; linarith)

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma iteratedDeriv_predScalar_bound (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv j (predScalar row N lval) s| ≤
        C * predScalar row N lval s / (predictionTheta row N lval ^ 2 + s) ^ j := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs
    simp only [pow_zero, div_one, one_mul, iteratedDeriv_zero]
    rw [abs_of_pos (predScalar_pos row hN hl s hs)]
  · set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
    have hθ2le : θ2 ≤ 1 := by nlinarith [sq_nonneg (predictionTheta row N lval)]
    set q : ℝ := -(predictionP row / 2) with hqdef
    have hqneg : q < 0 := by
      have hp : 0 < predictionP row := predictionP_pos_s1 hd
      simp [hqdef]; linarith
    let G : ℝ → ℝ := fun v => lval * v ^ q
    let U : ℝ → ℝ := fun r => (θ2 + r) / (1 + r)
    have hUpos : ∀ s : ℝ, 0 ≤ s → 0 < U s := by
      intro s hs
      apply div_pos <;> nlinarith [sq_nonneg (predictionTheta row N lval)]
    have hUle : ∀ s : ℝ, 0 ≤ s → U s ≤ 1 := by
      intro s hs
      refine (div_le_one (by linarith : (0:ℝ) < 1 + s)).mpr ?_
      linarith
    have hUcd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ (j : WithTop ℕ∞) U s := by
      intro s hs
      have hnum : ContDiffAt ℝ (j : WithTop ℕ∞) (fun r : ℝ => θ2 + r) s :=
        contDiffAt_const.add contDiffAt_id
      have hden : ContDiffAt ℝ (j : WithTop ℕ∞) (fun r : ℝ => 1 + r) s :=
        contDiffAt_const.add contDiffAt_id
      exact hnum.div hden (by linarith)
    have hGcd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ (j : WithTop ℕ∞) G (U s) := by
      intro s hs
      have hpow : ContDiffAt ℝ (j : WithTop ℕ∞) (fun v : ℝ => v ^ q) (U s) :=
        Real.contDiffAt_rpow_const_of_ne (hUpos s hs).ne'
      simpa [G] using hpow.const_smul lval
    have hu_deriv : ∀ s : ℝ, 0 ≤ s → ∀ k : ℕ,
        |iteratedDeriv k U s| ≤ (k.factorial : ℝ) * (1 + s) ^ (-(k : ℝ)) := by
      intro s hs k
      simpa [U, θ2] using predScalar_u_deriv_bound row hd hN hl hlh s hs k
    let Bq : ℝ := max 1 (|q| + (j : ℝ))
    have hBq1 : 1 ≤ Bq := le_max_left _ _
    have hBq0 : 0 ≤ Bq := by linarith
    have hcoef_bound : ∀ l : ℕ, l ≤ j →
        |∏ i ∈ Finset.range l, (q - (i : ℝ))| ≤ Bq ^ j := by
      intro l hl
      have hstep : |∏ i ∈ Finset.range l, (q - (i : ℝ))| ≤ Bq ^ l := by
        rw [Finset.abs_prod]
        calc ∏ i ∈ Finset.range l, |q - (i : ℝ)|
            ≤ ∏ _i ∈ Finset.range l, Bq := by
              refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) ?_
              intro i hi
              have hil : (i : ℝ) ≤ (j : ℝ) := by
                have hi' : i < l := Finset.mem_range.mp hi
                exact_mod_cast le_trans (le_of_lt hi') hl
              have h1 : |q - (i : ℝ)| ≤ |q| + (i : ℝ) := by
                simpa [sub_eq_add_neg, abs_neg] using abs_add_le q (-(i : ℝ))
              have h2 : |q| + (i : ℝ) ≤ |q| + (j : ℝ) := by linarith
              exact le_trans h1 (le_trans h2 (le_max_right _ _))
          _ = Bq ^ l := by simp [Finset.prod_const]
      exact le_trans hstep (pow_le_pow_right₀ hBq1 hl)
    refine ⟨(∑ c : OrderedFinpartition j, (Bq ^ j * ((j.factorial : ℝ) ^ j))), ?_, ?_⟩
    · refine Finset.sum_nonneg ?_
      intro c _
      exact mul_nonneg (pow_nonneg hBq0 _) (pow_nonneg (by positivity) _)
    · intro s hs
      have hUs := hUpos s hs
      have hU1s := hUle s hs
      let e : ℝ := (θ2 + s) ^ (-(j : ℝ))
      have hinner_bound : ∀ c : OrderedFinpartition j,
          ∏ m : Fin c.length, |iteratedDeriv (c.partSize m) U s| ≤
            (j.factorial : ℝ) ^ j * (1 + s) ^ (-(j : ℝ)) := by
        intro c
        have h1 : ∏ m : Fin c.length, |iteratedDeriv (c.partSize m) U s| ≤
            ∏ m : Fin c.length, ((c.partSize m).factorial : ℝ) *
              (1 + s) ^ (-((c.partSize m : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun m _ => abs_nonneg _) ?_
          intro m _
          exact hu_deriv s hs (c.partSize m)
        have h2 : (∏ m : Fin c.length, ((c.partSize m).factorial : ℝ) *
              (1 + s) ^ (-((c.partSize m : ℕ) : ℝ))) =
            (∏ m : Fin c.length, ((c.partSize m).factorial : ℝ)) *
              (1 + s) ^ (-(j : ℝ)) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          have hpow : (∏ m : Fin c.length, (1 + s) ^ (-((c.partSize m : ℕ) : ℝ))) =
              (1 + s) ^ (-(j : ℝ)) := by
            have h := Real.rpow_sum_of_pos (a := 1 + s) (by linarith : (0:ℝ) < 1 + s)
              (fun m : Fin c.length => -((c.partSize m : ℕ) : ℝ)) Finset.univ
            rw [← h]
            congr 1
            have hsum := orderedFinpartition_sum_partSize c
            have hcast : ∑ m : Fin c.length, ((c.partSize m : ℕ) : ℝ) = (j : ℝ) := by
              exact_mod_cast hsum
            rw [Finset.sum_neg_distrib, hcast]
          exact hpow
        have h3 : (∏ m : Fin c.length, ((c.partSize m).factorial : ℝ)) ≤
            (j.factorial : ℝ) ^ j := by
          have hfac_le : ∀ m : Fin c.length, ((c.partSize m).factorial : ℝ) ≤
              (j.factorial : ℝ) := by
            intro m
            have hle : c.partSize m ≤ j := c.partSize_le m
            exact_mod_cast Nat.factorial_le hle
          calc (∏ m : Fin c.length, ((c.partSize m).factorial : ℝ))
              ≤ ∏ _m : Fin c.length, ((j.factorial : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun m _ => by positivity) ?_
                intro m _
                exact hfac_le m
            _ = ((j.factorial : ℝ)) ^ c.length := by simp
            _ ≤ ((j.factorial : ℝ)) ^ j := by
                have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
                exact pow_le_pow_right₀ hfac1 c.length_le
        have hpow_nonneg : (0 : ℝ) ≤ (1 + s) ^ (-(j : ℝ)) :=
          Real.rpow_nonneg (by linarith) _
        calc ∏ m : Fin c.length, |iteratedDeriv (c.partSize m) U s|
            ≤ (∏ m : Fin c.length, ((c.partSize m).factorial : ℝ)) *
                (1 + s) ^ (-(j : ℝ)) := by simpa [h2] using le_trans h1 (le_of_eq h2)
          _ ≤ (j.factorial : ℝ) ^ j * (1 + s) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 hpow_nonneg
      have hcomp := iteratedDeriv_comp_eq_sum_orderedFinpartition
        (g := G) (f := U) (x := s) (n := (j : WithTop ℕ∞)) (i := j)
        (hGcd s hs) (hUcd s hs) le_rfl
      have hGfun : (G ∘ U) = predScalar row N lval := by
        funext r
        simp only [Function.comp_apply, G, U, predScalar, hqdef, hθ2def]
        congr 1
        ring_nf
      rw [hGfun] at hcomp
      rw [hcomp]
      have hterm : ∀ c : OrderedFinpartition j,
          |iteratedDeriv c.length G (U s) *
              ∏ m : Fin c.length, iteratedDeriv (c.partSize m) U s| ≤
            (Bq ^ j * (j.factorial : ℝ) ^ j) *
              (predScalar row N lval s / (θ2 + s) ^ j) := by
        intro c
        rw [abs_mul]
        have hlenc : c.length ≤ j := c.length_le
        have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
        have hGderiv : iteratedDeriv c.length G (U s) =
            lval * (∏ i ∈ Finset.range c.length, (q - (i : ℝ))) *
              (U s) ^ (q - (c.length : ℝ)) := by
          simp only [G]
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_rpow_const_of_pos q c.length hUs]
          ring_nf
        rw [hGderiv]
        have hpow_pos : 0 < (U s) ^ (q - (c.length : ℝ)) := Real.rpow_pos_of_pos hUs _
        have hcoef := hcoef_bound c.length hlenc
        have hGabs : |lval * (∏ i ∈ Finset.range c.length, (q - (i : ℝ))) *
              (U s) ^ (q - (c.length : ℝ))| =
            lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
              (U s) ^ (q - (c.length : ℝ)) := by
          rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos hpow_pos]
        rw [hGabs]
        have hexp_le : q - (c.length : ℝ) ≥ q - (j : ℝ) := by
          have : (c.length : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlenc
          linarith
        have hpow_le : (U s) ^ (q - (c.length : ℝ)) ≤ (U s) ^ (q - (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hUs hU1s hexp_le
        have hgj : lval * (U s) ^ (q - (j : ℝ)) =
            predScalar row N lval s * (U s) ^ (-(j : ℝ)) := by
          have hadd : U s ^ (q - (j : ℝ)) = U s ^ q * U s ^ (-(j : ℝ)) := by
            rw [show q - (j : ℝ) = q + -(j : ℝ) by ring, Real.rpow_add hUs]
          rw [hadd]
          simp [predScalar, U, hqdef, hθ2def]
          ring
        have hUj : (U s) ^ (-(j : ℝ)) * (1 + s) ^ (-(j : ℝ)) =
            (θ2 + s) ^ (-(j : ℝ)) := by
          simp only [U]
          rw [Real.div_rpow (by positivity) (by positivity)]
          have hpos : 0 < (1 + s) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
          field_simp [hpos.ne']
        have hfinal : lval * abs (∏ i ∈ Finset.range c.length, (q - (i : ℝ))) *
              (U s) ^ (q - (c.length : ℝ)) *
              (∏ m : Fin c.length, abs (iteratedDeriv (c.partSize m) U s)) ≤
            (Bq ^ j * (j.factorial : ℝ) ^ j) *
              (predScalar row N lval s / (θ2 + s) ^ j) := by
          have hproc : lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
                (U s) ^ (q - (c.length : ℝ)) ≤
              predScalar row N lval s * (U s) ^ (-(j : ℝ)) * Bq ^ j := by
            have h1 : lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
                  (U s) ^ (q - (c.length : ℝ)) ≤
                lval * Bq ^ j * (U s) ^ (q - (c.length : ℝ)) := by
              have h0 : 0 ≤ lval * (U s) ^ (q - (c.length : ℝ)) := by positivity
              have := mul_le_mul_of_nonneg_right hcoef h0
              nlinarith
            have h2 : lval * Bq ^ j * (U s) ^ (q - (c.length : ℝ)) ≤
                lval * Bq ^ j * (U s) ^ (q - (j : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
            have h3 : lval * Bq ^ j * (U s) ^ (q - (j : ℝ)) =
                predScalar row N lval s * (U s) ^ (-(j : ℝ)) * Bq ^ j := by
              rw [show lval * Bq ^ j * (U s) ^ (q - (j : ℝ)) =
                  Bq ^ j * (lval * (U s) ^ (q - (j : ℝ))) by ring, hgj]
              ring
            linarith
          have hinner := hinner_bound c
          have hproc_nonneg : 0 ≤ lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
              (U s) ^ (q - (c.length : ℝ)) := by
            exact mul_nonneg (mul_nonneg hl.le (abs_nonneg _)) hpow_pos.le
          calc lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
                (U s) ^ (q - (c.length : ℝ)) *
                (∏ m : Fin c.length, |iteratedDeriv (c.partSize m) U s|)
              ≤ (lval * |∏ i ∈ Finset.range c.length, (q - (i : ℝ))| *
                  (U s) ^ (q - (c.length : ℝ))) *
                  ((j.factorial : ℝ) ^ j * (1 + s) ^ (-(j : ℝ))) :=
                mul_le_mul_of_nonneg_left hinner hproc_nonneg
            _ ≤ (predScalar row N lval s * (U s) ^ (-(j : ℝ)) * Bq ^ j) *
                  ((j.factorial : ℝ) ^ j * (1 + s) ^ (-(j : ℝ))) := by
                refine mul_le_mul_of_nonneg_right hproc ?_
                positivity
            _ = (Bq ^ j * (j.factorial : ℝ) ^ j) *
                  (predScalar row N lval s * ((U s) ^ (-(j : ℝ)) * (1 + s) ^ (-(j : ℝ)))) := by ring
            _ = (Bq ^ j * (j.factorial : ℝ) ^ j) *
                  (predScalar row N lval s / (θ2 + s) ^ j) := by
                rw [hUj]
                congr 1
                rw [div_eq_mul_inv]
                congr 1
                rw [← Real.rpow_natCast (θ2 + s) j, ← Real.rpow_neg (by positivity) (j : ℝ)]
        rw [Finset.abs_prod] at hfinal
        simpa only [Finset.abs_prod] using hfinal
      calc |∑ c : OrderedFinpartition j,
            iteratedDeriv c.length G (U s) *
              ∏ m : Fin c.length, iteratedDeriv (c.partSize m) U s|
          ≤ ∑ c : OrderedFinpartition j,
              |iteratedDeriv c.length G (U s) *
                ∏ m : Fin c.length, iteratedDeriv (c.partSize m) U s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : OrderedFinpartition j,
              (Bq ^ j * (j.factorial : ℝ) ^ j) *
                (predScalar row N lval s / (θ2 + s) ^ j) :=
            Finset.sum_le_sum (fun c _ => hterm c)
        _ = (∑ c : OrderedFinpartition j, (Bq ^ j * (j.factorial : ℝ) ^ j)) *
              predScalar row N lval s / (θ2 + s) ^ j := by
            rw [← Finset.sum_mul]
            rw [mul_div_assoc]


end RieszChaos
