module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase01

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_iteratedDeriv_predScalar_bound (row : ScalesRow) (hd : (row.d : ℝ) < 1) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ s : ℝ, 0 ≤ s →
      |iteratedDeriv j (predScalar row N lval) s| ≤
        C * predScalar row N lval s / (predictionTheta row N lval ^ 2 + s) ^ j := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, by norm_num, ?_⟩
    intro N hN lval hl hlh s hs
    simp only [pow_zero, div_one, one_mul, iteratedDeriv_zero]
    rw [abs_of_pos (predScalar_pos row hN hl s hs)]
  · set q : ℝ := -(predictionP row / 2) with hqdef
    have hqneg : q < 0 := by
      have hp : 0 < predictionP row := predictionP_pos_s1 hd
      simp [hqdef]; linarith
    let Bq : ℝ := max 1 (|q| + (j : ℝ))
    have hBq1 : 1 ≤ Bq := le_max_left _ _
    have hBq0 : 0 ≤ Bq := by linarith
    refine ⟨(∑ c : OrderedFinpartition j, (Bq ^ j * ((j.factorial : ℝ) ^ j))), ?_, ?_⟩
    · refine Finset.sum_nonneg ?_
      intro c _
      exact mul_nonneg (pow_nonneg hBq0 _) (pow_nonneg (by positivity) _)
    · intro N hN lval hl hlh s hs
      set θ2 : ℝ := predictionTheta row N lval ^ 2 with hθ2def
      have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
      have hθ1 : predictionTheta row N lval ≤ 1 := predictionTheta_le_one_s1 hd hN hl hlh
      have hθ2le : θ2 ≤ 1 := by nlinarith [sq_nonneg (predictionTheta row N lval)]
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

#print axioms sge_iteratedDeriv_predScalar_bound

end RieszChaos.ProofsB
