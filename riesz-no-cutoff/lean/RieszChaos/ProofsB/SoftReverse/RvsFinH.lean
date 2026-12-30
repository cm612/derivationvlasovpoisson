module

public import RieszChaos.ProofsB.SoftReverse.RvsFinG

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} [Fintype X]

/-- **Approximation inequality.** For a bounded measurable kernel `H` and a cell function
`G`, the averaged kernel satisfies `‖H - P H‖² ≤ 8 ‖H - G∘c‖²`. -/
lemma rvsApprox_ineq (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {H : Ω × Ω → ℝ} (hHm : Measurable H) {B : ℝ}
    (hHB : ∀ q, |H q| ≤ B) (G : X → X → ℝ) :
    ∫ q : Ω × Ω, (H q - rvsPr μ c H q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
      8 * ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) := by
  obtain ⟨B₁, hB₁⟩ := rvsCell_bdd c G
  have hΦB : ∀ q : Ω × Ω, |rvsCellFn c G q| ≤ |B₁| := fun q => (hB₁ q).trans (le_abs_self _)
  have hFB : ∀ q : Ω × Ω, |H q - rvsCellFn c G q| ≤ |B| + |B₁| := fun q =>
    (abs_sub _ _).trans (add_le_add ((hHB q).trans (le_abs_self _)) (hΦB q))
  have hFm : Measurable (fun q : Ω × Ω => H q - rvsCellFn c G q) :=
    hHm.sub (rvsCell_fn_meas hc G)
  have hΦm : Measurable (rvsCellFn c G) := rvsCell_fn_meas hc G
  have hΦint : Integrable (rvsCellFn c G) (μ.prod μ) := rvsInt_of_bdd hΦm hΦB
  have hFint : Integrable (fun q : Ω × Ω => H q - rvsCellFn c G q) (μ.prod μ) :=
    rvsInt_of_bdd hFm hFB
  have hFint2 : Integrable (fun q : Ω × Ω => (H q - rvsCellFn c G q) ^ 2) (μ.prod μ) :=
    rvsInt_sq_of_bdd hFm hFB
  -- the averaging splits along `H = F + Φ`
  have hPH : ∀ q : Ω × Ω, rvsPr μ c H q.1 q.2 =
      rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2 + rvsPr μ c (rvsCellFn c G) q.1 q.2 := by
    intro q
    have h := rvsPr_add μ c hc hFint hΦint q.1 q.2
    have hfun : (fun p : Ω × Ω => (H p - rvsCellFn c G p) + rvsCellFn c G p) = H := by
      funext p; ring
    rw [hfun] at h
    exact h
  have hsplit : ∀ q : Ω × Ω, H q - rvsPr μ c H q.1 q.2 =
      ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) +
        (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) := by
    intro q
    rw [hPH q]
    ring
  have hPFB : ∀ q : Ω × Ω, |rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2| ≤
      |B| + |B₁| := fun q => by
    rw [rvsPr_eq]; exact rvsK_bound c hc (by positivity) hFB _ _
  have hPFm : Measurable (fun q : Ω × Ω => rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) :=
    rvsPr_meas μ c hc _
  have hD1 : Integrable (fun q : Ω × Ω =>
      ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2)
      (μ.prod μ) := by
    refine rvsInt_sq_of_bdd (hFm.sub hPFm) (B := 2 * (|B| + |B₁|)) fun q => ?_
    have h1 := hFB q
    have h2 := hPFB q
    exact (abs_sub _ _).trans (by linarith)
  have hD2 : Integrable (fun q : Ω × Ω => (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2)
      (μ.prod μ) := by
    refine rvsInt_sq_of_bdd (hΦm.sub (rvsPr_meas μ c hc _)) (B := 2 * |B₁|) fun q => ?_
    have h1 := hΦB q
    have h2 : |rvsPr μ c (rvsCellFn c G) q.1 q.2| ≤ |B₁| := by
      rw [rvsPr_eq]; exact rvsK_bound c hc (abs_nonneg _) hΦB _ _
    exact (abs_sub _ _).trans (by linarith)
  have hfix := rvsPr_fix_int μ c hc G
  have hsq := rvsPr_sq_le μ c hc (F := fun q : Ω × Ω => H q - rvsCellFn c G q) hFint
    (hFint2) (B := |B| + |B₁|) (by positivity) hFB
  have hPFint2 : Integrable (fun q : Ω × Ω =>
      (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2) (μ.prod μ) :=
    rvsInt_sq_of_bdd hPFm hPFB
  have hPHB : ∀ q : Ω × Ω, |rvsPr μ c H q.1 q.2| ≤ |B| := fun q => by
    rw [rvsPr_eq]; exact rvsK_bound c hc (abs_nonneg _) (fun p => (hHB p).trans (le_abs_self _)) _ _
  have hLHSint : Integrable (fun q : Ω × Ω => (H q - rvsPr μ c H q.1 q.2) ^ 2) (μ.prod μ) :=
    rvsInt_sq_of_bdd (hHm.sub (rvsPr_meas μ c hc H)) (B := 2 * |B|) fun q => by
      have h1 : |H q| ≤ |B| := (hHB q).trans (le_abs_self _)
      have h2 := hPHB q
      exact (abs_sub _ _).trans (by linarith)
  have hsplitInt : Integrable (fun q : Ω × Ω =>
      (((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) +
        (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2)) ^ 2) (μ.prod μ) :=
    hLHSint.congr (ae_of_all _ fun q => by
      show (H q - rvsPr μ c H q.1 q.2) ^ 2 = _
      rw [hsplit q])
  -- step 1: pointwise (a+b)^2 ≤ 2a^2 + 2b^2
  have hstep0 : ∫ q : Ω × Ω, (H q - rvsPr μ c H q.1 q.2) ^ 2 ∂(μ.prod μ) =
      ∫ q : Ω × Ω, (((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) +
        (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2)) ^ 2 ∂(μ.prod μ) := by
    congr 1; funext q; rw [hsplit q]
  have hstep1 : ∫ q : Ω × Ω, (((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) +
        (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2)) ^ 2 ∂(μ.prod μ) ≤
      ∫ q : Ω × Ω, (2 * ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 +
          2 * (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2) ∂(μ.prod μ) := by
    have hR : Integrable (fun q : Ω × Ω => 2 * ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 +
          2 * (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2) (μ.prod μ) :=
      (hD1.const_mul 2).add (hD2.const_mul 2)
    refine integral_mono_of_nonneg (ae_of_all _ fun q => sq_nonneg _) hR (ae_of_all _ fun q => ?_)
    nlinarith [sq_nonneg (((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) -
        (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2))]
  -- step 2: the cell part is killed by `hfix`
  have hstep2 : ∫ q : Ω × Ω, (2 * ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 +
          2 * (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2) ∂(μ.prod μ) =
      2 * ∫ q : Ω × Ω, ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) := by
    rw [integral_add (hD1.const_mul 2) (hD2.const_mul 2), integral_const_mul, integral_const_mul, hfix]
    ring
  -- step 3: the remaining term, by Cauchy-type bound and contraction
  have hstep3 : ∫ q : Ω × Ω, ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
      4 * ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) := by
    have hRi : Integrable (fun q : Ω × Ω => 2 * (H q - rvsCellFn c G q) ^ 2 +
        2 * (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2) (μ.prod μ) :=
      (hFint2.const_mul 2).add (hPFint2.const_mul 2)
    have heq : ∫ q : Ω × Ω, (2 * (H q - rvsCellFn c G q) ^ 2 +
        2 * (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2) ∂(μ.prod μ) =
        2 * ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) +
          2 * ∫ q : Ω × Ω, (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) := by
      rw [integral_add (hFint2.const_mul 2) (hPFint2.const_mul 2), integral_const_mul, integral_const_mul]
    have hmono : ∫ q : Ω × Ω, ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
        ∫ q : Ω × Ω, (2 * (H q - rvsCellFn c G q) ^ 2 +
          2 * (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2) ∂(μ.prod μ) :=
      integral_mono hD1 hRi fun q => by
        nlinarith [sq_nonneg ((H q - rvsCellFn c G q) + rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2)]
    have hPF : ∫ q : Ω × Ω, (rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
        ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) := hsq
    have hF2' : 0 ≤ ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) := integral_nonneg fun q => sq_nonneg _
    linarith
  -- assemble
  have hfinal : ∫ q : Ω × Ω, (H q - rvsPr μ c H q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
      8 * ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ) := by
    have h3 : 2 * ∫ q : Ω × Ω, ((H q - rvsCellFn c G q) - rvsPr μ c (fun q : Ω × Ω => H q - rvsCellFn c G q) q.1 q.2) ^ 2 ∂(μ.prod μ) ≤
        2 * (4 * ∫ q : Ω × Ω, (H q - rvsCellFn c G q) ^ 2 ∂(μ.prod μ)) := mul_le_mul_of_nonneg_left hstep3 (by norm_num)
    linarith [hstep0, hstep1, hstep2]
  exact hfinal

end RieszChaos.ProofsB
