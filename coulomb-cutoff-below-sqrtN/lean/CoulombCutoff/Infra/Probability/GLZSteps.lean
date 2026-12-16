module

public import CoulombCutoff.Infra.Probability.Norms
public import CoulombCutoff.Infra.Probability.MomentInequalities
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Probability.Independence.Basic

/-!
# Generic steps of the Giné--Latała--Zinn bound (node A.I6.4)

Steps of the proof of `eq:glz` of rev4 (R4.3.2) that hold for an arbitrary bounded kernel
(see `harness/notes/A.I6.4.md`):
* Step A (`glz_cond_rosenthal`): Rosenthal--Pinelis in the first sample, conditionally on an
  arbitrary second random element, integrated by Fubini--Minkowski;
* Step B (`glz_row_rosenthal`): the same with the roles of the variables exchanged;
* interpolation of the `L^q` quantities between the `L²` norm and the row/sup norms
  (`glz_interp_row`, `glz_interp_sup`) and Young's inequality (`glz_young_row`, `glz_young_sup`);
* the final arithmetic (`glz_assembly_arith`, `glz_normalize`).
The sum form of Rosenthal's inequality together with the interpolation replaces the maximal terms
of [GLZ, Thm 3.2] (their conversion inequality (2.6)); no `N^{1/q}` loss and no case split at
`q = log N` occur. All quantities are in `ℝ≥0∞`.
Main declarations: `glz_fiber_rosenthal`, `glz_cond_rosenthal`, `glz_row_rosenthal`,
`glz_assembly_arith`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u


/-- Measurability of `c ↦ H (f c) (g c)` for jointly measurable `H`. -/
theorem measurable_H_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {H : α → α → ℝ} (hm : Measurable (Function.uncurry H))
    {f g : γ → α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun c => H (f c) (g c)) :=
  hm.comp (hf.prodMk hg)

/-- Fibrewise `L^q` bounds integrate to a product bound (Fubini + Minkowski). -/
theorem eLpNorm_prod_le_of_fiber {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {ν₁ : Measure β} {ν₂ : Measure γ} [SFinite ν₁] [SFinite ν₂]
    (F : β × γ → ℝ) (hF : Measurable F) (q : ℝ) (hq : 1 ≤ q) (A B : γ → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B)
    (h : ∀ y, eLpNorm (fun x => F (x, y)) (ENNReal.ofReal q) ν₁ ≤ A y + B y) :
    eLpNorm F (ENNReal.ofReal q) (ν₁.prod ν₂) ≤
      (∫⁻ y, A y ^ q ∂ν₂) ^ (1 / q) + (∫⁻ y, B y ^ q ∂ν₂) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hnt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt, ENNReal.toReal_ofReal hq0.le,
    lintegral_prod_symm _ (by fun_prop)]
  swap
  · exact hF.aestronglyMeasurable
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le hA.aemeasurable hB.aemeasurable hq)
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine lintegral_mono fun y => ?_
  have := h y
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne hnt, ENNReal.toReal_ofReal hq0.le] at this
  swap
  · exact (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have h2 := ENNReal.rpow_le_rpow this hq0.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at h2
  exact h2



/-- Constant pulls out of the `L^q` norm. -/
theorem lpn_const_mul {γ : Type*} [MeasurableSpace γ] {ν : Measure γ} (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : γ → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (∫⁻ y, (c * f y) ^ q ∂ν) ^ (1 / q) = c * (∫⁻ y, f y ^ q ∂ν) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne',
    ENNReal.rpow_one]

/-- `L²` seminorm as a lintegral. -/
theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp

/-- Rosenthal--Pinelis (sum form) for `∑_i φ(x_i)` with `x_i` i.i.d. `μ`. -/
theorem glz_fiber_rosenthal {C0 : ℝ}
    (hR : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (B : ℝ) (_ : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C0 *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)))
    {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ)
    (φ : α → ℝ) (hφ : Measurable φ) (hφc : ∫ z, φ z ∂μ = 0) (B : ℝ) (hφb : ∀ z, |φ z| ≤ B)
    (q : ℝ) (hq : 2 ≤ q) :
    eLpNorm (fun x : Fin N → α => ∑ i, φ (x i)) (ENNReal.ofReal q) (Measure.pi fun _ => μ) ≤
      ENNReal.ofReal C0 *
        (ENNReal.ofReal (Real.sqrt q) * (N * ∫⁻ z, ‖φ z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * (N * ∫⁻ z, ‖φ z‖ₑ ^ q ∂μ) ^ (1 / q)) := by
  have hint : ∀ (t : ℝ) (i : Fin N),
      ∫⁻ x : Fin N → α, ‖φ (x i)‖ₑ ^ t ∂(Measure.pi fun _ : Fin N => μ) =
        ∫⁻ z, ‖φ z‖ₑ ^ t ∂μ := by
    intro t i
    have := lintegral_map (μ := Measure.pi fun _ : Fin N => μ)
      (f := fun z => ‖φ z‖ₑ ^ t) (g := fun x : Fin N → α => x i)
      (by have := hφ.eNorm; fun_prop) (measurable_pi_apply i)
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq] at this
    exact this.symm
  have h := hR (Fin N → α) (Measure.pi fun _ => μ) N (fun i x => φ (x i))
    (fun i => hφ.comp (measurable_pi_apply i))
    (iIndepFun_pi (X := fun _ => φ) (fun _ => hφ.aemeasurable))
    (fun i => by rw [integral_comp_eval hφ.aestronglyMeasurable]; exact hφc) B
    (fun i x => hφb (x i)) q hq
  simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- Step A (conditional Rosenthal in the first sample): for `F` bounded, jointly measurable and
centred in its first variable for every value `w` of the second, and `I ⊆ Fin n`,
`‖∑_{i∈I} F(x_i, w)‖_{L^q(μ^{⊗n} ⊗ P)} ≤ C (√q √n ‖w ↦ ‖F(·,w)‖_{L²(μ)}‖_{L^q(P)}
  + q n^{1/q} ‖F‖_{L^q(μ ⊗ P)})`.
Proof: for each `w`, `glz_fiber_rosenthal` with `φ = 1_{i∈I} F(·, w)` (or `rosenthal_sum_moment`
directly with `ξ_i(x) = if i ∈ I then F(x_i,w) else 0`); then `eLpNorm_prod_le_of_fiber` and
`lpn_const_mul`, as in the proof of the former `glz_conditional_rosenthal`
(`harness/notes/A.I6.4-old-GLZ.lean.txt`). -/
theorem glz_cond_rosenthal :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (I : Finset (Fin n)) (F : α → Ω → ℝ) (_ : Measurable (Function.uncurry F))
      (B : ℝ) (_ : ∀ z w, |F z w| ≤ B) (_ : ∀ w, ∫ z, F z w ∂μ = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun p : (Fin n → α) × Ω => ∑ i ∈ I, F (p.1 i) p.2) (ENNReal.ofReal q)
          ((Measure.pi fun _ : Fin n => μ).prod P) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q * Real.sqrt n) *
              (∫⁻ w, eLpNorm (fun z => F z w) 2 μ ^ q ∂P) ^ (1 / q) +
            ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) *
              eLpNorm (fun p : α × Ω => F p.1 p.2) (ENNReal.ofReal q) (μ.prod P)) := by
  sorry

/-- Step B (Rosenthal in the second sample, for each fixed first variable): for `G` bounded,
jointly measurable, centred in its second variable, and `J ⊆ Fin n`,
`‖(z, y) ↦ ∑_{k∈J} G(z, y_k)‖_{L^q(μ ⊗ μ^{⊗n})} ≤ C (√q √n ‖z ↦ ‖G(z,·)‖_{L²}‖_{L^q(μ)}
  + q n^{1/q} ‖G‖_{L^q(μ⊗μ)})`.
Proof: `glz_cond_rosenthal` with `Ω = α`, `P = μ`, `F y z = G z y`, then `Prod.swap`
(`measurePreserving_swap`, `eLpNorm_comp_measurePreserving`). -/
theorem glz_row_rosenthal :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (n : ℕ) (J : Finset (Fin n)) (G : α → α → ℝ) (_ : Measurable (Function.uncurry G))
      (B : ℝ) (_ : ∀ z y, |G z y| ≤ B) (_ : ∀ z, ∫ y, G z y ∂μ = 0) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun p : α × (Fin n → α) => ∑ k ∈ J, G p.1 (p.2 k)) (ENNReal.ofReal q)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q * Real.sqrt n) *
              (∫⁻ z, eLpNorm (fun y => G z y) 2 μ ^ q ∂μ) ^ (1 / q) +
            ENNReal.ofReal (q * (n : ℝ) ^ (1 / q)) *
              eLpNorm (fun p : α × α => G p.1 p.2) (ENNReal.ofReal q) (μ.prod μ)) := by
  sorry

/-- Interpolation of the row moment: `(∫ ‖G(z,·)‖₂^q dμ(z))^{1/q} ≤ ‖G‖_row^{1-2/q} ‖G‖₂^{2/q}`
(pointwise `‖G(z,·)‖₂^q ≤ ‖G‖_row^{q-2} ‖G(z,·)‖₂²`, then Tonelli `∫ ‖G(z,·)‖₂² = ‖G‖₂²`). -/
theorem glz_interp_row {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (G : α → α → ℝ) (hG : Measurable (Function.uncurry G)) {q : ℝ} (hq : 2 ≤ q) :
    (∫⁻ z, eLpNorm (fun y => G z y) 2 μ ^ q ∂μ) ^ (1 / q) ≤
      rowNorm μ G ^ (1 - 2 / q) * HNorm2 μ G ^ (2 / q) := by
  sorry

/-- Interpolation of the `L^q(μ⊗μ)` norm: `‖G‖_q ≤ ‖G‖_∞^{1-2/q} ‖G‖₂^{2/q}`
(pointwise `|G|^q ≤ ‖G‖_∞^{q-2} |G|²`). -/
theorem glz_interp_sup {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (G : α → α → ℝ) (hG : Measurable (Function.uncurry G)) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun p : α × α => G p.1 p.2) (ENNReal.ofReal q) (μ.prod μ) ≤
      supNorm G ^ (1 - 2 / q) * HNorm2 μ G ^ (2 / q) := by
  sorry

/-- Young for the row term: with `a = q^{3/2} √N R`, `b = √q N h`, the left side equals
`q^{2/q} a^{1-2/q} b^{2/q} ≤ q^{2/q} (a + b)` and `q^{2/q} ≤ e^{2/e} < 3`. -/
theorem glz_young_row {q : ℝ} (hq : 2 ≤ q) (N : ℕ) (R h : ℝ≥0∞) :
    ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * ENNReal.ofReal (Real.sqrt q * Real.sqrt N) *
        (R ^ (1 - 2 / q) * h ^ (2 / q)) ≤
      3 * (ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R +
        ENNReal.ofReal (Real.sqrt q * N) * h) := by
  sorry

/-- Young for the sup term: with `a = q² A`, `b = √q N h`, the left side equals
`q^{3/q} a^{1-2/q} b^{2/q} ≤ q^{3/q} (a + b)` and `q^{3/q} ≤ e^{3/e} < 4`. -/
theorem glz_young_sup {q : ℝ} (hq : 2 ≤ q) (N : ℕ) (A h : ℝ≥0∞) :
    ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) *
        (A ^ (1 - 2 / q) * h ^ (2 / q)) ≤
      4 * (ENNReal.ofReal (q ^ 2) * A + ENNReal.ofReal (Real.sqrt q * N) * h) := by
  sorry

/-- Final arithmetic for the unnormalised decoupled sum `T`: combines Step A (`hA`), Step B
(`hB`), the interpolations (`hC1`, `hC2`) and the column moment bound (`hD`), using
`glz_young_row` and `glz_young_sup`; the constant is `cA (cD + 7 cB)`. -/
theorem glz_assembly_arith {q : ℝ} (hq : 2 ≤ q) (N : ℕ) {cA cB cD : ℝ} (hcA : 0 ≤ cA)
    (hcB : 0 ≤ cB) (hcD : 0 ≤ cD) (T Z Φ Rq Hq h o R A : ℝ≥0∞)
    (hA : T ≤ ENNReal.ofReal cA * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * Z +
      ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * Φ))
    (hB : Φ ≤ ENNReal.ofReal cB * (ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * Rq +
      ENNReal.ofReal (q * (N : ℝ) ^ (1 / q)) * Hq))
    (hC1 : Rq ≤ R ^ (1 - 2 / q) * h ^ (2 / q)) (hC2 : Hq ≤ A ^ (1 - 2 / q) * h ^ (2 / q))
    (hD : Z ≤ ENNReal.ofReal cD * (ENNReal.ofReal (Real.sqrt N) * h +
      ENNReal.ofReal (Real.sqrt q * Real.sqrt N) * o + ENNReal.ofReal q * R)) :
    T ≤ ENNReal.ofReal (cA * (cD + 7 * cB)) *
      (ENNReal.ofReal (Real.sqrt q * N) * h + ENNReal.ofReal (q * N) * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R + ENNReal.ofReal (q ^ 2) * A) := by
  sorry

/-- Normalisation by `N⁻¹` (`eLpNorm_const_smul`; `N⁻¹ √q N = √q`, `N⁻¹ q N = q`,
`N⁻¹ q^{3/2} √N = q^{3/2}/√N`, `N⁻¹ q² = q²/N`). -/
theorem glz_normalize {X : Type*} [MeasurableSpace X] (ν : Measure X) (f : X → ℝ) {q : ℝ}
    (hq : 2 ≤ q) {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (h o R A : ℝ≥0∞)
    (hf : eLpNorm f (ENNReal.ofReal q) ν ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (Real.sqrt q * N) * h + ENNReal.ofReal (q * N) * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) * Real.sqrt N) * R + ENNReal.ofReal (q ^ 2) * A)) :
    eLpNorm (fun x => (N : ℝ)⁻¹ * f x) (ENNReal.ofReal q) ν ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (Real.sqrt q) * h + ENNReal.ofReal q * o +
        ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * R + ENNReal.ofReal (q ^ 2 / N) * A) := by
  sorry

end CoulombCutoff
