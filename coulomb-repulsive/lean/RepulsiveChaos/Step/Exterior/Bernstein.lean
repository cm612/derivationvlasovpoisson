module

public import CoulombCutoff.Infra.Probability.Bernstein
public import CoulombCutoff.Infra.Probability.BernsteinRow

/-!
Fibre Bernstein bounds for the exterior step (E2/E3 support).

The scalar and vector Bernstein inequalities are imported from `CoulombCutoff`
(`bernstein_signed`, `bernstein_signed_vector`). This file adds the two pieces
needed to apply them to a row with a fixed centre: the i.i.d. marginal identity
for `Measure.pi`, and the one-coordinate Fubini bound that reduces the row event
to a supremum over centres.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

/-- Marginal of one coordinate of an i.i.d. product: `∫ g(ω k) dπ = ∫ g dμ`. -/
lemma pi_marginal_integral (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} {g : α → ℝ}
    (hg : Measurable g) (k : Fin n) :
    ∫ ω, g (ω k) ∂(Measure.pi fun _ : Fin n => μ) = ∫ z, g z ∂μ := by
  have hm := measurePreserving_eval (fun _ : Fin n => μ) k
  have h := integral_map (μ := Measure.pi fun _ : Fin n => μ) (φ := Function.eval k)
    hm.measurable.aemeasurable (f := g)
    (by rw [hm.map_eq]; exact hg.aestronglyMeasurable)
  rw [hm.map_eq] at h
  exact h.symm

/-- Bernstein for a centred, bounded vector sum over a fixed finite set `S` of i.i.d.
coordinates. The centre is fixed, so the summands are i.i.d. under `Measure.pi`. -/
lemma fibre_signed_vector (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ}
    (Y : α → CoulombCutoff.Pos) (hY : Measurable Y) (S : Finset (Fin n))
    {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (hcentred : ∀ j : Fin 3, ∫ z, (Y z).ofLp j ∂μ = 0)
    (hbound : ∀ z (j : Fin 3), |(Y z).ofLp j| ≤ b)
    (hvar : ∫ z, ‖Y z‖ ^ 2 ∂μ ≤ V) (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin n => μ)
        {ω | Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * V) * t) + 2 / 3 * b * t) ≤
          ‖∑ k ∈ S, Y (ω k)‖}
      ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
  classical
  obtain ⟨X, hXapp⟩ : ∃ X : Fin n → α → CoulombCutoff.Pos,
      ∀ k z, X k z = if k ∈ S then Y z else 0 :=
    ⟨fun k z => if k ∈ S then Y z else 0, fun _ _ => rfl⟩
  have hXm : ∀ k, Measurable (X k) := by
    intro k
    by_cases hk : k ∈ S
    · have e : X k = Y := funext fun z => by simp [hXapp, hk]
      rw [e]; exact hY
    · have e : X k = fun _ => 0 := funext fun z => by simp [hXapp, hk]
      rw [e]; exact measurable_const
  have hsum : ∀ ω : Fin n → α, ∑ k, X k (ω k) = ∑ k ∈ S, Y (ω k) := by
    intro ω
    simp only [hXapp]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcoord : ∀ j : Fin 3, Measurable (fun v : CoulombCutoff.Pos => v.ofLp j) :=
    fun j => (EuclideanSpace.proj j).continuous.measurable
  have hcent : ∀ k (j : Fin 3),
      ∫ ω, (X k (ω k)).ofLp j ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
    intro k j
    by_cases hk : k ∈ S
    · have e : ∀ ω : Fin n → α, (X k (ω k)).ofLp j = (fun z => (Y z).ofLp j) (ω k) :=
        fun ω => by simp [hXapp, hk]
      simp only [e]
      exact (pi_marginal_integral μ (g := fun z => (Y z).ofLp j) ((hcoord j).comp hY) k).trans
        (hcentred j)
    · have e : ∀ ω : Fin n → α, (X k (ω k)).ofLp j = 0 := fun ω => by simp [hXapp, hk]
      simp only [e, integral_zero]
  have hbd : ∀ k (j : Fin 3), ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μ),
      |(X k (ω k)).ofLp j| ≤ b := by
    intro k j
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hk : k ∈ S
    · simpa [hXapp, hk] using hbound (ω k) j
    · simp [hXapp, hk, hb.le]
  have hvar' : ∀ k, ∫ ω, ‖X k (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤ V := by
    intro k
    by_cases hk : k ∈ S
    · have e : ∀ ω : Fin n → α, ‖X k (ω k)‖ ^ 2 = (fun z => ‖Y z‖ ^ 2) (ω k) :=
        fun ω => by simp [hXapp, hk]
      simp only [e]
      exact (pi_marginal_integral μ (g := fun z => ‖Y z‖ ^ 2) (hY.norm.pow_const 2) k).trans_le hvar
    · have e : ∀ ω : Fin n → α, ‖X k (ω k)‖ ^ 2 = 0 := fun ω => by simp [hXapp, hk]
      simp only [e, integral_zero]
      exact hV
  have hvarsum : ∑ k, ∫ ω, ‖X k (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤ (n : ℝ) * V := by
    calc ∑ k, ∫ ω, ‖X k (ω k)‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ)
        ≤ ∑ _k : Fin n, V := Finset.sum_le_sum fun k _ => hvar' k
      _ = (n : ℝ) * V := by simp
  have hB := CoulombCutoff.bernstein_signed_vector (Measure.pi fun _ : Fin n => μ)
    (fun k ω => X k (ω k)) b ((n : ℝ) * V) hb (mul_nonneg (Nat.cast_nonneg n) hV)
    (fun k => (hXm k).comp (measurable_pi_apply k))
    (iIndepFun_pi (μ := fun _ : Fin n => μ) (fun k => (hXm k).aemeasurable))
    hcent hbd hvarsum t ht
  have hset : {ω : Fin n → α | Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * V) * t) + 2 / 3 * b * t) ≤
        ‖∑ k ∈ S, Y (ω k)‖} =
      {ω : Fin n → α | Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * V) * t) + 2 / 3 * b * t) ≤
        ‖∑ i, X i (ω i)‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum]
  rw [hset]
  exact hB

/-- One-coordinate Fubini: if every fibre over a centre `x` has measure at most `c`,
then the event on `Fin (n+1)` with centre coordinate `i₀` has measure at most `c`. -/
lemma pi_fibre_le (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (i₀ : Fin (n + 1))
    (S : Set (α × (Fin n → α))) (hS : MeasurableSet S) (c : ENNReal)
    (h : ∀ x, Measure.pi (fun _ : Fin n => μ) (Prod.mk x ⁻¹' S) ≤ c) :
    Measure.pi (fun _ : Fin (n + 1) => μ)
        {Z | (Z i₀, fun k => Z (i₀.succAbove k)) ∈ S} ≤ c := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i₀)
      (Measure.pi fun _ : Fin (n + 1) => μ)
      (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i₀
  have hpre : {Z : Fin (n + 1) → α | (Z i₀, fun k => Z (i₀.succAbove k)) ∈ S} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) i₀) ⁻¹' S := by
    ext Z
    rfl
  rw [hpre, hmp.measure_preimage_equiv, Measure.prod_apply hS]
  calc ∫⁻ x, Measure.pi (fun _ : Fin n => μ) (Prod.mk x ⁻¹' S) ∂μ ≤ ∫⁻ _, c ∂μ :=
        lintegral_mono fun x => h x
    _ = c := by simp

/-- Reindexing a row sum over `J` with the centre removed as a sum over `Fin n`
through `succAbove`. -/
lemma sum_filter_ne_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (i₀ : Fin (n + 1))
    (J : Finset (Fin (n + 1))) (f : Fin (n + 1) → M) :
    ∑ j ∈ J.filter (fun j => j ≠ i₀), f j =
      ∑ k : Fin n, if i₀.succAbove k ∈ J then f (i₀.succAbove k) else 0 := by
  classical
  have h1 : ∑ j ∈ J.filter (fun j => j ≠ i₀), f j =
      ∑ j : Fin (n + 1), if j ∈ J ∧ j ≠ i₀ then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [Finset.mem_filter]
  rw [h1, Fin.sum_univ_succAbove _ i₀]
  simp [Fin.succAbove_ne]

end RepulsiveChaos
