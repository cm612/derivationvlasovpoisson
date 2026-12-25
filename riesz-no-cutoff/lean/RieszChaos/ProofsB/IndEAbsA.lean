module

public import RieszChaos.ProofsB.IndA2
public import RieszChaos.ProofsB.IndA3

@[expose] public section

/-!
# IND-E(a) helpers: abstract centred triple kernel (part 1)

For a bounded measurable `m₀ : X → X → X → ℝ` with `∫ m₀ x y z dμ(y) = 0` and
`∫ m₀ x y z dμ(z) = 0` for all `x, z` resp. `x, y`, put `q(y,z) = ∫ m₀(x,y,z) dμ(x)`.
Then `m = m₀ - q` is centred in each variable, `∫ m² ≤ ∫ m₀²` on `μ^{⊗3}`, and
`∫ |N⁻² Σ_{i,j,k distinct} m₀(z_i,z_j,z_k)| dμ^{⊗N} ≤ (2∫q²)^{1/2} + (6N⁻¹∫m₀²)^{1/2}`.
Boundedness of `m₀` is used only for integrability (Fubini); all bounds are in `L²`.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- The pair kernel `q(y,z) = ∫ m₀(x,y,z) dμ(x)`. -/
noncomputable def inde_q (μ : Measure X) (m₀ : X → X → X → ℝ) (y z : X) : ℝ :=
  ∫ x, m₀ x y z ∂μ

/-- A bounded measurable function is integrable for a probability measure. -/
lemma inde_int_bdd {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (g : Ω → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ ω, |g ω| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

lemma inde_meas_tri {N : ℕ} {g : X → X → X → ℝ}
    (hg : Measurable (fun p : X × X × X => g p.1 p.2.1 p.2.2)) (i j k : Fin N) :
    Measurable (fun W : Fin N → X => g (W i) (W j) (W k)) :=
  have h : Measurable (fun W : Fin N → X => ((W i), ((W j), (W k)))) :=
    (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
  hg.comp h

lemma inde_meas_pair {N : ℕ} {q : X → X → ℝ} (hq : Measurable (Function.uncurry q)) (j k : Fin N) :
    Measurable (fun W : Fin N → X => q (W j) (W k)) :=
  have h : Measurable (fun W : Fin N → X => ((W j), (W k))) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply k)
  hq.comp h

lemma inde_ite_meas {Ω : Type*} [MeasurableSpace Ω] (p : Prop) [Decidable p] {f : Ω → ℝ}
    (hf : Measurable f) :
    Measurable (fun ω => if p then f ω else 0) := by
  by_cases h : p <;> simp [h, hf]

lemma inde_q_meas (μ : Measure X) [IsProbabilityMeasure μ] (m₀ : X → X → X → ℝ)
    (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2)) :
    Measurable (Function.uncurry (inde_q μ m₀)) := by
  have hf : Measurable (fun t : (X × X) × X => m₀ t.2 t.1.1 t.1.2) :=
    hm.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst)))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma inde_q_bdd (μ : Measure X) [IsProbabilityMeasure μ] (m₀ : X → X → X → ℝ) (M : ℝ)
    (hM : ∀ x y z, |m₀ x y z| ≤ M) (y z : X) : |inde_q μ m₀ y z| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => m₀ x y z) (C := M)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x y z)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Centring of `q` in its first variable (Fubini in `(x,y)`). -/
lemma inde_F1 (μ : Measure X) [IsProbabilityMeasure μ] (m₀ : X → X → X → ℝ)
    (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2)) (M : ℝ)
    (hM : ∀ x y z, |m₀ x y z| ≤ M) (hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0) (z : X) :
    ∫ y, inde_q μ m₀ y z ∂μ = 0 := by
  have hint : Integrable (Function.uncurry fun x y => m₀ x y z) (μ.prod μ) :=
    inde_int_bdd _ _ (hm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      M (fun p => hM _ _ _)
  have hsw : ∫ x, ∫ y, m₀ x y z ∂μ ∂μ = ∫ y, ∫ x, m₀ x y z ∂μ ∂μ :=
    integral_integral_swap hint
  show ∫ y, ∫ x, m₀ x y z ∂μ ∂μ = 0
  rw [← hsw]
  simp [hc1]

/-- Centring of `q` in its second variable (Fubini in `(x,z)`). -/
lemma inde_F2 (μ : Measure X) [IsProbabilityMeasure μ] (m₀ : X → X → X → ℝ)
    (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2)) (M : ℝ)
    (hM : ∀ x y z, |m₀ x y z| ≤ M) (hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0) (y : X) :
    ∫ z, inde_q μ m₀ y z ∂μ = 0 := by
  have hint : Integrable (Function.uncurry fun x z => m₀ x y z) (μ.prod μ) :=
    inde_int_bdd _ _ (hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      M (fun p => hM _ _ _)
  have hsw : ∫ x, ∫ z, m₀ x y z ∂μ ∂μ = ∫ z, ∫ x, m₀ x y z ∂μ ∂μ :=
    integral_integral_swap hint
  show ∫ z, ∫ x, m₀ x y z ∂μ ∂μ = 0
  rw [← hsw]
  simp [hc2]

/-- Sum of `|t|` over a triple sum with `|t| ≤ c`. -/
lemma inde_abs_sum_le {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ (Fintype.card ι : ℝ) * c := by
  refine (Finset.abs_sum_le_sum_abs f univ).trans ?_
  calc ∑ i, |f i| ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card ι : ℝ) * c := by simp [mul_comm]

lemma inde_triple_bdd {N : ℕ} (t : Fin N → Fin N → Fin N → ℝ) (c : ℝ)
    (hc : ∀ i j k, |t i j k| ≤ c) :
    |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then t i j k else 0)| ≤ (N : ℝ) ^ 3 * |c| := by
  have h1 : ∀ i j k, |(if i ≠ j ∧ j ≠ k ∧ i ≠ k then t i j k else 0)| ≤ |c| := by
    intro i j k
    split_ifs
    · exact (hc i j k).trans (le_abs_self c)
    · simp
  have h2 : ∀ i j, |∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then t i j k else 0)| ≤ (N : ℝ) * |c| :=
    fun i j => by simpa using inde_abs_sum_le _ |c| (fun k => h1 i j k)
  have h3 : ∀ i, |∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then t i j k else 0)|
      ≤ (N : ℝ) * ((N : ℝ) * |c|) :=
    fun i => by simpa using inde_abs_sum_le _ ((N : ℝ) * |c|) (fun j => h2 i j)
  have h4 := inde_abs_sum_le _ ((N : ℝ) * ((N : ℝ) * |c|)) h3
  simp only [Fintype.card_fin] at h4
  nlinarith [h4]

/-- Counting: for `j ≠ k` there are `N - 2` indices `i` distinct from both. -/
lemma inde_count {N : ℕ} (hN : 2 ≤ N) (j k : Fin N) (hjk : j ≠ k) :
    ∑ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) = (N : ℝ) - 2 := by
  have h1 : ∀ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0)
      = if i ∈ ({j, k} : Finset (Fin N))ᶜ then 1 else 0 := by
    intro i
    simp [hjk]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_compl, Finset.card_pair hjk,
    Fintype.card_fin, Nat.cast_sub (by omega)]
  norm_num

/-- Reordering the distinct-triple sum of a pair function. -/
lemma inde_sum_swap {N : ℕ} (hN : 2 ≤ N) (g : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g j k else 0)
      = ((N : ℝ) - 2) * ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then g j k else 0) := by
  have step : ∀ j k : Fin N, ∑ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g j k else 0)
      = if j ≠ k then ((N : ℝ) - 2) * g j k else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp
    · have h1 : ∀ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g j k else 0)
          = (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) * g j k := by
        intro i
        split_ifs <;> simp
      simp only [h1]
      rw [← Finset.sum_mul, inde_count hN j k hjk, if_pos hjk]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => step j k]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- `L¹` norm is bounded by the `L²` norm on a probability space. -/
lemma inde_L1_le_sqrt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (G : Ω → ℝ) (hG : Measurable G) (hG2 : Integrable (fun ω => G ω ^ 2) ν) :
    ∫ ω, |G ω| ∂ν ≤ Real.sqrt (∫ ω, G ω ^ 2 ∂ν) := by
  have hGa : Measurable (fun ω => |G ω|) := continuous_abs.measurable.comp hG
  have hI : Integrable (fun ω => |G ω|) ν := by
    refine Integrable.mono' (g := fun ω => 1 + G ω ^ 2) ((integrable_const 1).add hG2)
      hGa.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith [sq_abs (G ω), abs_nonneg (G ω), sq_nonneg (|G ω| - 1)]
  set c := ∫ ω, |G ω| ∂ν with hc
  have hsq : 0 ≤ ∫ ω, (|G ω| - c) ^ 2 ∂ν := integral_nonneg fun ω => sq_nonneg _
  have e : ∫ ω, (|G ω| - c) ^ 2 ∂ν = ∫ ω, G ω ^ 2 ∂ν - c ^ 2 := by
    have h' : ∀ ω, (|G ω| - c) ^ 2 = G ω ^ 2 - (2 * c) * |G ω| + c ^ 2 := fun ω => by
      rw [sub_sq, sq_abs]; ring
    have i1 : Integrable (fun ω => G ω ^ 2 - (2 * c) * |G ω|) ν := hG2.sub (hI.const_mul _)
    simp_rw [h']
    rw [integral_add i1 (integrable_const _), integral_sub hG2 (hI.const_mul _),
      integral_const_mul, integral_const]
    simp [probReal_univ]
    ring
  have key : c ^ 2 ≤ ∫ ω, G ω ^ 2 ∂ν := by linarith
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt key)

lemma inde_sq_abs_le {x C : ℝ} (h : |x| ≤ C) : |x ^ 2| ≤ C ^ 2 := by
  rw [abs_pow]
  nlinarith [abs_nonneg x]

lemma inde_mul_abs_le {x y C D : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) : |x * y| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma inde_double_bdd {N : ℕ} (t : Fin N → Fin N → ℝ) (c : ℝ) (hc : ∀ j k, |t j k| ≤ c) :
    |∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then t j k else 0)| ≤ (N : ℝ) ^ 2 * |c| := by
  have h1 : ∀ j k, |(if j ≠ k then t j k else 0)| ≤ |c| := by
    intro j k
    split_ifs
    · exact (hc j k).trans (le_abs_self c)
    · simp
  have h2 : ∀ j, |∑ k : Fin N, (if j ≠ k then t j k else 0)| ≤ (N : ℝ) * |c| :=
    fun j => by simpa using inde_abs_sum_le _ |c| (fun k => h1 j k)
  have h3 := inde_abs_sum_le _ ((N : ℝ) * |c|) h2
  simp only [Fintype.card_fin] at h3
  nlinarith [h3]

lemma inde_meas_tri_sum {N : ℕ} {g : X → X → X → ℝ}
    (hg : Measurable (fun p : X × X × X => g p.1 p.2.1 p.2.2)) :
    Measurable (fun W : Fin N → X => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (W i) (W j) (W k) else 0)) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => inde_ite_meas _ (inde_meas_tri hg i j k)

lemma inde_meas_pair_sum {N : ℕ} {q : X → X → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (fun W : Fin N → X => ∑ j : Fin N, ∑ k : Fin N,
      (if j ≠ k then q (W j) (W k) else 0)) :=
  Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ =>
    inde_ite_meas _ (inde_meas_pair hq j k)

/-- The distinct-triple sum of `m` (scaled by `N⁻²`). -/
noncomputable def indeA (m : X → X → X → ℝ) (N : ℕ) (W : Fin N → X) : ℝ :=
  ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0)

/-- The off-diagonal pair sum of `q` scaled by `N⁻²` (the pairs `(j,k)` repeat `N - 2` times). -/
noncomputable def indeB (q : X → X → ℝ) (N : ℕ) (W : Fin N → X) : ℝ :=
  ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (W j) (W k) else 0)

/-- The normalised off-diagonal pair sum of `q` (the IND-A2 quantity). -/
noncomputable def indeT (q : X → X → ℝ) (N : ℕ) (W : Fin N → X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then q (W j) (W k) else 0)

lemma inde_meas_indeA {N : ℕ} {g : X → X → X → ℝ}
    (hg : Measurable (fun p : X × X × X => g p.1 p.2.1 p.2.2)) : Measurable (indeA g N) := by
  unfold indeA
  exact (inde_meas_tri_sum (N := N) hg).const_mul _

lemma inde_meas_indeB {N : ℕ} {q : X → X → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (indeB q N) := by
  unfold indeB
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => ?_
  exact inde_ite_meas _ (inde_meas_pair hq j k)

lemma inde_meas_indeT {N : ℕ} {q : X → X → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (indeT q N) := by
  unfold indeT
  exact (inde_meas_pair_sum (N := N) hq).const_mul _


end RieszChaos.ProofsB
