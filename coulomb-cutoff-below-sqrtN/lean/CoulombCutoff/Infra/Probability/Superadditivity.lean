module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Superadditivity of relative entropy over disjoint blocks

Realises "`ent(F_N | f^{⊗N}) ≥ ∑_blocks ent(k-marginal | f^{⊗k})`" (rev4 §2, deduction of `eq:tv`
from `eq:log`; R4.2.x, E9; node A.I6.9). For a probability law `P` on `Fin N → α` and a product
reference `ν^{⊗N}`, the entropies of the marginals on pairwise disjoint blocks of `k` labels add up
to at most the entropy of `P`; for exchangeable `P` this gives `n · ent(k-marginal) ≤ ent(P)` for
`n k ≤ N`. Differs from the paper: blocks are an arbitrary family of injective
`e : Fin n × Fin k → Fin N`; exchangeability is invariance under all permutations.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

/-- The marginal of a product measure on the coordinates `g j` (`g` injective) is the product measure
on the smaller index type. -/
theorem pi_map_comp_injective {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {M N : Type*} [Fintype M] [Fintype N]
    (g : M → N) (hg : Function.Injective g) :
    (Measure.pi (fun _ : N => ν)).map (fun (x : N → α) (j : M) => x (g j)) =
      Measure.pi (fun _ : M => ν) := by
  symm
  apply Measure.pi_eq
  intro s hs
  have hmeas : Measurable (fun (x : N → α) (j : M) => x (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have : (fun (x : N → α) (j : M) => x (g j)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (Function.extend g s (fun _ => Set.univ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : ∃ j, g j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hg.extend_apply]; exact h j
      · rw [Function.extend_apply' _ _ _ hi]; trivial
    · intro h j
      have := h (g j)
      rwa [hg.extend_apply] at this
  rw [this, Measure.pi_pi]
  have h1 : ∀ i, ν (Function.extend g s (fun _ => Set.univ) i) =
      Function.extend g (fun j => ν (s j)) 1 i := by
    intro i
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hg.extend_apply, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
      simp
  simp_rw [h1]
  exact Finset.prod_extend_one_of_injective (fun j => ν (s j)) hg (fun _ => Finset.mem_univ _)


/-- Blocks of coordinates indexed by `e (b, ·)` (`e` injective) are independent under the product
measure, so the integral of a product of block functions factorises. -/
theorem lintegral_prod_blocks {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (h : Fin n → (Fin k → α) → ℝ≥0∞) (hm : ∀ b, Measurable (h b)) :
    ∫⁻ x, ∏ b, h b (fun i => x (e (b, i))) ∂(Measure.pi (fun _ : Fin N => ν)) =
      ∏ b, ∫⁻ y, h b y ∂(Measure.pi (fun _ : Fin k => ν)) := by
  classical
  set μ := Measure.pi (fun _ : Fin N => ν) with hμ
  have hind : iIndepFun (fun (i : Fin N) (x : Fin N → α) => x i) μ :=
    iIndepFun_pi (X := fun _ => (id : α → α)) (fun _ => aemeasurable_id)
  have hblk : ∀ b, μ.map (fun x (i : Fin k) => x (e (b, i))) = Measure.pi (fun _ : Fin k => ν) :=
    fun b => pi_map_comp_injective ν (fun i => e (b, i)) (fun i j hij => by
      have := he hij; simpa using this)
  have hblkm : ∀ b, Measurable (fun (x : Fin N → α) (i : Fin k) => x (e (b, i))) :=
    fun b => Measurable.of_eval (fun i => measurable_pi_apply _)
  have key : ∀ s : Finset (Fin n), ∫⁻ x, ∏ b ∈ s, h b (fun i => x (e (b, i))) ∂μ =
      ∏ b ∈ s, ∫⁻ y, h b y ∂(Measure.pi (fun _ : Fin k => ν)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ← ih]
      simp_rw [Finset.prod_insert hj]
      have hmj : Measurable (fun x : Fin N → α => h j (fun i => x (e (j, i)))) :=
        (hm j).comp (hblkm j)
      have hms : Measurable (fun x : Fin N → α => ∏ b ∈ s, h b (fun i => x (e (b, i)))) :=
        Finset.measurable_prod _ (fun b _ => (hm b).comp (hblkm b))
      have hI : IndepFun (fun x : Fin N → α => h j (fun i => x (e (j, i))))
          (fun x : Fin N → α => ∏ b ∈ s, h b (fun i => x (e (b, i)))) μ := by
        set S : Finset (Fin N) := Finset.univ.image (fun i : Fin k => e (j, i)) with hS
        set T : Finset (Fin N) := (s ×ˢ (Finset.univ : Finset (Fin k))).image e with hT
        have hST : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro a ha ha'
          simp only [hS, hT, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product] at ha ha'
          obtain ⟨i, rfl⟩ := ha
          obtain ⟨⟨b, i'⟩, ⟨hb, _⟩, hbe⟩ := ha'
          have := he hbe
          simp only [Prod.mk.injEq] at this
          exact hj (this.1 ▸ hb)
        have hI0 := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
        have hmemS : ∀ i : Fin k, e (j, i) ∈ S := fun i => by simp [hS]
        have hmemT : ∀ b ∈ s, ∀ i : Fin k, e (b, i) ∈ T := fun b hb i => by
          simp only [hT, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
          exact ⟨(b, i), hb, rfl⟩
        let φ : (S → α) → ℝ≥0∞ := fun y => h j (fun i => y ⟨e (j, i), hmemS i⟩)
        let ψ : (T → α) → ℝ≥0∞ := fun y =>
          ∏ b ∈ s.attach, h b (fun i => y ⟨e (b, i), hmemT b b.2 i⟩)
        have hφ : Measurable φ := (hm j).comp (Measurable.of_eval fun i => measurable_pi_apply _)
        have hψ : Measurable ψ := Finset.measurable_prod _ (fun b _ =>
          (hm b).comp (Measurable.of_eval fun i => measurable_pi_apply _))
        have := hI0.comp hφ hψ
        have e2 : (fun x : Fin N → α => ∏ b ∈ s, h b (fun i => x (e (b, i)))) =
            ψ ∘ fun (a : Fin N → α) (i : T) => a i := by
          funext x
          simp only [Function.comp_apply, ψ]
          exact (Finset.prod_attach s (fun b => h b (fun i => x (e (b, i))))).symm
        have e1 : (fun x : Fin N → α => h j (fun i => x (e (j, i)))) =
            φ ∘ fun (a : Fin N → α) (i : S) => a i := rfl
        rw [e1, e2]
        exact this
      refine (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hmj.aemeasurable
        hms.aemeasurable hI).trans ?_
      rw [← hblk j, lintegral_map (hm j) (hblkm j), mul_comm]
  simpa using key Finset.univ


/-- Core of A.I6.9 in terms of log-likelihood integrals: with `P ≪ ν^{⊗N}` and `llr` integrable,
the sum of the block `llr`-integrals is at most the total one (Gibbs inequality against the product
of the block marginal densities). -/
theorem sum_integral_llr_marginal_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (P : Measure (Fin N → α)) [IsProbabilityMeasure P]
    (hac : P ≪ Measure.pi (fun _ : Fin N => ν))
    (hint : Integrable (llr P (Measure.pi (fun _ : Fin N => ν))) P) :
    ∑ b : Fin n, ∫ y, llr (P.map (fun Z (i : Fin k) => Z (e (b, i))))
        (Measure.pi (fun _ : Fin k => ν)) y ∂(P.map (fun Z (i : Fin k) => Z (e (b, i)))) ≤
      ∫ x, llr P (Measure.pi (fun _ : Fin N => ν)) x ∂P := by
  classical
  set μ := Measure.pi (fun _ : Fin N => ν) with hμ
  set π := Measure.pi (fun _ : Fin k => ν) with hπ
  let blk : Fin n → (Fin N → α) → (Fin k → α) := fun b Z i => Z (e (b, i))
  have hblkm : ∀ b, Measurable (blk b) := fun b => Measurable.of_eval (fun i => measurable_pi_apply _)
  have hblk : ∀ b, μ.map (blk b) = π :=
    fun b => pi_map_comp_injective ν (fun i => e (b, i)) (fun i j hij => by
      have := he hij; simpa using this)
  have hPb : ∀ b, P.map (blk b) ≪ π := fun b => by
    rw [← hblk b]; exact hac.map (hblkm b)
  have hPbint : ∀ b, Integrable (llr (P.map (blk b)) π) (P.map (blk b)) := fun b => by
    have := integrable_llr_map hac (hblkm b) hint
    rwa [hblk b] at this
  let f : Fin n → (Fin k → α) → ℝ≥0∞ := fun b => (P.map (blk b)).rnDeriv π
  let G : (Fin N → α) → ℝ≥0∞ := fun x => ∏ b, f b (blk b x)
  have hfm : ∀ b, Measurable (f b) := fun b => Measure.measurable_rnDeriv _ _
  have hGm : Measurable G := Finset.measurable_prod _ (fun b _ => (hfm b).comp (hblkm b))
  have hQ1 : ∫⁻ x, G x ∂μ = 1 := by
    have := lintegral_prod_blocks ν e he f hfm
    simp only [G]
    rw [this]
    refine Finset.prod_eq_one (fun b _ => ?_)
    have h1 : ∫⁻ y, f b y ∂π = (π.withDensity (f b)) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, Measure.withDensity_rnDeriv_eq _ _ (hPb b)]
    simp
  set Q := μ.withDensity G with hQdef
  have hQprob : IsProbabilityMeasure Q := ⟨by
    rw [hQdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hQ1]⟩
  have hGae : ∀ᵐ x ∂P, 0 < G x ∧ G x < ∞ := by
    have : ∀ b, ∀ᵐ x ∂P, 0 < f b (blk b x) ∧ f b (blk b x) < ∞ := fun b => by
      have h1 : ∀ᵐ y ∂(P.map (blk b)), 0 < f b y ∧ f b y < ∞ := by
        filter_upwards [Measure.rnDeriv_pos (hPb b),
          (hPb b).ae_le (Measure.rnDeriv_lt_top (P.map (blk b)) π)] with y h1 h2 using ⟨h1, h2⟩
      exact ae_of_ae_map (hblkm b).aemeasurable h1
    rw [← ae_all_iff] at this
    filter_upwards [this] with x hx
    refine ⟨?_, ?_⟩
    · exact (CanonicallyOrderedAdd.prod_pos).2 (fun b _ => (hx b).1)
    · exact ENNReal.prod_lt_top (fun b _ => (hx b).2)
  have hFae : ∀ᵐ x ∂P, 0 < P.rnDeriv μ x ∧ P.rnDeriv μ x < ∞ := by
    filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_lt_top P μ)] with y h1 h2
      using ⟨h1, h2⟩
  have hPQ : P ≪ Q := by
    intro A hQA
    have hAm : MeasurableSet (toMeasurable Q A) := measurableSet_toMeasurable _ _
    have h0 : Q (toMeasurable Q A) = 0 := by rwa [measure_toMeasurable]
    rw [hQdef, withDensity_apply _ hAm, lintegral_eq_zero_iff hGm] at h0
    have h1 : ∀ᵐ x ∂μ, x ∈ toMeasurable Q A → G x = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hAm] at h0
      exact h0
    have h2 := hac.ae_le h1
    have : ∀ᵐ x ∂P, x ∉ toMeasurable Q A := by
      filter_upwards [h2, hGae] with x hx1 hx2 hx3
      exact absurd (hx1 hx3) hx2.1.ne'
    have h3 : P (toMeasurable Q A) = 0 := by
      rw [ae_iff] at this
      simpa using this
    exact measure_mono_null (subset_toMeasurable Q A) h3
  have hrel : ∀ᵐ x ∂P, P.rnDeriv μ x = P.rnDeriv Q x * G x := by
    have h1 := Measure.rnDeriv_mul_rnDeriv (κ := μ) hPQ
    have h2 : Q.rnDeriv μ =ᵐ[μ] G := Measure.rnDeriv_withDensity μ hGm
    have h3 : ∀ᵐ x ∂μ, P.rnDeriv Q x * Q.rnDeriv μ x = P.rnDeriv μ x := h1
    filter_upwards [hac.ae_le h2, hac.ae_le h3] with x hx2 hx3
    rw [← hx3, hx2]
  have hlogG : ∀ᵐ x ∂P, Real.log (G x).toReal =
      ∑ b, llr (P.map (blk b)) π (blk b x) := by
    have : ∀ b, ∀ᵐ x ∂P, 0 < f b (blk b x) ∧ f b (blk b x) < ∞ := fun b => by
      have h1 : ∀ᵐ y ∂(P.map (blk b)), 0 < f b y ∧ f b y < ∞ := by
        filter_upwards [Measure.rnDeriv_pos (hPb b),
          (hPb b).ae_le (Measure.rnDeriv_lt_top (P.map (blk b)) π)] with y h1 h2 using ⟨h1, h2⟩
      exact ae_of_ae_map (hblkm b).aemeasurable h1
    rw [← ae_all_iff] at this
    filter_upwards [this] with x hx
    simp only [G, llr_def]
    rw [ENNReal.toReal_prod, Real.log_prod]
    intro b _
    exact (ENNReal.toReal_pos (hx b).1.ne' (hx b).2.ne).ne'
  have hllr : ∀ᵐ x ∂P, llr P Q x = llr P μ x - ∑ b, llr (P.map (blk b)) π (blk b x) := by
    filter_upwards [hrel, hGae, hFae, hlogG] with x h1 h2 h3 h4
    rw [← h4]
    simp only [llr_def]
    have hD : P.rnDeriv Q x ≠ ∞ := by
      intro hD
      rw [hD, ENNReal.top_mul h2.1.ne'] at h1
      exact h3.2.ne h1
    have hD0 : P.rnDeriv Q x ≠ 0 := by
      intro hD
      rw [hD, zero_mul] at h1
      exact h3.1.ne' h1
    rw [h1, ENNReal.toReal_mul, Real.log_mul]
    · ring
    · exact (ENNReal.toReal_pos hD0 hD).ne'
    · exact (ENNReal.toReal_pos h2.1.ne' h2.2.ne).ne'
  have hint_b : ∀ b, Integrable (fun x => llr (P.map (blk b)) π (blk b x)) P := fun b =>
    (integrable_map_measure (measurable_llr _ _).aestronglyMeasurable
      (hblkm b).aemeasurable).1 (hPbint b)
  have hsum : Integrable (fun x => ∑ b, llr (P.map (blk b)) π (blk b x)) P :=
    integrable_finsetSum Finset.univ (fun b _ => hint_b b)
  have hintQ : Integrable (llr P Q) P := by
    refine (hint.sub hsum).congr ?_
    filter_upwards [hllr] with x hx using hx.symm
  have hgibbs := integral_llr_add_sub_measure_univ_nonneg hPQ hintQ
  rw [integral_congr_ae hllr, integral_sub hint hsum,
    integral_finsetSum _ (fun b _ => hint_b b)] at hgibbs
  have hmap : ∀ b, ∫ x, llr (P.map (blk b)) π (blk b x) ∂P =
      ∫ y, llr (P.map (blk b)) π y ∂(P.map (blk b)) := fun b =>
    (integral_map (hblkm b).aemeasurable (measurable_llr _ _).aestronglyMeasurable).symm
  simp only [hmap] at hgibbs
  simp [Measure.real] at hgibbs
  linarith


/-- Block superadditivity (A.I6.9): for `e : Fin n × Fin k → Fin N` injective,
`∑_b KL(P∘(Z ↦ (Z (e b i))_i) ‖ ν^{⊗k}) ≤ KL(P ‖ ν^{⊗N})`. -/
theorem klDiv_marginal_blocks_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (e : Fin n × Fin k → Fin N) (he : Function.Injective e)
    (P : Measure (Fin N → α)) [IsProbabilityMeasure P] :
    ∑ b : Fin n, klDiv (P.map (fun Z (i : Fin k) => Z (e (b, i))))
        (Measure.pi (fun _ : Fin k => ν)) ≤ klDiv P (Measure.pi (fun _ : Fin N => ν)) := by
  classical
  by_cases hac : P ≪ Measure.pi (fun _ : Fin N => ν)
  swap
  · rw [klDiv_of_not_ac hac]; exact le_top
  by_cases hint : Integrable (llr P (Measure.pi (fun _ : Fin N => ν))) P
  swap
  · rw [klDiv_of_not_integrable hint]; exact le_top
  have hblkm : ∀ b : Fin n, Measurable (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))) :=
    fun b => Measurable.of_eval (fun i => measurable_pi_apply _)
  have hblk : ∀ b : Fin n, (Measure.pi (fun _ : Fin N => ν)).map
      (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))) = Measure.pi (fun _ : Fin k => ν) :=
    fun b => pi_map_comp_injective ν (fun i => e (b, i)) (fun i j hij => by
      have := he hij; simpa using this)
  have hPb : ∀ b : Fin n, P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))) ≪
      Measure.pi (fun _ : Fin k => ν) := fun b => by
    rw [← hblk b]; exact hac.map (hblkm b)
  have hPbint : ∀ b : Fin n, Integrable (llr (P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))))
      (Measure.pi (fun _ : Fin k => ν))) (P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i)))) :=
    fun b => by
      have := integrable_llr_map hac (hblkm b) hint
      rwa [hblk b] at this
  have hsum := sum_integral_llr_marginal_le ν e he P hac hint
  have hnn : ∀ b : Fin n, 0 ≤ ∫ y, llr (P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))))
        (Measure.pi (fun _ : Fin k => ν)) y ∂(P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i)))) := by
    intro b
    have := integral_llr_add_sub_measure_univ_nonneg (hPb b) (hPbint b)
    simpa [Measure.real] using this
  rw [klDiv_of_ac_of_integrable hac hint]
  simp_rw [fun b => klDiv_of_ac_of_integrable (hPb b) (hPbint b)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => by simpa using hnn b)]
  exact ENNReal.ofReal_le_ofReal hsum


/-- Exchangeable case (A.I6.9): if `P` is invariant under permutations of labels and `n k ≤ N`,
then `n · KL(first-`k` marginal ‖ ν^{⊗k}) ≤ KL(P ‖ ν^{⊗N})`. -/
theorem klDiv_marginal_mul_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {N n k : ℕ} (hnk : n * k ≤ N) (P : Measure (Fin N → α))
    [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P) (hkN : k ≤ N) :
    (n : ℝ≥0∞) * klDiv (P.map (fun Z (i : Fin k) => Z (Fin.castLE hkN i)))
        (Measure.pi (fun _ : Fin k => ν)) ≤ klDiv P (Measure.pi (fun _ : Fin N => ν)) := by
  classical
  let e : Fin n × Fin k → Fin N := fun p => ⟨p.1.val * k + p.2.val, by
    have h1 : p.1.val * k + p.2.val < (p.1.val + 1) * k := by
      have := p.2.isLt; nlinarith
    have h2 : (p.1.val + 1) * k ≤ n * k := Nat.mul_le_mul_right _ p.1.isLt
    omega⟩
  have he : Function.Injective e := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h' : b.val * k + i.val = b'.val * k + i'.val := by simpa [e] using h
    have hk : 0 < k := by have := i.isLt; omega
    have h1 : (b.val * k + i.val) / k = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i.isLt]; simp
    have h2 : (b'.val * k + i'.val) / k = b'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt i'.isLt]; simp
    have h3 : (b.val * k + i.val) % k = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt
    have h4 : (b'.val * k + i'.val) % k = i'.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i'.isLt
    have hb : b.val = b'.val := by rw [← h1, ← h2, h']
    have hi : i.val = i'.val := by rw [← h3, ← h4, h']
    rw [Fin.ext hb, Fin.ext hi]
  have hblocks := klDiv_marginal_blocks_le ν e he P
  have hsame : ∀ b : Fin n, P.map (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))) =
      P.map (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE hkN i)) := by
    intro b
    -- a permutation sending `castLE i` to `e (b, i)`
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin k, σ (Fin.castLE hkN i) = e (b, i) := by
      let f : Fin N → Fin N := fun j => if h : j.val < k then e (b, ⟨j.val, h⟩) else j
      have hinj : Set.InjOn f ↑(Finset.univ.filter (fun j : Fin N => j.val < k)) := by
        intro j hj j' hj' hjj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
        simp only [f, hj, hj', dite_true] at hjj
        have := he hjj
        simp only [Prod.mk.injEq, true_and] at this
        exact Fin.ext (by simpa using congrArg Fin.val this)
      obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin N) (β := Fin N)
        (t := Finset.univ) (by simp) (s := Finset.univ.filter (fun j : Fin N => j.val < k))
        (f := f) (by intro x _; simp) hinj
      refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), fun i => ?_⟩
      have := hg (Fin.castLE hkN i) (by simp)
      simpa [f] using this
    have hm1 : Measurable (fun (Z : Fin N → α) (i : Fin N) => Z (σ i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply _)
    have hm2 : Measurable (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE hkN i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply _)
    have : (fun (Z : Fin N → α) (i : Fin k) => Z (e (b, i))) =
        (fun (Z : Fin N → α) (i : Fin k) => Z (Fin.castLE hkN i)) ∘
          (fun (Z : Fin N → α) (i : Fin N) => Z (σ i)) := by
      funext Z i; simp [hσ]
    rw [this, ← Measure.map_map hm2 hm1, hP σ]
  simp_rw [hsame] at hblocks
  simpa using hblocks

end CoulombCutoff
