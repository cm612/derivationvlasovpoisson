module
public import RepulsiveChaos.Likelihood.Outer.RowTests
public import RepulsiveChaos.Infra.Product

/-! A06: bounded two-mark kernels, tested on all ordered distinct pairs
by the disjoint-tuple estimate. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped ENNReal

theorem outer_pair_total_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) {b m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hHbd : ∀ z z', H z z' ∈ Icc 0 b)
    (hmean : ∀ z, ∫ a, H z a ∂μ ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ J : ℝ, 0 ≤ J →
        (∀ i, (∑ j ∈ Finset.univ.erase i, H (Z i) (Z j)) +
          (∑ j ∈ Finset.univ.erase i, H (Z j) (Z i)) ≤ J) →
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j)) ≤
          2*Real.exp 1*((N:ℝ)^2*m)+4*(n:ℝ)*J := by
  classical
  let P := Measure.pi (fun _ : Fin N => μ)
  let S : Fin N × Fin N → Finset (Fin N) := fun p => {p.1,p.2}
  let T : Fin N × Fin N → (Fin N → α) → ℝ := fun p Z =>
    if p.1=p.2 then 0 else H (Z p.1) (Z p.2)
  have hS (p : Fin N × Fin N) : (S p).card ≤ 2 := by
    by_cases he : p.1=p.2
    · simp [S,he]
    · simp [S,he]
  have hTm (p : Fin N × Fin N) : Measurable (T p) := by
    by_cases he : p.1=p.2
    · simp [T,he]
    · simp only [T,if_neg he]
      exact hH.comp (show Measurable (fun Z : Fin N → α => (Z p.1,Z p.2)) from
        (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))
  have hT0 (p : Fin N × Fin N) (Z : Fin N → α) : 0 ≤ T p Z := by
    by_cases he : p.1=p.2 <;> simp [T,he,(hHbd _ _).1]
  have hTb (p : Fin N × Fin N) (Z : Fin N → α) : ‖T p Z‖ ≤ b := by
    rw [Real.norm_of_nonneg (hT0 p Z)]
    by_cases he : p.1=p.2 <;> simp [T,he,hb,(hHbd _ _).2]
  have hint (p : Fin N × Fin N) : Integrable (T p) P :=
    Integrable.of_bound (hTm p).aestronglyMeasurable b (ae_of_all _ (hTb p))
  have hdep (p : Fin N × Fin N) (Z Z' : Fin N → α)
      (h : ∀ i ∈ S p, Z i = Z' i) : T p Z = T p Z' := by
    have h1 := h p.1 (by simp [S])
    have h2 := h p.2 (by simp [S])
    simp [T,h1,h2]
  have hInt (p : Fin N × Fin N) : (∫ Z, T p Z ∂P) ≤ m := by
    by_cases he : p.1=p.2
    · simp [T,he,hm]
    · simp only [T,if_neg he]
      rw [integral_pi_pair μ he H hH b (fun x y => by
        rw [abs_of_nonneg (hHbd x y).1]; exact (hHbd x y).2)]
      have hi : Integrable (fun z => ∫ a, H z a ∂μ) μ := by
        have hc := (StronglyMeasurable.integral_prod_right' (ν:=μ) (f:=Function.uncurry H) hH.stronglyMeasurable).measurable
        refine Integrable.of_bound hc.aestronglyMeasurable b (ae_of_all _ fun z => ?_)
        simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a =>
          show ‖H z a‖ ≤ b by rw [Real.norm_of_nonneg (hHbd z a).1]; exact (hHbd z a).2))
      simpa using (integral_mono hi (integrable_const m) hmean)
  have hExp : (∑ p : Fin N × Fin N, ∫ Z, T p Z ∂P) ≤ (N:ℝ)^2*m := by
    calc
      _ ≤ ∑ _p : Fin N × Fin N, m := Finset.sum_le_sum fun p _ => hInt p
      _ = _ := by simp [pow_two]
  obtain ⟨G,hG,hGprob,hGt⟩ := disjoint_tuple_test μ (d:=2) (by norm_num) hn S hS T hTm hT0 hint hdep
  refine ⟨G,hG,hGprob,?_⟩
  intro Z hZ J hJ hrows
  have hfrow (i : Fin N) : (∑ j : Fin N, T (i,j) Z) = ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) := by
    rw [← show Finset.univ.filter (fun j : Fin N => i ≠ j) = Finset.univ.erase i by ext j; simp [eq_comm],
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he : i=j <;> simp [T,he]
  have hfcol (i : Fin N) : (∑ j : Fin N, T (j,i) Z) = ∑ j ∈ Finset.univ.erase i, H (Z j) (Z i) := by
    rw [← show Finset.univ.filter (fun j : Fin N => j ≠ i) = Finset.univ.erase i by ext j; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases he : j=i <;> simp [T,he]
  have hrow (i : Fin N) :
      (∑ p ∈ Finset.univ.filter (fun p => i ∈ S p), (1:ℝ)*T p Z) ≤ J := by
    have he : (∑ p ∈ Finset.univ.filter (fun p => i ∈ S p), (1:ℝ)*T p Z) =
        ∑ p : Fin N × Fin N, ((if p.1=i then T p Z else 0) + (if p.2=i then T p Z else 0)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h1 : p.1=i
      · have hi : i ∈ S p := by simp [S,h1]
        by_cases h2 : p.2=i
        · have he : p.1=p.2 := h1.trans h2.symm
          simp [hi,h1,h2,T,he]
        · simp [hi,h1,h2]
      · by_cases h2 : p.2=i
        · have hi : i ∈ S p := by simp [S,h2]
          simp [hi,h1,h2]
        · have hi : i ∉ S p := by simp [S,Ne.symm h1,Ne.symm h2]
          simp [hi,h1,h2]
    rw [he,Finset.sum_add_distrib]
    have h1 : (∑ p : Fin N × Fin N, if p.1=i then T p Z else 0) =
        ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) := by
      rw [Fintype.sum_prod_type]
      have he : (∑ a : Fin N, ∑ b : Fin N, if a=i then T (a,b) Z else 0) =
          ∑ a : Fin N, if a=i then ∑ b : Fin N, T (a,b) Z else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases h : a=i <;> simp [h]
      rw [he,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),hfrow i]
    have h2 : (∑ p : Fin N × Fin N, if p.2=i then T p Z else 0) =
        ∑ j ∈ Finset.univ.erase i, H (Z j) (Z i) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
      exact hfcol i
    rw [h1,h2]
    exact hrows i
  have h := hGt Z hZ (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) J hJ hrow
  have he : (∑ p : Fin N × Fin N, (1:ℝ)*T p Z) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) := by
    simp only [one_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i hi
    exact hfrow i
  rw [he] at h
  calc
    _ ≤ _ := h
    _ ≤ 2*Real.exp 1*((N:ℝ)^2*m)+4*(n:ℝ)*J := by
      change (∑ p : Fin N × Fin N, ∫ Z, T p Z ∂(Measure.pi fun _ : Fin N => μ)) ≤ (N:ℝ)^2*m at hExp
      have hh := mul_le_mul_of_nonneg_left hExp (show 0 ≤ 2*Real.exp 1 by positivity)
      exact add_le_add hh (by ring_nf; norm_num)

end RepulsiveChaos
