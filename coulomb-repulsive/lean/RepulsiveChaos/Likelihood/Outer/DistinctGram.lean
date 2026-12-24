module
public import RepulsiveChaos.Likelihood.Outer.RowTests

/-! A07: the Gram kernel for the conditional signed test. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

noncomputable def outerGram (μ : Measure Phase) (g : Phase → Phase → Pos) (N : ℕ)
    (x y : Phase) : ℝ :=
  (N:ℝ)*∫ z, ‖g x z‖*‖g y z‖ ∂μ

theorem outer_gram_bounds (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : Phase → Phase → Pos) (N : ℕ) (hg : Measurable (Function.uncurry g))
    {b m : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hcap : ∀ x z, ‖g x z‖ ≤ b)
    (hrow : ∀ x, ∫ z, ‖g x z‖ ∂μ ≤ m)
    (hcol : ∀ z, ∫ x, ‖g x z‖ ∂μ ≤ m) :
    let H := outerGram μ g N
    Measurable (Function.uncurry H) ∧ (∀ x y, H x y ∈ Icc 0 ((N:ℝ)*b*m)) ∧
      (∀ x, ∫ y, H x y ∂μ ≤ (N:ℝ)*m^2) := by
  dsimp only
  have hr (x : Phase) : Measurable (fun z => ‖g x z‖) :=
    (hg.comp (measurable_const.prodMk measurable_id)).norm
  have hri (x : Phase) : Integrable (fun z => ‖g x z‖) μ :=
    Integrable.of_bound (hr x).aestronglyMeasurable b (ae_of_all _ fun z => by simpa using hcap x z)
  have hprod (x y : Phase) : Integrable (fun z => ‖g x z‖*‖g y z‖) μ :=
    Integrable.of_bound ((hr x).mul (hr y)).aestronglyMeasurable (b*b)
      (ae_of_all _ fun z => by rw [norm_mul]; simpa using mul_le_mul (hcap x z) (hcap y z) (norm_nonneg _) hb)
  have hgm : Measurable (fun p : (Phase × Phase) × Phase => ‖g p.1.1 p.2‖*‖g p.1.2 p.2‖) := by
    exact (hg.comp (show Measurable (fun p : (Phase × Phase) × Phase => (p.1.1,p.2)) from
      (measurable_fst.comp measurable_fst).prodMk measurable_snd)).norm.mul
      (hg.comp (show Measurable (fun p : (Phase × Phase) × Phase => (p.1.2,p.2)) from
      (measurable_snd.comp measurable_fst).prodMk measurable_snd)).norm
  refine ⟨?_,?_,?_⟩
  · have h := (StronglyMeasurable.integral_prod_right' (ν:=μ)
      hgm.stronglyMeasurable).measurable
    exact h.const_mul (N:ℝ)
  · intro x y
    unfold outerGram
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => by positivity),?_⟩
    calc
      _ ≤ (N:ℝ)*(∫ z, b*‖g y z‖ ∂μ) := mul_le_mul_of_nonneg_left
        (integral_mono (hprod x y) ((hri y).const_mul b)
          (fun z => mul_le_mul_of_nonneg_right (hcap x z) (norm_nonneg _))) (Nat.cast_nonneg _)
      _ ≤ (N:ℝ)*b*m := by
        rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrow y) hb) (Nat.cast_nonneg _)).trans_eq (by ring)
  · intro x
    unfold outerGram
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hm2 : Measurable (fun p : Phase × Phase => ‖g x p.2‖*‖g p.1 p.2‖) :=
      ((hr x).comp measurable_snd).mul hg.norm
    have hint : Integrable (fun p : Phase × Phase => ‖g x p.2‖*‖g p.1 p.2‖) (μ.prod μ) :=
      Integrable.of_bound hm2.aestronglyMeasurable (b*b) (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (hcap x p.2) (hcap p.1 p.2) (norm_nonneg _) hb)
    rw [integral_integral_swap hint]
    calc
      _ = ∫ z, ‖g x z‖*(∫ y, ‖g y z‖ ∂μ) ∂μ := by simp_rw [integral_const_mul]
      _ ≤ ∫ z, ‖g x z‖*m ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
          ((hri x).mul_const m) (ae_of_all _ fun z => mul_le_mul_of_nonneg_left (hcol z) (norm_nonneg _))
      _ ≤ m^2 := by rw [integral_mul_const,pow_two]; exact mul_le_mul_of_nonneg_right (hrow x) hm

/-- Conditional fibre variable, after choosing the centres and their force discrepancies. -/
noncomputable def outerXi {ι : Type*} (I : Finset ι) (X : ι → Phase)
    (g : Phase → Phase → Pos) (d : ι → Pos) (z : Phase) : ℝ :=
  ∑ i ∈ I, inner ℝ (g (X i) z) (d i)

theorem outer_xi_bounds {ι : Type*} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (I : Finset ι) (X : ι → Phase) (g : Phase → Phase → Pos) (d : ι → Pos)
    (hg : Measurable (Function.uncurry g)) {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hcap : ∀ x z, ‖g x z‖ ≤ b)
    (hzero : ∀ x, ∫ z, g x z ∂μ = 0)
    (hd : ∀ i ∈ I, ‖d i‖ ≤ D) :
    Measurable (outerXi I X g d) ∧
    Integrable (outerXi I X g d) μ ∧ (∫ z, outerXi I X g d z ∂μ) = 0 ∧
    (∀ z, |outerXi I X g d z| ≤ D*(∑ i ∈ I, ‖g (X i) z‖)) := by
  have hi (i : ι) : Integrable (fun z => g (X i) z) μ :=
    Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable b
      (ae_of_all _ (hcap (X i)))
  have hh (i : ι) : Integrable (fun z => inner ℝ (g (X i) z) (d i)) μ :=
    (hi i).inner_const _
  refine ⟨?_,integrable_finsetSum _ (fun i _ => hh i),?_,?_⟩
  · exact Finset.measurable_sum _ fun i _ => ((hg.comp (measurable_const.prodMk measurable_id))).inner measurable_const
  · unfold outerXi
    rw [integral_finsetSum _ (fun i _ => hh i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [show (fun z => inner ℝ (g (X i) z) (d i)) = fun z => inner ℝ (d i) (g (X i) z) from funext fun z => real_inner_comm _ _, integral_inner (hi i),hzero]; simp
  · intro z
    unfold outerXi
    calc
      _ ≤ ∑ i ∈ I, |inner ℝ (g (X i) z) (d i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ I, D*‖g (X i) z‖ :=
        Finset.sum_le_sum fun i hi => (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hd i hi) (norm_nonneg _)).trans_eq (mul_comm _ _))
      _ = _ := by rw [Finset.mul_sum]

/-- Variance sum on a fixed colour fibre, when the fresh marks have the
same law.  The full Gram sum includes its diagonal. -/
theorem outer_xi_variance {ι : Type*} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (I : Finset ι) (X : ι → Phase) (g : Phase → Phase → Pos) (d : ι → Pos)
    (hg : Measurable (Function.uncurry g)) {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hcap : ∀ x z, ‖g x z‖ ≤ b) (hzero : ∀ x, ∫ z, g x z ∂μ = 0)
    (hd : ∀ i ∈ I, ‖d i‖ ≤ D) {N : ℕ} (hN : 0 < N) :
    (N:ℝ)*(∫ z, (outerXi I X g d z)^2 ∂μ) ≤
      D^2*(∑ i ∈ I, ∑ j ∈ I, outerGram μ g N (X i) (X j)) := by
  obtain ⟨hm,hi,hzero',hpt⟩ := outer_xi_bounds μ I X g d hg hb hD hcap hzero hd
  have hgI (i j : ι) : Integrable (fun z => ‖g (X i) z‖*‖g (X j) z‖) μ := by
    have hm (i : ι) : Measurable (fun z => ‖g (X i) z‖) :=
      (hg.comp (measurable_const.prodMk measurable_id)).norm
    refine Integrable.of_bound ((hm i).mul (hm j)).aestronglyMeasurable (b*b)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (hcap _ _) (hcap _ _) (norm_nonneg _) hb
  have hsumI : Integrable (fun z => ∑ i ∈ I, ∑ j ∈ I, ‖g (X i) z‖*‖g (X j) z‖) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hgI i j))
  have hmono : (∫ z, (outerXi I X g d z)^2 ∂μ) ≤
      D^2*∑ i ∈ I, ∑ j ∈ I, ∫ z, ‖g (X i) z‖*‖g (X j) z‖ ∂μ := by
    calc
      _ ≤ ∫ z, D^2*(∑ i ∈ I, ∑ j ∈ I, ‖g (X i) z‖*‖g (X j) z‖) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hsumI.const_mul _)
        refine ae_of_all _ fun z => ?_
        have hs : (outerXi I X g d z)^2 ≤ (D*(∑ i ∈ I, ‖g (X i) z‖))^2 := by
          rw [← sq_abs (outerXi I X g d z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt z) 2
        exact hs.trans_eq (by
          change (D*∑ i ∈ I, ‖g (X i) z‖)^2 = D^2*(∑ i ∈ I, ∑ j ∈ I, ‖g (X i) z‖*‖g (X j) z‖)
          rw [mul_pow]
          congr 1
          rw [pow_two,Finset.sum_mul]
          simp_rw [Finset.mul_sum])
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hgI i j))]
        apply Finset.sum_congr rfl
        intro i hi
        exact integral_finsetSum _ (fun j _ => hgI i j)
  unfold outerGram
  calc
    _ ≤ (N:ℝ)*(D^2*∑ i ∈ I, ∑ j ∈ I, ∫ z, ‖g (X i) z‖*‖g (X j) z‖ ∂μ) :=
      mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
    _ = _ := by simp_rw [← Finset.mul_sum]; ring

end RepulsiveChaos
