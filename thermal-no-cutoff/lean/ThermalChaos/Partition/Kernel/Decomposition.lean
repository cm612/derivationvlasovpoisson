module
public import ThermalChaos.Partition.Kernel.Bounds
public import ThermalChaos.Partition.Marks.Fixed
public import ThermalChaos.Partition.Kernel.Potential
public import ThermalChaos.Infra.Flow

/-! Gate E2b, block SP (`Partition/Kernel/Decomposition.lean`): `hKernel_data`, `sd_short_eq`, `sd_bj`,
`split_decomposition`.  Statements as in the blueprint `harness/blueprint/lean/PartitionProofs.lean`. -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem pair_meas (g : Geometry) (F : Pos → ℝ) (hF : Measurable F) :
    Measurable (Function.uncurry fun x y : Position g => F (x.val - y.val)) :=
  hF.comp ((measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd))

/-- Off the singular set, `hKernel = shortGreen - jKernel` (definition, any `N`). -/
theorem hKernel_of_nonsing (g : Geometry) (a : ℝ) (N : ℕ) (x : Pos) (hx : x ∉ singularSet g) :
    hKernel g a N x = shortGreen g a x - jKernel g N x := by
  unfold hKernel
  have h0 : distance g x 0 ≠ 0 := fun h0 => hx (by simpa using (dist_zero_iff g _ _).1 h0)
  rw [if_neg h0]

theorem hae_split (g : Geometry) (a : ℝ) (N : ℕ) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (z : Position g) :
    ∀ᵐ y ∂mu g ρ, hKernel g a N (z.val - y.val) =
      shortGreen g a (z.val - y.val) - jKernel g N (z.val - y.val) :=
  (mu_ae_not_singular g Cρ ρ hρ z).mono fun y hy => hKernel_of_nonsing g a N _ hy

theorem rowMean_meas' {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (hm : Measurable (Function.uncurry h)) : Measurable (rowMean ν h) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem rowMean_sub_ae {α : Type*} [MeasurableSpace α] (ν : Measure α) (f k l : α → α → ℝ) (x : α)
    (hf : Integrable (f x) ν) (hl : Integrable (l x) ν) (hae : ∀ᵐ y ∂ν, k x y = f x y - l x y) :
    rowMean ν k x = rowMean ν f x - rowMean ν l x := by
  unfold rowMean
  rw [integral_congr_ae hae, integral_sub hf hl]

theorem centered_add_of {α : Type*} [MeasurableSpace α] (ν : Measure α) (f k l : α → α → ℝ)
    (x y : α) (hfe : f x y = k x y + l x y)
    (hrow : ∀ z, rowMean ν f z = rowMean ν k z + rowMean ν l z)
    (hconst : ∫ z, rowMean ν f z ∂ν = ∫ z, rowMean ν k z ∂ν + ∫ z, rowMean ν l z ∂ν) :
    centered ν f x y = centered ν k x y + centered ν l x y := by
  simp only [centered]
  rw [hfe, hrow x, hrow y, hconst]
  ring

/-- Measurability, symmetry, `KernelData` for the capped kernel: `0 ≤ h ≤ shortGreen` off the singular set. -/
theorem hKernel_data_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
        KernelData (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val))
          (C * a^2) (C * a) := by
  obtain ⟨CG, hCG, hGS⟩ := green_split g hg Cρ hCρ
  refine ⟨CG, hCG, fun a ha ha' => ?_⟩
  obtain ⟨-, -, -, hmeasS, -, -, hint⟩ := hGS a ha ha'
  obtain ⟨Cs, -, hSall⟩ := split_kernel_proof g hg
  obtain ⟨N₀, hS⟩ := hSall a ha ha'
  refine ⟨N₀, fun N hN hN2 ρ hρ => ?_⟩
  obtain ⟨hmeas, -, hsym, hbd, -, hsand, -, -⟩ := hS N hN hN2
  haveI := mu_probability g Cρ ρ hρ
  have hnn : ∀ z : Pos, 0 ≤ hKernel g a N z := fun z => (hbd z).1
  have hae : ∀ x : Position g, ∀ᵐ y ∂mu g ρ,
      hKernel g a N (x.val - y.val) ≤ shortGreen g a (x.val - y.val) := fun x =>
    (mu_ae_not_singular g Cρ ρ hρ x).mono fun y hy => (hsand _ hy).1
  have hmh : Measurable (Function.uncurry fun x y : Position g => hKernel g a N (x.val - y.val)) :=
    pair_meas g _ hmeas
  have hrowInt : ∀ x : Position g, Integrable (fun y : Position g => hKernel g a N (x.val - y.val))
      (mu g ρ) := by
    intro x
    refine Integrable.mono' (hint ρ hρ x).1
      ((hmh.comp measurable_prodMk_left).aestronglyMeasurable) ?_
    filter_upwards [hae x] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
    exact hy
  have hrowSq : ∀ x : Position g,
      Integrable (fun y : Position g => (hKernel g a N (x.val - y.val)) ^ 2) (mu g ρ) := by
    intro x
    refine Integrable.mono' (hint ρ hρ x).2.1
      (((hmh.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable) ?_
    filter_upwards [hae x] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 := hnn (x.val - y.val)
    nlinarith
  exact
    { b_nonneg := mul_nonneg hCG.le (sq_nonneg a)
      v_nonneg := mul_nonneg hCG.le ha.le
      measurable := hmh
      symmetric := fun x y => by
        rw [show y.val - x.val = -(x.val - y.val) from (neg_sub _ _).symm, hsym]
      nonneg := fun x y => hnn _
      rowInt := hrowInt
      rowSqInt := hrowSq
      rowBound := fun x => by
        unfold rowMean
        calc ∫ y, hKernel g a N (x.val - y.val) ∂mu g ρ
            ≤ ∫ y, shortGreen g a (x.val - y.val) ∂mu g ρ :=
              integral_mono_ae (hrowInt x) (hint ρ hρ x).1 (hae x)
          _ ≤ CG * a ^ 2 := (hint ρ hρ x).2.2.1
      rowSqBound := fun x => by
        calc ∫ y, (hKernel g a N (x.val - y.val)) ^ 2 ∂mu g ρ
            ≤ ∫ y, (shortGreen g a (x.val - y.val)) ^ 2 ∂mu g ρ := by
              refine integral_mono_ae (hrowSq x) (hint ρ hρ x).2.1 ?_
              filter_upwards [hae x] with y hy
              have h0 := hnn (x.val - y.val)
              nlinarith
          _ ≤ CG * a := (hint ρ hρ x).2.2.2 }

/-- SD1: `Bkernel` of the short part splits as `D + B_j`. -/
theorem sd_short_eq (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Position g), PosDistinct g X →
        Bkernel (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) N X =
          Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X +
          Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X := by
  intro a ha ha' ρ hρ N hN X hX
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨CG, hCG, hGS⟩ := green_split g hg Cρ hCρ
  obtain ⟨-, -, -, hmeasS, hnnS, -, hint⟩ := hGS a ha ha'
  obtain ⟨Cj, hCj, hjp⟩ := jKernel_potential_proof g hg Cρ hCρ
  have hmeasJ : Measurable (Function.uncurry fun x y : Position g => jKernel g N (x.val - y.val)) :=
    pair_meas g _ (jKernel_measurable g N)
  have hmeasSG : Measurable (Function.uncurry fun x y : Position g => shortGreen g a (x.val - y.val)) :=
    pair_meas g _ hmeasS
  have hjI : ∀ z : Position g, Integrable (fun y : Position g => jKernel g N (z.val - y.val)) (mu g ρ) :=
    fun z => (hjp ρ hρ N hN z).1
  have hsgI : ∀ z : Position g,
      Integrable (fun y : Position g => shortGreen g a (z.val - y.val)) (mu g ρ) :=
    fun z => (hint ρ hρ z).1
  have hhI : ∀ z : Position g,
      Integrable (fun y : Position g => hKernel g a N (z.val - y.val)) (mu g ρ) := by
    intro z
    refine Integrable.congr ((hsgI z).sub (hjI z)) ?_
    exact (hae_split g a N Cρ ρ hρ z).mono fun y hy => hy.symm
  -- row means
  have hsgRow : Integrable (rowMean (mu g ρ)
      (fun x y : Position g => shortGreen g a (x.val - y.val))) (mu g ρ) := by
    refine Integrable.mono' (integrable_const (CG * a ^ 2))
      (rowMean_meas' (mu g ρ) _ hmeasSG).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have hnn : 0 ≤ rowMean (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) z :=
      integral_nonneg fun y => (hnnS _).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hint ρ hρ z).2.2.1
  have hjRow : Integrable (rowMean (mu g ρ)
      (fun x y : Position g => jKernel g N (x.val - y.val))) (mu g ρ) := by
    refine Integrable.mono' (integrable_const (Cj * (q N) ^ 2))
      (rowMean_meas' (mu g ρ) _ hmeasJ).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have hnn : 0 ≤ rowMean (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) z :=
      integral_nonneg fun y => le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hjp ρ hρ N hN z).2
  have hrowH : ∀ z : Position g, rowMean (mu g ρ)
      (fun x y : Position g => hKernel g a N (x.val - y.val)) z =
      rowMean (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) z -
        rowMean (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) z :=
    fun z => rowMean_sub_ae (mu g ρ) _ _ _ z (hsgI z) (hjI z)
      ((hae_split g a N Cρ ρ hρ z).mono fun y hy => hy)
  have hrowHI : Integrable (rowMean (mu g ρ)
      (fun x y : Position g => hKernel g a N (x.val - y.val))) (mu g ρ) := by
    have e : rowMean (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) =
        fun z => rowMean (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) z -
          rowMean (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) z := funext hrowH
    rw [e]
    exact hsgRow.sub hjRow
  have hrow : ∀ z : Position g, rowMean (mu g ρ)
      (fun x y : Position g => shortGreen g a (x.val - y.val)) z =
      rowMean (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) z +
        rowMean (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) z :=
    fun z => by rw [hrowH z]; ring
  have hconst : ∫ z, rowMean (mu g ρ)
      (fun x y : Position g => shortGreen g a (x.val - y.val)) z ∂mu g ρ =
      ∫ z, rowMean (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) z ∂mu g ρ +
      ∫ z, rowMean (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) z ∂mu g ρ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hrow), integral_add hrowHI hjRow]
  have hcent : ∀ x y : Position g, x.val - y.val ∉ singularSet g →
      centered (mu g ρ) (fun x y : Position g => shortGreen g a (x.val - y.val)) x y =
        centered (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) x y +
        centered (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) x y := by
    intro x y hxy
    refine centered_add_of _ _ _ _ x y ?_ hrow hconst
    have := hKernel_of_nonsing g a N _ hxy
    linarith
  unfold Bkernel
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
  exact hcent (X i) (X j) (posDistinct_sub_nonsingular g X hX i j hij)

/-- SD2: `|B_j - J| ≤ C`. -/
theorem sd_bj (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Position g),
        |Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X - Jval g X| ≤ C := by
  obtain ⟨Cj, hCj, hjp⟩ := jKernel_potential_proof g hg Cρ hCρ
  refine ⟨2 * Cj, by positivity, fun ρ hρ N hN X => ?_⟩
  haveI := mu_probability g Cρ ρ hρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hqN : q N * (N : ℝ) = 1 := by unfold q; field_simp
  have hq0 : 0 ≤ q N := by unfold q; positivity
  have hq1 : q N ≤ 1 := by
    unfold q
    rw [inv_le_one₀ hNpos]
    exact hN1
  have hC2 : 0 ≤ Cj * (q N) ^ 2 := by positivity
  set μ := mu g ρ with hμ
  have hbd : ∀ z : Position g, 0 ≤ rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) z ∧
      rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) z ≤ Cj * (q N) ^ 2 := fun z =>
    ⟨integral_nonneg fun y => le_max_right _ _, (hjp ρ hρ N hN z).2⟩
  have hM0 : 0 ≤ ∫ z, rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) z ∂μ :=
    integral_nonneg fun z => (hbd z).1
  have ht : ∀ i j : Fin N, i < j →
      |centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
        jKernel g N ((X i).val - (X j).val)| ≤ 2 * (Cj * (q N) ^ 2) := by
    intro i j _
    have e : centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
        jKernel g N ((X i).val - (X j).val) =
        -rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) -
          rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X j) +
          ∫ z, rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) z ∂μ := by
      simp only [centered]
      ring
    rw [e]
    have hMle : ∫ z, rowMean μ (fun x y : Position g => jKernel g N (x.val - y.val)) z ∂μ ≤
        Cj * (q N) ^ 2 := by
      have := integral_mono_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun z => (hbd z).1)
        (integrable_const (μ := μ) (Cj * (q N) ^ 2))
        (Filter.Eventually.of_forall fun z => (hbd z).2)
      simpa using this
    have h1 := hbd (X i)
    have h2 := hbd (X j)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdiff : Bkernel μ (fun x y : Position g => jKernel g N (x.val - y.val)) N X - Jval g X =
      q N * ∑ i, ∑ j ∈ Finset.Ioi i,
        (centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
          jKernel g N ((X i).val - (X j).val)) := by
    unfold Bkernel Jval
    simp only [Finset.sum_sub_distrib, mul_sub]
  have hcard : ∀ i : Fin N, (Finset.Ioi i).card ≤ N := fun i => by
    have := Finset.card_le_univ (Finset.Ioi i)
    simpa using this
  have hS : |∑ i, ∑ j ∈ Finset.Ioi i,
      (centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
        jKernel g N ((X i).val - (X j).val))| ≤
      (N : ℝ) * ((N : ℝ) * (2 * (Cj * (q N) ^ 2))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i : Fin N, |∑ j ∈ Finset.Ioi i,
        (centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
          jKernel g N ((X i).val - (X j).val))| ≤ (N : ℝ) * (2 * (Cj * (q N) ^ 2)) := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j ∈ Finset.Ioi i, |centered μ (fun x y : Position g => jKernel g N (x.val - y.val))
              (X i) (X j) - jKernel g N ((X i).val - (X j).val)|
          ≤ ∑ j ∈ Finset.Ioi i, 2 * (Cj * (q N) ^ 2) :=
            Finset.sum_le_sum fun j hj => ht i j (Finset.mem_Ioi.1 hj)
        _ = ((Finset.Ioi i).card : ℝ) * (2 * (Cj * (q N) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (2 * (Cj * (q N) ^ 2)) := by
            gcongr
            exact_mod_cast hcard i
    calc ∑ i, |∑ j ∈ Finset.Ioi i,
          (centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
            jKernel g N ((X i).val - (X j).val))|
        ≤ ∑ _i : Fin N, (N : ℝ) * (2 * (Cj * (q N) ^ 2)) := Finset.sum_le_sum fun i _ => h1 i
      _ = (N : ℝ) * ((N : ℝ) * (2 * (Cj * (q N) ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdiff, abs_mul, abs_of_nonneg hq0]
  calc q N * |∑ i, ∑ j ∈ Finset.Ioi i,
          (centered μ (fun x y : Position g => jKernel g N (x.val - y.val)) (X i) (X j) -
            jKernel g N ((X i).val - (X j).val))|
      ≤ q N * ((N : ℝ) * ((N : ℝ) * (2 * (Cj * (q N) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hS hq0
    _ = 2 * Cj * q N * (q N * N) ^ 2 := by ring
    _ = 2 * Cj * q N := by rw [hqN]; ring
    _ ≤ 2 * Cj := by nlinarith

/-- Split decomposition: `|B - (L + D + J)| ≤ C` and `J ≥ 0`. -/
theorem split_decomposition_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
        ∀ X : Fin N → Position g, PosDistinct g X →
          |B g ρ X - (Lval g a ρ X + Dval g a ρ X + Jval g X)| ≤ C ∧ 0 ≤ Jval g X := by
  obtain ⟨C₁, hC₁, hcorr⟩ := B_correction g hg Cρ hCρ
  obtain ⟨C₂, hC₂, hbj⟩ := sd_bj g hg Cρ hCρ
  refine ⟨C₁ + C₂, by positivity, fun a ha0 ha1 ρ hρ N hN X hX => ⟨?_, ?_⟩⟩
  · have e1 := bg_eq_smooth_add_short g hg Cρ hCρ a ha0 ha1 ρ hρ N X hX
    have e2 := sd_short_eq g hg Cρ hCρ a ha0 ha1 ρ hρ N (by omega) X hX
    have e3 := (hcorr ρ hρ N (by omega) X).2
    have e4 := hbj ρ hρ N (by omega) X
    unfold Lval Dval
    have : B g ρ X - (Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X +
        Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X + Jval g X) =
        (B g ρ X - BG g ρ X) + (Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X
          - Jval g X) := by
      rw [e1, e2]; ring
    rw [this]
    calc _ ≤ |B g ρ X - BG g ρ X| + |Bkernel (mu g ρ) (fun x y : Position g => jKernel g N (x.val - y.val)) N X
          - Jval g X| := abs_add_le _ _
      _ ≤ C₁ + C₂ := add_le_add e3 e4
  · unfold Jval
    refine mul_nonneg (by unfold q; positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    exact le_max_right _ _

end ThermalChaos.PartitionProofs
