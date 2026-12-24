module

public import RieszChaos.ProofsB.VBE2

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

lemma measurePreserving_prod_eval_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (j : Fin m) :
    MeasurePreserving (fun q : Ω × (Fin m → Ω) => (q.1, q.2 j))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) (μ.prod μ) := by
  let νm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m => μ
  let f : Ω × (Fin m → Ω) → Ω × Ω := fun q => (q.1, q.2 j)
  have hfmeas : Measurable f :=
    (measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  have hmap : Measure.map f (μ.prod νm) = μ.prod μ := by
    symm
    apply Measure.prod_eq
    intro s t hs ht
    have hpre : f ⁻¹' (s ×ˢ t) = s ×ˢ (Function.eval j ⁻¹' t) := by
      ext q; simp [f]
    rw [Measure.map_apply hfmeas (hs.prod ht), hpre, Measure.prod_prod]
    have hmpj : MeasurePreserving (Function.eval j) νm μ :=
      measurePreserving_eval (μ := fun _ : Fin m => μ) j
    have hprej : νm (Function.eval j ⁻¹' t) = μ t := by
      rw [← Measure.map_apply hmpj.measurable ht, hmpj.map_eq]
    rw [hprej]
  exact ⟨hfmeas, hmap⟩

lemma integral_comp_eval_prod_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {g : Ω → Ω → ℝ} (j : Fin m)
    (hg : Integrable (Function.uncurry g) (μ.prod μ)) :
    (∫ q : Ω × (Fin m → Ω), g q.1 (q.2 j) ∂(μ.prod (Measure.pi fun _ : Fin m => μ)))
      = ∫ q : Ω × Ω, g q.1 q.2 ∂(μ.prod μ) := by
  let hmp := measurePreserving_prod_eval_pair (μ := μ) j
  have hmeas : Measurable (fun q : Ω × (Fin m → Ω) => (q.1, q.2 j)) := hmp.measurable
  rw [← hmp.map_eq]
  have hfm : AEStronglyMeasurable (Function.uncurry g)
      (Measure.map (fun q : Ω × (Fin m → Ω) => (q.1, q.2 j))
        (μ.prod (Measure.pi fun _ : Fin m => μ))) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  have h := integral_map hmeas.aemeasurable hfm
  simpa [Function.uncurry] using h.symm

lemma integrable_comp_eval_prod_pair
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {g : Ω → Ω → ℝ} (j : Fin m)
    (hg : Integrable (Function.uncurry g) (μ.prod μ)) :
    Integrable (fun q : Ω × (Fin m → Ω) => g q.1 (q.2 j))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
  let hmp := measurePreserving_prod_eval_pair (μ := μ) j
  have h : Integrable (Function.uncurry g)
      (Measure.map (fun q : Ω × (Fin m → Ω) => (q.1, q.2 j))
        (μ.prod (Measure.pi fun _ : Fin m => μ))) := by
    rw [hmp.map_eq]
    exact hg
  have hc := h.comp_measurable hmp.measurable
  simpa [Function.comp_def, Function.uncurry] using hc

section PairBlock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ}
variable {h : Ω → Ω → ℝ}

lemma integrable_G_rpow
    (hp1 : 1 ≤ p)
    (h_meas : Measurable (Function.uncurry h))
    (h_prod_int : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ))
    (m : ℕ) :
    Integrable (fun q : Ω × (Fin m → Ω) =>
        |∑ j : Fin m, h q.1 (q.2 j)| ^ p)
      (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
  let νm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m => μ
  have hterm : ∀ j : Fin m, Integrable (fun q : Ω × (Fin m → Ω) =>
      |h q.1 (q.2 j)| ^ p) (μ.prod νm) := by
    intro j
    have hg : Integrable (Function.uncurry (fun z w : Ω => |h z w| ^ p)) (μ.prod μ) := by
      convert h_prod_int using 1
      funext q
      rfl
    exact integrable_comp_eval_prod_pair (μ := μ) j hg
  have hsum : Integrable (fun q : Ω × (Fin m → Ω) =>
      ∑ j : Fin m, |h q.1 (q.2 j)| ^ p) (μ.prod νm) :=
    integrable_finsetSum Finset.univ (fun j _ => hterm j)
  have hmajor : Integrable (fun q : Ω × (Fin m → Ω) =>
      (m : ℝ) ^ (p - 1) * ∑ j : Fin m, |h q.1 (q.2 j)| ^ p) (μ.prod νm) :=
    hsum.const_mul _
  have hmeas : Measurable (fun q : Ω × (Fin m → Ω) =>
      |∑ j : Fin m, h q.1 (q.2 j)| ^ p) := by
    have hsum_meas : Measurable (fun q : Ω × (Fin m → Ω) =>
        ∑ j : Fin m, h q.1 (q.2 j)) := by
      apply Finset.measurable_fun_sum
      intro j _
      exact h_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact (continuous_abs.measurable.comp hsum_meas).pow_const p
  refine Integrable.mono' hmajor hmeas.aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  simpa using (abs_finset_sum_pow_le (s := Finset.univ)
    (f := fun j : Fin m => h q.1 (q.2 j)) (p := p) hp1)

lemma G_cent
    (hp1 : 1 ≤ p)
    (h_cent_first : ∀ z', ∫ z, h z z' ∂μ = 0)
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    {m : ℕ} (h_meas : Measurable (Function.uncurry h)) (y : Fin m → Ω) :
    ∫ z : Ω, (∑ j : Fin m, h z (y j)) ∂μ = 0 := by
  have hterm : ∀ j : Fin m, Integrable (fun z : Ω => h z (y j)) μ := by
    intro j
    exact integrable_of_integrable_abs_rpow hp1
      (h_meas.comp (measurable_id.prodMk measurable_const)) (h_slice_first (y j))
  calc ∫ z : Ω, (∑ j : Fin m, h z (y j)) ∂μ
      = ∑ j : Fin m, ∫ z : Ω, h z (y j) ∂μ := by
        rw [integral_finsetSum Finset.univ (fun j _ => hterm j)]
    _ = 0 := by simp [h_cent_first]

lemma G_slice_rpow_int
    (hp1 : 1 ≤ p)
    (h_meas : Measurable (Function.uncurry h))
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    {m : ℕ} (y : Fin m → Ω) :
    Integrable (fun z : Ω => |∑ j : Fin m, h z (y j)| ^ p) μ := by
  have hterm : ∀ j : Fin m, Integrable (fun z : Ω => |h z (y j)| ^ p) μ :=
    fun j => h_slice_first (y j)
  have hsum : Integrable (fun z : Ω => ∑ j : Fin m, |h z (y j)| ^ p) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hterm j)
  refine Integrable.mono' (g := fun z : Ω =>
      (m : ℝ) ^ (p - 1) * ∑ j : Fin m, |h z (y j)| ^ p)
    (hsum.const_mul _) ?_ ?_
  · have hmeas : Measurable (fun z : Ω => ∑ j : Fin m, h z (y j)) := by
      apply Finset.measurable_fun_sum
      intro j _
      exact h_meas.comp (measurable_id.prodMk measurable_const)
    exact ((continuous_abs.measurable.comp hmeas).pow_const p).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    simpa using (abs_finset_sum_pow_le (s := Finset.univ)
      (f := fun j : Fin m => h z (y j)) (p := p) hp1)

lemma integral_G_rpow_bound
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (h_meas : Measurable (Function.uncurry h))
    (h_cent_first : ∀ z', ∫ z, h z z' ∂μ = 0)
    (h_cent_second : ∀ z, ∫ z', h z z' ∂μ = 0)
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    (h_slice_second : ∀ z, Integrable (fun z' => |h z z'| ^ p) μ)
    (h_prod_int : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ))
    (m : ℕ) :
    (∫ y : Fin m → Ω, ∫ z : Ω, |∑ j : Fin m, h z (y j)| ^ p ∂μ
        ∂(Measure.pi fun _ : Fin m => μ))
      ≤ 2 * (m : ℝ) * (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by
  let νm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m => μ
  let I : ℝ := ∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)
  let Ψ : Ω × (Fin m → Ω) → ℝ := fun q => |∑ j : Fin m, h q.1 (q.2 j)| ^ p
  have hΨ_int : Integrable Ψ (μ.prod νm) :=
    integrable_G_rpow (μ := μ) (p := p) (h := h) hp1 h_meas h_prod_int m
  -- Fubini: swap to integrate over y first? Actually integral_prod_symm gives ∫ y ∫ z.
  rw [show (∫ y : Fin m → Ω, ∫ z : Ω, |∑ j : Fin m, h z (y j)| ^ p ∂μ ∂νm)
        = (∫ y : Fin m → Ω, ∫ z : Ω, Ψ (z, y) ∂μ ∂νm) from rfl]
  rw [(integral_prod_symm Ψ hΨ_int).symm]
  -- bound Ψ pointwise by integrating y first via VBE
  have hΨ_bound : ∀ z : Ω,
      (∫ y : Fin m → Ω, |∑ j : Fin m, h z (y j)| ^ p ∂νm)
        ≤ 2 * (m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ) := by
    intro z
    have hf_meas : ∀ j : Fin m, Measurable (fun w : Ω => h z w) :=
      fun j => h_meas.comp (measurable_const.prodMk measurable_id)
    have hf_int : ∀ j : Fin m, Integrable (fun w : Ω => |h z w| ^ p) μ :=
      fun j => h_slice_second z
    have hf_mean : ∀ j : Fin m, ∫ w : Ω, h z w ∂μ = 0 :=
      fun j => h_cent_second z
    have hv := (vonBahrEsseen m p hp1 hp2 (fun _ : Fin m => fun w : Ω => h z w)
      hf_meas hf_int hf_mean).2
    calc (∫ y : Fin m → Ω, |∑ j : Fin m, h z (y j)| ^ p ∂νm)
        ≤ 2 * ∑ j : Fin m, ∫ w : Ω, |h z w| ^ p ∂μ := hv
      _ = 2 * ((m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ) := by ring
  -- integrability in z of both sides
  have hLeft_int : Integrable (fun z : Ω => ∫ y : Fin m → Ω,
      |∑ j : Fin m, h z (y j)| ^ p ∂νm) μ := by
    have h := hΨ_int.integral_prod_left
    simpa [Ψ] using h
  have hRight_int : Integrable (fun z : Ω => 2 * (m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ)) μ := by
    have h := h_prod_int.integral_prod_left
    simpa using h.const_mul (2 * (m : ℝ))
  have hmono := integral_mono hLeft_int hRight_int (fun z => hΨ_bound z)
  -- evaluate left as product integral and right as 2m I
  have hLeft_eq : (∫ z : Ω, ∫ y : Fin m → Ω,
        |∑ j : Fin m, h z (y j)| ^ p ∂νm ∂μ)
      = ∫ q : Ω × (Fin m → Ω), Ψ q ∂(μ.prod νm) := by
    exact (integral_prod Ψ hΨ_int).symm
  have hRight_eq : (∫ z : Ω, 2 * (m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ) ∂μ)
      = 2 * (m : ℝ) * I := by
    rw [integral_const_mul]
    congr 1
    -- ∫ z ∫ w = ∫ (z,w) on product
    have hprod_int' : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ) := h_prod_int
    have := integral_prod (fun q : Ω × Ω => |h q.1 q.2| ^ p) hprod_int'
    simpa [I] using this.symm
  rw [← hLeft_eq]
  calc (∫ z : Ω, ∫ y : Fin m → Ω, |∑ j : Fin m, h z (y j)| ^ p ∂νm ∂μ)
      ≤ ∫ z : Ω, 2 * (m : ℝ) * (∫ w : Ω, |h z w| ^ p ∂μ) ∂μ := hmono
    _ = 2 * (m : ℝ) * I := hRight_eq


/-- Two-block separately centred pair sum bound:
`∫ |∑_{i<n}∑_{j<m} h(x_i,y_j)|^p ≤ 4 n m ∫∫|h|^p` under product measures. -/
theorem pair_block_prod
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (h_meas : Measurable (Function.uncurry h))
    (h_cent_first : ∀ z', ∫ z, h z z' ∂μ = 0)
    (h_cent_second : ∀ z, ∫ z', h z z' ∂μ = 0)
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    (h_slice_second : ∀ z, Integrable (fun z' => |h z z'| ^ p) μ)
    (h_prod_int : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ))
    (n m : ℕ) :
    Integrable (fun q : (Fin n → Ω) × (Fin m → Ω) =>
        |∑ i : Fin n, ∑ j : Fin m, h (q.1 i) (q.2 j)| ^ p)
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin m => μ)) ∧
    (∫ q : (Fin n → Ω) × (Fin m → Ω),
        |∑ i : Fin n, ∑ j : Fin m, h (q.1 i) (q.2 j)| ^ p
        ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin m => μ)))
      ≤ 4 * (n : ℝ) * (m : ℝ) * (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by
  let νn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n => μ
  let νm : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m => μ
  let G : (Fin m → Ω) → Ω → ℝ := fun y z => ∑ j : Fin m, h z (y j)
  let K : (Fin n → Ω) × (Fin m → Ω) → ℝ :=
    fun q => |∑ i : Fin n, G q.2 (q.1 i)| ^ p
  have hK_eq : (fun q : (Fin n → Ω) × (Fin m → Ω) =>
      |∑ i : Fin n, ∑ j : Fin m, h (q.1 i) (q.2 j)| ^ p) = K := rfl
  have hG_meas : ∀ y : Fin m → Ω, Measurable (G y) := by
    intro y
    apply Finset.measurable_fun_sum
    intro j _
    exact h_meas.comp (measurable_id.prodMk measurable_const)
  have hG_pair_meas : Measurable (fun q : Ω × (Fin m → Ω) => G q.2 q.1) := by
    have hEq : (fun q : Ω × (Fin m → Ω) => G q.2 q.1) =
        fun q => ∑ j : Fin m, h q.1 (q.2 j) := by
      funext q; simp [G]
    rw [hEq]
    apply Finset.measurable_fun_sum
    intro j _
    exact h_meas.comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hK_meas : Measurable K := by
    have hsum : Measurable (fun q : (Fin n → Ω) × (Fin m → Ω) =>
        ∑ i : Fin n, G q.2 (q.1 i)) := by
      apply Finset.measurable_fun_sum
      intro i _
      have hpair_i : Measurable (fun q : (Fin n → Ω) × (Fin m → Ω) => (q.1 i, q.2)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact hG_pair_meas.comp hpair_i
    exact (continuous_abs.measurable.comp hsum).pow_const p
  have hG_prod_int : Integrable (fun q : Ω × (Fin m → Ω) =>
      |∑ j : Fin m, h q.1 (q.2 j)| ^ p) (μ.prod νm) :=
    integrable_G_rpow (μ := μ) (p := p) (h := h) hp1 h_meas h_prod_int m
  have hgy_int : Integrable (fun y : Fin m → Ω =>
      ∫ z : Ω, |G y z| ^ p ∂μ) νm := by
    have h := hG_prod_int.integral_prod_right
    simpa [G] using h
  have hInner_x_int : ∀ y : Fin m → Ω,
      Integrable (fun x : Fin n → Ω => |∑ i : Fin n, G y (x i)| ^ p) νn := by
    intro y
    let gy : Fin n → Ω → ℝ := fun _ z => G y z
    have hf_meas : ∀ i : Fin n, Measurable (gy i) := fun _ => hG_meas y
    have hf_int : ∀ i : Fin n, Integrable (fun z : Ω => |gy i z| ^ p) μ :=
      fun _ => G_slice_rpow_int (μ := μ) (p := p) (h := h) hp1 h_meas h_slice_first y
    have hf_mean : ∀ i : Fin n, ∫ z : Ω, gy i z ∂μ = 0 :=
      fun _ => G_cent (μ := μ) (p := p) (h := h) hp1 h_cent_first h_slice_first h_meas y
    have h := (vonBahrEsseen n p hp1 hp2 gy hf_meas hf_int hf_mean).1
    simpa [gy] using h
  have hInner_x_bound : ∀ y : Fin m → Ω,
      (∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn)
        ≤ 2 * (n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ) := by
    intro y
    let gy : Fin n → Ω → ℝ := fun _ z => G y z
    have hf_meas : ∀ i : Fin n, Measurable (gy i) := fun _ => hG_meas y
    have hf_int : ∀ i : Fin n, Integrable (fun z : Ω => |gy i z| ^ p) μ :=
      fun _ => G_slice_rpow_int (μ := μ) (p := p) (h := h) hp1 h_meas h_slice_first y
    have hf_mean : ∀ i : Fin n, ∫ z : Ω, gy i z ∂μ = 0 :=
      fun _ => G_cent (μ := μ) (p := p) (h := h) hp1 h_cent_first h_slice_first h_meas y
    have h := (vonBahrEsseen n p hp1 hp2 gy hf_meas hf_int hf_mean).2
    calc (∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn)
        = (∫ x : Fin n → Ω, |∑ i : Fin n, gy i (x i)| ^ p ∂νn) := rfl
      _ ≤ 2 * ∑ i : Fin n, ∫ z : Ω, |gy i z| ^ p ∂μ := h
      _ = 2 * ((n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ)) := by
          simp [gy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * (n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ) := by ring
  have hK_int : Integrable K (νn.prod νm) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    constructor
    · filter_upwards with y
      simpa [K] using hInner_x_int y
    · have hKnorm_fun : (fun y : Fin m → Ω =>
          ∫ x : Fin n → Ω, ‖K (x, y)‖ ∂νn)
          = fun y : Fin m → Ω => ∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn := by
        funext y
        apply integral_congr_ae
        filter_upwards with x
        simp only [K]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      rw [hKnorm_fun]
      have hLHS_meas : AEStronglyMeasurable (fun y : Fin m → Ω =>
          ∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn) νm := by
        have hKswap_meas : AEStronglyMeasurable
            (fun q : (Fin m → Ω) × (Fin n → Ω) => K (q.2, q.1)) (νm.prod νn) := by
          have hswap : Measurable (Prod.swap : (Fin m → Ω) × (Fin n → Ω) → (Fin n → Ω) × (Fin m → Ω)) :=
            measurable_swap
          exact hK_meas.aestronglyMeasurable.comp_measurable hswap
        have h := hKswap_meas.integral_prod_right'
        simpa [K, Function.comp_def] using h
      refine Integrable.mono' (hgy_int.const_mul (2 * (n : ℝ))) hLHS_meas ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)]
      exact hInner_x_bound y
  constructor
  · rw [hK_eq]; exact hK_int
  · rw [hK_eq]
    have hLHS_y_int : Integrable (fun y : Fin m → Ω =>
        ∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn) νm := by
      have h := hK_int.integral_prod_right
      simpa [K] using h
    have hRHS_y_int : Integrable (fun y : Fin m → Ω =>
        2 * (n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ)) νm :=
      hgy_int.const_mul _
    have hmono_y := integral_mono hLHS_y_int hRHS_y_int (fun y => hInner_x_bound y)
    have hK_swap : (∫ q : (Fin n → Ω) × (Fin m → Ω), K q ∂(νn.prod νm))
        = ∫ y : Fin m → Ω, ∫ x : Fin n → Ω, K (x, y) ∂νn ∂νm :=
      integral_prod_symm K hK_int
    have hI_bound := integral_G_rpow_bound (μ := μ) (p := p) (h := h) hp1 hp2
      h_meas h_cent_first h_cent_second h_slice_first h_slice_second h_prod_int m
    have hRHS_y_eq : (∫ y : Fin m → Ω,
        2 * (n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ) ∂νm)
        = 2 * (n : ℝ) * (∫ y : Fin m → Ω, ∫ z : Ω, |G y z| ^ p ∂μ ∂νm) := by
      rw [integral_const_mul]
    calc (∫ q : (Fin n → Ω) × (Fin m → Ω), K q ∂(νn.prod νm))
        = ∫ y : Fin m → Ω, ∫ x : Fin n → Ω, K (x, y) ∂νn ∂νm := hK_swap
      _ = ∫ y : Fin m → Ω, ∫ x : Fin n → Ω, |∑ i : Fin n, G y (x i)| ^ p ∂νn ∂νm := rfl
      _ ≤ ∫ y : Fin m → Ω, 2 * (n : ℝ) * (∫ z : Ω, |G y z| ^ p ∂μ) ∂νm := hmono_y
      _ = 2 * (n : ℝ) * (∫ y : Fin m → Ω, ∫ z : Ω, |G y z| ^ p ∂μ ∂νm) := hRHS_y_eq
      _ ≤ 2 * (n : ℝ) * (2 * (m : ℝ) *
            (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ))) := by
          exact mul_le_mul_of_nonneg_left hI_bound (by positivity)
      _ = 4 * (n : ℝ) * (m : ℝ) *
            (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by ring

end PairBlock

end RieszChaos.ProofsB
