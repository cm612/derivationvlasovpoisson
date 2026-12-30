module

public import RieszChaos.ProofsB.I1Compare.Finite

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
lemma isHilbertSchmidt_of_hasSpectralResolution {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) : IsHilbertSchmidt A := by
  classical
  have hinj : Function.Injective res.b := by
    intro i j hij
    by_contra hne
    have h := orthonormal_iff_ite.mp res.b.orthonormal i j
    rw [hij, real_inner_self_eq_norm_sq, res.b.orthonormal.norm_eq_one j] at h
    rw [if_neg hne] at h
    norm_num at h
  let w : Set H := Set.range res.b
  let e : res.ι ≃ w := Equiv.ofInjective res.b hinj
  let b' : HilbertBasis w ℝ H := res.b.reindex e
  refine ⟨w, b', ?_⟩
  have hcoeff : ∀ i : w, ‖A (b' i)‖ ^ 2 = (res.lam (e.symm i)) ^ 2 := by
    intro i
    rw [HilbertBasis.reindex_apply, res.eigen (e.symm i), norm_smul,
      res.b.orthonormal.norm_eq_one (e.symm i), mul_one, Real.norm_eq_abs, sq_abs]
  have hsumm : Summable fun i : w => (res.lam (e.symm i)) ^ 2 := by
    have hcomp : Summable ((fun i : res.ι => (res.lam i) ^ 2) ∘ e.symm) :=
      (Equiv.summable_iff (f := fun i : res.ι => (res.lam i) ^ 2) e.symm).2
        res.summable_sq
    simpa [Function.comp_def] using hcomp
  exact hsumm.congr fun i => (hcoeff i).symm

/-- The finite-rank truncation of a spectral resolution at the eigenvalues
`|λ| ≥ 1/(n+1)`. -/
noncomputable def truncOp {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ) :
    H →L[ℝ] H :=
  finiteOp (fun i : ↥(thresholdFinset res n) => res.b i.1)
    (fun i : ↥(thresholdFinset res n) => res.lam i.1)

lemma truncOp_isHilbertSchmidt {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ) :
    IsHilbertSchmidt (truncOp res n) :=
  finiteOp_isHilbertSchmidt _ _

lemma partialSecondChaos_eq_finiteChaos {A : H →L[ℝ] H} (res : HasSpectralResolution A)
    (W : H → Ω → ℝ) (n : ℕ) :
    partialSecondChaos res W (thresholdFinset res n) =
      finiteChaos W (fun i : ↥(thresholdFinset res n) => res.b i.1)
        (fun i : ↥(thresholdFinset res n) => res.lam i.1) := by
  funext ω
  simp only [partialSecondChaos, finiteChaos]
  exact (Finset.sum_coe_sort (thresholdFinset res n)
    (fun i => res.lam i * ((W (res.b i) ω) ^ 2 - 1))).symm

lemma truncOp_apply_b {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ)
    (i : res.ι) :
    truncOp res n (res.b i) =
      if i ∈ thresholdFinset res n then res.lam i • res.b i else 0 := by
  classical
  by_cases hi : i ∈ thresholdFinset res n
  · rw [if_pos hi]
    rw [truncOp, finiteOp_apply]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : ↥(thresholdFinset res n))]
    · rw [orthonormal_iff_ite.mp res.b.orthonormal i i]
      simp
    · intro j _ hj
      have hne : j.1 ≠ i := fun h => hj (Subtype.ext h)
      rw [orthonormal_iff_ite.mp res.b.orthonormal j.1 i, if_neg hne]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi]
    rw [truncOp, finiteOp_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
    rw [orthonormal_iff_ite.mp res.b.orthonormal j.1 i, if_neg hne]
    simp

lemma sub_truncOp_apply_b {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ)
    (i : res.ι) :
    (A - truncOp res n) (res.b i) =
      if i ∈ thresholdFinset res n then 0 else res.lam i • res.b i := by
  rw [show (A - truncOp res n) (res.b i) =
    A (res.b i) - truncOp res n (res.b i) from rfl]
  rw [res.eigen i, truncOp_apply_b]
  by_cases hi : i ∈ thresholdFinset res n <;> simp [hi]

lemma hsNorm_sub_truncOp_sq {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ) :
    let hHS : IsHilbertSchmidt (A - truncOp res n) :=
      RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)
    hsNorm (A - truncOp res n) hHS ^ 2 =
      ∑' i : res.ι, if i ∈ thresholdFinset res n then (0 : ℝ) else (res.lam i) ^ 2 := by
  intro hHS
  rw [RieszChaos.ProofsB.hsNorm_sq_eq_tsum_basis res.b hHS]
  refine tsum_congr fun i => ?_
  rw [sub_truncOp_apply_b]
  by_cases hi : i ∈ thresholdFinset res n
  · simp [hi]
  · simp only [hi, if_false]
    rw [norm_smul, res.b.orthonormal.norm_eq_one i, mul_one,
      Real.norm_eq_abs, sq_abs]

lemma tsum_threshold_compl_tendsto_zero {A : H →L[ℝ] H}
    (res : HasSpectralResolution A) :
    Tendsto (fun n : ℕ => ∑' i : res.ι,
      if i ∈ thresholdFinset res n then (0 : ℝ) else (res.lam i) ^ 2)
      atTop (𝓝 0) := by
  classical
  let g : res.ι → ℝ := fun i => (res.lam i) ^ 2
  have hg : Summable g := res.summable_sq
  have hg0 : ∀ i, 0 ≤ g i := fun i => sq_nonneg _
  have hcompl := tendsto_tsum_compl_atTop_zero (G := ℝ) g
  rw [Metric.tendsto_atTop] at hcompl ⊢
  intro ε hε
  obtain ⟨S₀, hS₀⟩ := hcompl ε hε
  let S : Finset res.ι := S₀.filter (fun i => res.lam i ≠ 0)
  -- eventual inclusion S ⊆ thresholdFinset res n
  have hev : ∀ᶠ n : ℕ in atTop, S ⊆ thresholdFinset res n := by
    have hb : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop, i ∈ thresholdFinset res n := by
      intro i hi
      have hne : res.lam i ≠ 0 := (Finset.mem_filter.mp hi).2
      have habs : 0 < |res.lam i| := abs_pos.mpr hne
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hevn : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < |res.lam i| :=
        ht.eventually (Iio_mem_nhds habs)
      filter_upwards [hevn] with n hn
      exact (mem_thresholdFinset res n i).2 hn.le
    have hall := (Finset.eventually_all S
      (p := fun i n => i ∈ thresholdFinset res n)).2 hb
    filter_upwards [hall] with n hn i hi
    exact hn i hi
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have hsub : S ⊆ thresholdFinset res n := hN n hn
  let f : res.ι → ℝ := fun i =>
    if i ∈ thresholdFinset res n then (0 : ℝ) else g i
  let h : res.ι → ℝ := fun i => if i ∉ S₀ then g i else (0 : ℝ)
  have hfh : ∀ i, f i ≤ h i := by
    intro i
    by_cases hiF : i ∈ thresholdFinset res n
    · have hfi : f i = 0 := by
        simp only [f]
        rw [if_pos hiF]
      have hhi : 0 ≤ h i := by
        by_cases hiS0 : i ∈ S₀ <;> simp [h, hiS0, hg0 i]
      rw [hfi]
      exact hhi
    · have hfi : f i = g i := by
        simp only [f]
        rw [if_neg hiF]
      have hgi : g i = 0 ∨ i ∉ S₀ := by
        by_cases hiS0 : i ∈ S₀
        · left
          by_contra hne
          have hne' : res.lam i ≠ 0 := by
            intro h0
            exact hne (by simp [g, h0])
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiS0, hne'⟩
          exact hiF (hsub hiS)
        · right; exact hiS0
      rw [hfi]
      rcases hgi with h0 | hnot
      · rw [h0]
        have hhi : 0 ≤ h i := by
          by_cases hiS0 : i ∈ S₀ <;> simp [h, hiS0, hg0 i]
        exact hhi
      · have hhi : h i = g i := by
          simp only [h]
          rw [if_pos hnot]
        rw [hhi]
  let eF : res.ι → ℝ := fun i => if i ∈ S₀ then g i else (0 : ℝ)
  have heF_sum : Summable eF := by
    refine summable_of_ne_finset_zero (s := S₀) ?_
    intro i hi
    simp [eF, hi]
  have hh_sum : Summable h := by
    refine (hg.sub heF_sum).congr fun i => ?_
    by_cases hi : i ∈ S₀ <;> simp [h, eF, hi, g]
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    by_cases hi : i ∈ thresholdFinset res n
    · have hfi : f i = 0 := by
        simp only [f]
        rw [if_pos hi]
      rw [hfi]
    · have hfi : f i = g i := by
        simp only [f]
        rw [if_neg hi]
      rw [hfi]
      exact hg0 i
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hfh hh_sum
  have hh_tsum : ∑' i : res.ι, h i =
      ∑' a : {i : res.ι // i ∉ S₀}, g a.1 := by
    have hsub_eq : (∑' a : {i : res.ι // i ∉ S₀}, g a.1) =
        ∑' i : res.ι, ({i : res.ι | i ∉ S₀} : Set res.ι).indicator g i :=
      tsum_subtype {i : res.ι | i ∉ S₀} g
    rw [hsub_eq]
    refine tsum_congr fun i => ?_
    by_cases hi : i ∈ S₀
    · have hnot : i ∉ {j : res.ι | j ∉ S₀} := by simpa using hi
      simp [h, Set.indicator, hi, hnot]
    · have hmem : i ∈ {j : res.ι | j ∉ S₀} := hi
      simp [h, Set.indicator, hi, hmem]
  have htsum_le : ∑' i : res.ι, f i ≤
      ∑' a : {i : res.ι // i ∉ S₀}, g a.1 := by
    rw [← hh_tsum]
    exact Summable.tsum_le_tsum hfh hf_sum hh_sum
  have hd := hS₀ S₀ le_rfl
  have hnonneg_sub : 0 ≤ (∑' a : {i : res.ι // i ∉ S₀}, g a.1) :=
    tsum_nonneg fun a => hg0 a.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_sub] at hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg hf_nonneg)]
  exact lt_of_le_of_lt htsum_le hd

lemma norm_toLp_sq_eq_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω hω
  change ⟪(hf.toLp f : Ω → ℝ) ω, (hf.toLp f : Ω → ℝ) ω⟫_ℝ = f ω ^ 2
  rw [hω]
  simp [RCLike.inner_apply, pow_two, mul_comm]

lemma tendsto_integral_sq_of_eLpNorm_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (f n ω) ^ 2 ∂μ) atTop (𝓝 (∫ ω, (g ω) ^ 2 ∂μ)) := by
  have hLp : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := f) hf g hg).2 h
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖ ^ 2) atTop
      (𝓝 (‖hg.toLp g‖ ^ 2)) :=
    hLp.norm.pow 2
  simp_rw [norm_toLp_sq_eq_integral_sq (μ := μ)] at hnorm
  exact hnorm

lemma hsNorm_neg_eq {A : H →L[ℝ] H} (hA : IsHilbertSchmidt A) :
    hsNorm (-A) (RieszChaos.Proofs.hl_isHilbertSchmidt_neg hA) = hsNorm A hA := by
  classical
  let eG : HilbertBasis (hsBasisData A hA).1 ℝ H := hsBasis A hA
  have h1 : hsNorm (-A) (RieszChaos.Proofs.hl_isHilbertSchmidt_neg hA) ^ 2 =
      ∑' i : (hsBasisData A hA).1, ‖(-A) (eG i)‖ ^ 2 :=
    RieszChaos.ProofsB.hsNorm_sq_eq_tsum_basis eG _
  have h2 : hsNorm A hA ^ 2 =
      ∑' i : (hsBasisData A hA).1, ‖A (eG i)‖ ^ 2 :=
    RieszChaos.ProofsB.hsNorm_sq_eq_tsum_basis eG hA
  have h3 : (∑' i : (hsBasisData A hA).1, ‖(-A) (eG i)‖ ^ 2) =
      ∑' i : (hsBasisData A hA).1, ‖A (eG i)‖ ^ 2 := by
    refine tsum_congr fun i => ?_
    simp [norm_neg]
  have hsq : hsNorm (-A) (RieszChaos.Proofs.hl_isHilbertSchmidt_neg hA) ^ 2 =
      hsNorm A hA ^ 2 := by rw [h1, h2, h3]
  nlinarith [hsNorm_nonneg (-A) (RieszChaos.Proofs.hl_isHilbertSchmidt_neg hA),
    hsNorm_nonneg A hA]

lemma hsNorm_sub_truncOp_tendsto_zero {A : H →L[ℝ] H} (res : HasSpectralResolution A) :
    Tendsto (fun n : ℕ => hsNorm (A - truncOp res n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)))
      atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => hsNorm (A - truncOp res n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)) ^ 2)
      atTop (𝓝 0) := by
    simpa only [hsNorm_sub_truncOp_sq res] using tsum_threshold_compl_tendsto_zero res
  have hsqrt := hsq.sqrt
  have hnsq : ∀ n : ℕ, hsNorm (A - truncOp res n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)) =
      Real.sqrt (hsNorm (A - truncOp res n)
        (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
          (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)) ^ 2) := by
    intro n
    rw [Real.sqrt_sq (hsNorm_nonneg _ _)]
  have hfun : (fun n : ℕ => hsNorm (A - truncOp res n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n))) =
      fun n : ℕ => Real.sqrt (hsNorm (A - truncOp res n)
        (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
          (isHilbertSchmidt_of_hasSpectralResolution res) (truncOp_isHilbertSchmidt res n)) ^ 2) :=
    funext hnsq
  rw [hfun]
  simpa using hsqrt

lemma orthonormal_truncFamily {A : H →L[ℝ] H} (res : HasSpectralResolution A) (n : ℕ) :
    Orthonormal ℝ (fun i : ↥(thresholdFinset res n) => res.b i.1) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [orthonormal_iff_ite.mp res.b.orthonormal i.1 j.1]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp [hij, hne]

lemma abs_hsNorm_sub_le {X Y : H →L[ℝ] H} (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) (hXY : IsHilbertSchmidt (X - Y)) :
    |hsNorm X hX - hsNorm Y hY| ≤ hsNorm (X - Y) hXY := by
  classical
  have hYX : IsHilbertSchmidt (Y - X) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_sub hY hX
  have h1sum : IsHilbertSchmidt ((X - Y) + Y) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hXY hY
  have h1 : hsNorm X hX = hsNorm ((X - Y) + Y) h1sum := by
    apply RieszChaos.ProofsB.hsNorm_congr_op _ hX h1sum
    ext x; simp
  have hle1 : hsNorm X hX - hsNorm Y hY ≤ hsNorm (X - Y) hXY := by
    have h := RieszChaos.ProofsB.hsNorm_add_le hXY hY h1sum
    linarith
  have h2sum : IsHilbertSchmidt ((Y - X) + X) :=
    RieszChaos.Proofs.hl_isHilbertSchmidt_add hYX hX
  have h2 : hsNorm Y hY = hsNorm ((Y - X) + X) h2sum := by
    apply RieszChaos.ProofsB.hsNorm_congr_op _ hY h2sum
    ext x; simp
  have hYXeq : hsNorm (Y - X) hYX = hsNorm (X - Y) hXY := by
    have heq : Y - X = -(X - Y) := by ext x; simp
    have hnegHS : IsHilbertSchmidt (-(X - Y)) := by
      rw [← heq]; exact hYX
    have hstep : hsNorm (Y - X) hYX = hsNorm (-(X - Y)) hnegHS :=
      RieszChaos.ProofsB.hsNorm_congr_op heq hYX hnegHS
    rw [hstep]
    rw [hsNorm_neg_eq hXY]
  have hle2 : hsNorm Y hY - hsNorm X hX ≤ hsNorm (X - Y) hXY := by
    have h := RieszChaos.ProofsB.hsNorm_add_le hYX hX h2sum
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith

lemma hsNorm_truncOp_sub_tendsto {A B : H →L[ℝ] H}
    (resA : HasSpectralResolution A) (resB : HasSpectralResolution B)
    (hAB : IsHilbertSchmidt (A - B)) :
    Tendsto (fun n : ℕ => hsNorm (truncOp resA n - truncOp resB n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)))
      atTop (𝓝 (hsNorm (A - B) hAB)) := by
  classical
  have hA := isHilbertSchmidt_of_hasSpectralResolution resA
  have hB := isHilbertSchmidt_of_hasSpectralResolution resB
  have hAnA : ∀ n : ℕ, IsHilbertSchmidt (truncOp resA n - A) := fun n =>
    RieszChaos.Proofs.hl_isHilbertSchmidt_sub
      (truncOp_isHilbertSchmidt resA n) hA
  have hBBn : ∀ n : ℕ, IsHilbertSchmidt (B - truncOp resB n) := fun n =>
    RieszChaos.Proofs.hl_isHilbertSchmidt_sub hB (truncOp_isHilbertSchmidt resB n)
  have htnA : Tendsto (fun n => hsNorm (truncOp resA n - A) (hAnA n)) atTop (𝓝 0) := by
    have h := hsNorm_sub_truncOp_tendsto_zero resA
    have hneg : ∀ n, hsNorm (truncOp resA n - A) (hAnA n) =
        hsNorm (A - truncOp resA n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub hA
            (truncOp_isHilbertSchmidt resA n)) := by
      intro n
      have heq : truncOp resA n - A = -(A - truncOp resA n) := by ext x; simp
      have hnegHS : IsHilbertSchmidt (-(A - truncOp resA n)) := by
        rw [← heq]; exact hAnA n
      have h1 : hsNorm (truncOp resA n - A) (hAnA n) =
          hsNorm (-(A - truncOp resA n)) hnegHS :=
        RieszChaos.ProofsB.hsNorm_congr_op heq (hAnA n) hnegHS
      rw [h1, hsNorm_neg_eq _]
    have hfun : (fun n => hsNorm (truncOp resA n - A) (hAnA n)) =
        fun n => hsNorm (A - truncOp resA n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub hA
            (truncOp_isHilbertSchmidt resA n)) := funext hneg
    rw [hfun]
    exact h
  have hBtB : Tendsto (fun n => hsNorm (B - truncOp resB n) (hBBn n))
      atTop (𝓝 0) := hsNorm_sub_truncOp_tendsto_zero resB
  have herr : Tendsto (fun n => hsNorm
      ((truncOp resA n - A) + (B - truncOp resB n))
      (RieszChaos.Proofs.hl_isHilbertSchmidt_add (hAnA n) (hBBn n)))
      atTop (𝓝 0) := by
    refine squeeze_zero
      (f := fun n => hsNorm ((truncOp resA n - A) + (B - truncOp resB n))
        (RieszChaos.Proofs.hl_isHilbertSchmidt_add (hAnA n) (hBBn n)))
      (g := fun n => hsNorm (truncOp resA n - A) (hAnA n) +
        hsNorm (B - truncOp resB n) (hBBn n))
      (fun n => hsNorm_nonneg _ _) (fun n => ?_) ?_
    · exact RieszChaos.ProofsB.hsNorm_add_le (hAnA n) (hBBn n) _
    · simpa using htnA.add hBtB
  have hdiff_eq : ∀ n : ℕ,
      (truncOp resA n - truncOp resB n) - (A - B) =
        (truncOp resA n - A) + (B - truncOp resB n) := by
    intro n; ext x; simp; abel
  have hbound : ∀ n : ℕ,
      |hsNorm (truncOp resA n - truncOp resB n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
            (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) -
        hsNorm (A - B) hAB| ≤
      hsNorm ((truncOp resA n - A) + (B - truncOp resB n))
        (RieszChaos.Proofs.hl_isHilbertSchmidt_add (hAnA n) (hBBn n)) := by
    intro n
    let hCn : IsHilbertSchmidt (truncOp resA n - truncOp resB n) :=
      RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)
    let hdiff : IsHilbertSchmidt
        ((truncOp resA n - truncOp resB n) - (A - B)) :=
      RieszChaos.Proofs.hl_isHilbertSchmidt_sub hCn hAB
    have h1 := abs_hsNorm_sub_le hCn hAB hdiff
    have h2 : hsNorm ((truncOp resA n - truncOp resB n) - (A - B)) hdiff =
        hsNorm ((truncOp resA n - A) + (B - truncOp resB n))
          (RieszChaos.Proofs.hl_isHilbertSchmidt_add (hAnA n) (hBBn n)) :=
      RieszChaos.ProofsB.hsNorm_congr_op (hdiff_eq n) hdiff _
    rwa [h2] at h1
  have hlimabs : Tendsto (fun n : ℕ =>
      |hsNorm (truncOp resA n - truncOp resB n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
            (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) -
        hsNorm (A - B) hAB|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hbound herr
  have hsub : Tendsto (fun n : ℕ =>
      hsNorm (truncOp resA n - truncOp resB n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
            (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) -
        hsNorm (A - B) hAB) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs, abs_abs] using hlimabs
  have hadd := hsub.add (tendsto_const_nhds (x := hsNorm (A - B) hAB))
  simpa using hadd


end RieszChaos.I1
