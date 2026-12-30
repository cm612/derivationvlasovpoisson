module

public import RieszChaos.ProofsB.SoftReverse.SofMoments
public import RieszChaos.ProofsB.Lead.PthFdd
public import RieszChaos.ProofsB.Lead.GauChar
public import RieszChaos.ProofsB.Lead.GauSlut
public import RieszChaos.ProofsB.Lead.GauFdd

/-!
# Finite-dimensional limit of the fluctuation family (`sof_fdd`)

The scaled fluctuations `PKA(A_t)/√ℓ` and `PKA(A_{u/ℓ})` of the forward
input are a family of degenerate pair forms for `pth_family_clt`; the
deterministic means are added by `gau_slutsky_det`.  The limit is the
joint Gaussian law of `gau_charFun`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- The cut-off after which the fluctuation family is used. -/
def sofCut (σ : ℝ) (N₀ : ℕ) (T M : ℝ) (N : ℕ) : Prop :=
  N₀ ≤ N ∧ 1 ≤ softLogScale σ N ∧ M / softLogScale σ N ≤ T

open scoped Classical in
/-- The `ι`-th fluctuation kernel at size `N`: `A_t/√ℓ` on the first block,
`A_{u/ℓ}` on the second block, zero before the cut-off. -/
noncomputable def sofFamily (σ : ℝ) (A : ℕ → ℝ → Phase → Phase → ℝ) (N₀ : ℕ) (T M : ℝ)
    {d k : ℕ} (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (ι : Fin d ⊕ Fin k) (N : ℕ) : Phase → Phase → ℝ :=
  if sofCut σ N₀ T M N then
    Sum.elim (fun i => fun x y => A N (g i).1 x y / Real.sqrt (softLogScale σ N))
      (fun j => A N ((g' j).1 / softLogScale σ N)) ι
  else fun _ _ => 0

/-- The fluctuation vector `ι ↦ PKA(H_ι)(Z)`. -/
noncomputable def sofFluc (σ : ℝ) (A : ℕ → ℝ → Phase → Phase → ℝ) (N₀ : ℕ) (T M : ℝ)
    {d k : ℕ} (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (N : ℕ) (Z : Config N) : Fin d ⊕ Fin k → ℝ :=
  fun ι => pairKernelAverage (sofFamily σ A N₀ T M g g' ι N) Z

/-- The deterministic means `(a_t - ℓβ(t))/√ℓ` and `a_{u/ℓ}`. -/
noncomputable def sofShift (σ : ℝ) (f : ℝ → Phase → ℝ) (a : ℕ → ℝ → ℝ) (T M : ℝ)
    {d k : ℕ} (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (N : ℕ) : Fin d ⊕ Fin k → ℝ :=
  Sum.elim (fun i => (a N (g i).1 - softLogScale σ N * softBeta f (g i).1)
      / Real.sqrt (softLogScale σ N))
    (fun j => a N ((g' j).1 / softLogScale σ N))

/-- Centring is preserved by scaling a kernel by a constant. -/
lemma sof_centred_div {μ : Measure Phase} {P : Phase → Phase → ℝ} (c : ℝ)
    (hP : IsSeparatelyCentredKernel μ P) :
    IsSeparatelyCentredKernel μ (fun z w => P z w / c) := by
  refine ⟨fun z => ?_, fun w => ?_⟩
  · simp only [integral_div, hP.1 z, zero_div]
  · simp only [integral_div, hP.2 w, zero_div]

/-- Both factors scaled by `1/√ℓ`, double integral. -/
lemma sof_cov_scaled_both {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, (a x y / Real.sqrt ℓ) * (b x y / Real.sqrt ℓ) ∂μ ∂μ
      = (∫ x, ∫ y, a x y * b x y ∂μ ∂μ) / ℓ := by
  have h1 : ∀ x, ∫ y, (a x y / Real.sqrt ℓ) * (b x y / Real.sqrt ℓ) ∂μ
      = (∫ y, a x y * b x y ∂μ) / ℓ := by
    intro x
    rw [← integral_div]
    congr 1
    ext y
    rw [div_mul_div_comm, Real.mul_self_sqrt hℓ.le]
  simp only [h1, integral_div]

/-- Left factor scaled, double integral. -/
lemma sof_cov_scaled_left {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, (a x y / Real.sqrt ℓ) * b x y ∂μ ∂μ
      = (∫ x, ∫ y, a x y * b x y ∂μ ∂μ) / Real.sqrt ℓ := by
  have h1 : ∀ x, ∫ y, (a x y / Real.sqrt ℓ) * b x y ∂μ
      = (∫ y, a x y * b x y ∂μ) / Real.sqrt ℓ := by
    intro x
    rw [← integral_div]
    congr 1
    ext y
    rw [div_mul_eq_mul_div]
  simp only [h1, integral_div]

/-- Right factor scaled, double integral. -/
lemma sof_cov_scaled_right {μ : Measure Phase} {ℓ : ℝ} (hℓ : 0 < ℓ) (a b : Phase → Phase → ℝ) :
    ∫ x, ∫ y, a x y * (b x y / Real.sqrt ℓ) ∂μ ∂μ
      = (∫ x, ∫ y, a x y * b x y ∂μ ∂μ) / Real.sqrt ℓ := by
  have h1 : ∀ x, ∫ y, a x y * (b x y / Real.sqrt ℓ) ∂μ
      = (∫ y, a x y * b x y ∂μ) / Real.sqrt ℓ := by
    intro x
    rw [← integral_div]
    congr 1
    ext y
    rw [mul_div_assoc']
  simp only [h1, integral_div]

/-- The covariance `sofCovK` is symmetric in its time arguments. -/
lemma sof_covK_comm (A : ℕ → ℝ → Phase → Phase → ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (t u : ℝ) :
    sofCovK A f N t u = sofCovK A f N u t := by
  unfold sofCovK
  simp only [mul_comm]

/-- The one-particle law at time `0` is a probability measure. -/
lemma sof_vlasov_prob {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) : IsProbabilityMeasure (vlasovMeasure f 0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  apply isProbabilityMeasure_oneParticleMeasure
  · exact hf.classical.integrable 0 h0
  · intro z
    exact le_of_lt (hf.positive z)
  · exact hf.initial_mass_one

/-- `C / d_N = C N^σ` for the cut-off scale. -/
lemma sof_cutoff_inv (σ C : ℝ) (N : ℕ) :
    C / softCutoffScale σ N = C * (N : ℝ) ^ σ := by
  unfold softCutoffScale
  rw [Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]

/-- Pointwise value of the family on the first block, after the cut-off. -/
lemma sof_fam_inl_pt {σ : ℝ} {A : ℕ → ℝ → Phase → Phase → ℝ} {N₀ : ℕ} {T M : ℝ}
    {d k : ℕ} {g : Fin d → softTimeInterval T} {g' : Fin k → softTimeInterval M}
    {N : ℕ} (hN : sofCut σ N₀ T M N) (i : Fin d) (x y : Phase) :
    sofFamily σ A N₀ T M g g' (Sum.inl i) N x y
      = A N (g i).1 x y / Real.sqrt (softLogScale σ N) := by
  unfold sofFamily
  rw [if_pos hN]
  rfl

/-- Pointwise value of the family on the second block, after the cut-off. -/
lemma sof_fam_inr_pt {σ : ℝ} {A : ℕ → ℝ → Phase → Phase → ℝ} {N₀ : ℕ} {T M : ℝ}
    {d k : ℕ} {g : Fin d → softTimeInterval T} {g' : Fin k → softTimeInterval M}
    {N : ℕ} (hN : sofCut σ N₀ T M N) (j : Fin k) (x y : Phase) :
    sofFamily σ A N₀ T M g g' (Sum.inr j) N x y
      = A N ((g' j).1 / softLogScale σ N) x y := by
  unfold sofFamily
  rw [if_pos hN]
  rfl

/-- **Finite-dimensional limit of the fluctuations (`sof_fdd`).**  The approximants
`PKA(A_t)/√ℓ + (a_t - ℓβ)/√ℓ` and `PKA(A_{u/ℓ}) + a_{u/ℓ}` converge in law, jointly
and in finite dimensions, to the Gaussian pair of `L`. -/
theorem sof_fdd {σ T M T0 : ℝ} {f : ℝ → Phase → ℝ} {N₀ : ℕ} {C : ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hTT0 : T ≤ T0) (hT : 0 < T)
    (hσ : 0 < σ) (hσ2 : σ < 1 / 2) (hM : 0 < M) (hC : 0 ≤ C)
    (hTM : ∀ᶠ N : ℕ in atTop, M / softLogScale σ N ≤ T)
    {A : ℕ → ℝ → Phase → Phase → ℝ} {a : ℕ → ℝ → ℝ}
    (hmeas : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, Measurable (Function.uncurry (A N t)))
    (hsymm : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z w, A N t z w = A N t w z)
    (hcent : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T,
      IsSeparatelyCentredKernel (vlasovMeasure f 0) (A N t))
    (hbound : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z w, |A N t z w| ≤ C * (N : ℝ) ^ σ)
    (hrow : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ z,
      ∫ w, (A N t z w) ^ 2 ∂(vlasovMeasure f 0) ≤ C * (1 + t * softLogScale σ N))
    (hcov : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      |∫ z, ∫ w, A N t z w * A N u z w ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        - 4 * softLogScale σ N * softBeta f (min t u)|
        ≤ ε * (1 + min t u * softLogScale σ N))
    (hquart : ∀ N, N₀ ≤ N → ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T,
      ∫ z, ∫ w, (∫ y, A N t z y * A N u y w ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ C * (min t u) ^ 2 * (max t u * softLogScale σ N))
    (hmean_s : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      |a N t - softLogScale σ N * softBeta f t| ≤ ε * Real.sqrt (softLogScale σ N))
    (hmean_l : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0:ℝ) M,
      |a N (u / softLogScale σ N) - softKappa f * u| ≤ ε)
    {d k : ℕ} (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (L : SoftGaussianLimit (softBeta f) (softKappa f) T M) :
    letI : MeasurableSpace L.Ω := L.mΩ
    haveI : IsProbabilityMeasure L.μ := L.prob
    letI : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      fun N => by
        show IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f 0)
        haveI := sof_vlasov_prob hf hT0
        infer_instance
    TendstoInDistribution
      (fun (N : ℕ) (Z : Config N) =>
        ((fun i : Fin d => sofFluc σ A N₀ T M g g' N Z (Sum.inl i)
            + sofShift σ f a T M g g' N (Sum.inl i)),
         (fun j : Fin k => sofFluc σ A N₀ T M g g' N Z (Sum.inr j)
            + sofShift σ f a T M g g' N (Sum.inr j))))
      atTop
      (fun ω => ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))))
      (fun N : ℕ => initialProductLaw (f 0) N) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  haveI hv : IsProbabilityMeasure (vlasovMeasure f 0) := sof_vlasov_prob hf hT0
  haveI hP : ∀ N : ℕ, IsProbabilityMeasure (initialProductLaw (f 0) N) := fun N => by
    show IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure f 0)
    infer_instance
  have hℓ := tendsto_softLogScale_atTop hσ
  have hβm : MonotoneOn (softBeta f) (Icc (0:ℝ) T) := fun x hx y hy hxy =>
    gau_softBeta_monotoneOn hf hT0 ⟨hx.1, hx.2.trans hTT0⟩ ⟨hy.1, hy.2.trans hTT0⟩ hxy
  have hβ0 : ∀ t ∈ Icc (0:ℝ) T, 0 ≤ softBeta f t := by
    intro t ht
    rw [← softBeta_zero f]
    exact hβm ⟨le_rfl, hT.le⟩ ht ht.1
  have hκ : 0 ≤ softKappa f := by
    unfold softKappa
    exact mul_nonneg Real.pi_pos.le (landauCoefficient_nonneg fun x v => (hf.positive (x, v)).le)
  -- the cut: the approximants are used once `sofCut` holds
  have hcut_layer : ∀ N : ℕ, sofCut σ N₀ T M N → ∀ u ∈ Icc (0:ℝ) M,
      u / softLogScale σ N ∈ Icc (0:ℝ) T := by
    intro N hN u hu
    have hpos : 0 < softLogScale σ N := by linarith [hN.2.1]
    exact ⟨div_nonneg hu.1 hpos.le, (div_le_div_of_nonneg_right hu.2 hpos.le).trans hN.2.2⟩
  have hsqrt1 : ∀ N : ℕ, sofCut σ N₀ T M N → 1 ≤ Real.sqrt (softLogScale σ N) := by
    intro N hN
    simpa using Real.sqrt_le_sqrt hN.2.1
  have hmH : ∀ (ι : Fin d ⊕ Fin k) (N : ℕ),
      Measurable (Function.uncurry (sofFamily σ A N₀ T M g g' ι N)) := by
    intro ι N
    unfold sofFamily
    split_ifs with hN
    · cases ι with
      | inl i =>
        simp only [Sum.elim_inl]
        exact (hmeas N hN.1 (g i).1 (g i).2).div_const _
      | inr j =>
        simp only [Sum.elim_inr]
        exact hmeas N hN.1 _ (hcut_layer N hN (g' j).1 (g' j).2)
    · exact measurable_const
  have hsymmH : ∀ (ι : Fin d ⊕ Fin k) (N : ℕ) (x y : Phase),
      sofFamily σ A N₀ T M g g' ι N x y = sofFamily σ A N₀ T M g g' ι N y x := by
    intro ι N x y
    unfold sofFamily
    split_ifs with hN
    · cases ι with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [hsymm N hN.1 _ (g i).2 x y]
      | inr j =>
        simp only [Sum.elim_inr]
        rw [hsymm N hN.1 _ (hcut_layer N hN _ (g' j).2) x y]
    · rfl
  have hcentH : ∀ (ι : Fin d ⊕ Fin k) (N : ℕ),
      IsSeparatelyCentredKernel (vlasovMeasure f 0) (sofFamily σ A N₀ T M g g' ι N) := by
    intro ι N
    unfold sofFamily
    split_ifs with hN
    · cases ι with
      | inl i =>
        simp only [Sum.elim_inl]
        exact sof_centred_div _ (hcent N hN.1 _ (g i).2)
      | inr j =>
        simp only [Sum.elim_inr]
        exact hcent N hN.1 _ (hcut_layer N hN _ (g' j).2)
    · exact ⟨fun z => by simp, fun w => by simp⟩
  have hbH : ∀ (ι : Fin d ⊕ Fin k) (N : ℕ) (x y : Phase),
      |sofFamily σ A N₀ T M g g' ι N x y| ≤ C / softCutoffScale σ N := by
    intro ι N x y
    rw [sof_cutoff_inv]
    unfold sofFamily
    split_ifs with hN
    · have hpos : 0 < softLogScale σ N := by linarith [hN.2.1]
      cases ι with
      | inl i =>
        simp only [Sum.elim_inl]
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hs1 := hsqrt1 N hN
        exact (div_le_self (abs_nonneg _) hs1).trans (hbound N hN.1 _ (g i).2 x y)
      | inr j =>
        simp only [Sum.elim_inr]
        exact hbound N hN.1 _ (hcut_layer N hN _ (g' j).2) x y
    · simp only [abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hℓ1 := hℓ.eventually_ge_atTop 1
  have hrowH : ∀ ι : Fin d ⊕ Fin k, ∀ᶠ N : ℕ in atTop, ∀ x : Phase,
      ∫ y, sofFamily σ A N₀ T M g g' ι N x y ^ 2 ∂(vlasovMeasure f 0)
        ≤ C * (1 + T) + C * (1 + M) := by
    intro ι
    filter_upwards [eventually_ge_atTop N₀, hℓ1, hTM] with N hN hge1 hTMN
    have hcut : sofCut σ N₀ T M N := ⟨hN, hge1, hTMN⟩
    have hpos : 0 < softLogScale σ N := by linarith
    intro x
    unfold sofFamily
    rw [if_pos hcut]
    cases ι with
    | inl i =>
      simp only [Sum.elim_inl, div_pow, integral_div, Real.sq_sqrt hpos.le]
      have hr := hrow N hN (g i).1 (g i).2 x
      have ht := (g i).2
      calc (∫ y, A N (g i).1 x y ^ 2 ∂(vlasovMeasure f 0)) / softLogScale σ N
          ≤ C * (1 + (g i).1 * softLogScale σ N) / softLogScale σ N :=
            div_le_div_of_nonneg_right hr hpos.le
        _ = C / softLogScale σ N + C * (g i).1 := by field_simp
        _ ≤ C * (1 + T) + C * (1 + M) := by
            have h1 : C / softLogScale σ N ≤ C := div_le_self hC hge1
            have h2 : C * (g i).1 ≤ C * T := mul_le_mul_of_nonneg_left ht.2 hC
            nlinarith [mul_nonneg hC hM.le]
    | inr j =>
      simp only [Sum.elim_inr]
      have hmem := hcut_layer N hcut (g' j).1 (g' j).2
      have hr := hrow N hN _ hmem x
      have hu := (g' j).2
      calc ∫ y, A N ((g' j).1 / softLogScale σ N) x y ^ 2 ∂(vlasovMeasure f 0)
          ≤ C * (1 + (g' j).1 / softLogScale σ N * softLogScale σ N) := hr
        _ = C * (1 + (g' j).1) := by field_simp
        _ ≤ C * (1 + T) + C * (1 + M) := by
            have h2 : (g' j).1 ≤ M := hu.2
            nlinarith [mul_nonneg hC hM.le, mul_nonneg hC hT.le]
  have hcutev : ∀ᶠ N : ℕ in atTop, sofCut σ N₀ T M N := by
    filter_upwards [eventually_ge_atTop N₀, hℓ1, hTM] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hposN : ∀ N : ℕ, sofCut σ N₀ T M N → 0 < softLogScale σ N :=
    fun N hN => by linarith [hN.2.1]
  have hcovH : ∀ i j : Fin d ⊕ Fin k,
      Tendsto (fun N : ℕ => ∫ x, ∫ y, sofFamily σ A N₀ T M g g' i N x y
        * sofFamily σ A N₀ T M g g' j N x y ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
        atTop (𝓝 (gauC (softBeta f) (softKappa f) g g' i j)) := by
    intro i j
    rcases i with i | i1 <;> rcases j with i2 | j2
    · refine (sof_cov_fixed hσ hcov (g i).2 (g i2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      unfold sofCovK
      simp only [sof_fam_inl_pt hN]
      rw [sof_cov_scaled_both (hposN N hN)]
    · refine (sof_cov_cross hf hT0 hσ hM hTM hcov (g i).2 (g' j2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      unfold sofCovK
      simp only [sof_fam_inl_pt hN, sof_fam_inr_pt hN]
      rw [sof_cov_scaled_left (hposN N hN)]
    · refine (sof_cov_cross hf hT0 hσ hM hTM hcov (g i2).2 (g' i1).2).congr' ?_
      filter_upwards [hcutev] with N hN
      rw [sof_covK_comm]
      unfold sofCovK
      simp only [sof_fam_inl_pt hN, sof_fam_inr_pt hN]
      rw [sof_cov_scaled_right (hposN N hN)]
    · refine (sof_cov_layer hf hT0 hσ hM hTM hcov (g' i1).2 (g' j2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      unfold sofCovK
      simp only [sof_fam_inr_pt hN]
  have hGH : ∀ i j : Fin d ⊕ Fin k,
      Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, sofFamily σ A N₀ T M g g' i N x w
        * sofFamily σ A N₀ T M g g' j N w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
    intro i j
    rcases i with i | i1 <;> rcases j with i2 | j2
    · refine (sof_hG_tt hσ hC hquart (g i).2 (g i2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      simp only [sof_fam_inl_pt hN]
    · refine (sof_hG_tu hσ hC hTM hquart (g i).2 (g' j2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      simp only [sof_fam_inl_pt hN, sof_fam_inr_pt hN]
    · refine (sof_hG_ut hσ hC hTM hquart (g i2).2 (g' i1).2).congr' ?_
      filter_upwards [hcutev] with N hN
      simp only [sof_fam_inl_pt hN, sof_fam_inr_pt hN]
    · refine (sof_hG_uu hσ hC hTM hquart (g' i1).2 (g' j2).2).congr' ?_
      filter_upwards [hcutev] with N hN
      simp only [sof_fam_inr_pt hN]
  have hL : Tendsto (fun N : ℕ => (C / softCutoffScale σ N) ^ 2 / N) atTop (𝓝 0) :=
    gau_L_tendsto hσ hσ2
  have hX : TendstoInDistribution
      (fun (N : ℕ) (Z : Config N) => sofFluc σ A N₀ T M g g' N Z)
      atTop (fun ω => gauY L g g' ω) (fun N : ℕ => Measure.pi fun _ : Fin N => vlasovMeasure f 0)
      L.μ :=
    pth_family_clt (sofFamily σ A N₀ T M g g') (fun N => C / softCutoffScale σ N)
      (gauC (softBeta f) (softKappa f) g g') (C * (1 + T) + C * (1 + M))
      hmH hsymmH hcentH hbH hrowH hcovH hGH hL (fun ω => gauY L g g' ω) (gauY_aemeasurable L g g')
      (fun ξ => gau_charFun L hβ0 hβm hκ g g' ξ)
  have hS : Tendsto (fun N : ℕ => sofShift σ f a T M g g' N) atTop
      (𝓝 (Sum.elim (fun _ => (0:ℝ)) (fun j => softKappa f * (g' j).1))) := by
    refine tendsto_pi_nhds.2 fun s => ?_
    rcases s with i | j
    · refine gau_tendsto_of_abs _ _ fun ε hε => ?_
      filter_upwards [hmean_s ε hε, hcutev] with N hN hcut
      have hsp : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.2 (hposN N hcut)
      simp only [sofShift, Sum.elim_inl, sub_zero]
      rw [abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
      exact hN (g i).1 (g i).2
    · refine gau_tendsto_of_abs _ _ fun ε hε => ?_
      filter_upwards [hmean_l ε hε] with N hN
      simp only [sofShift, Sum.elim_inr]
      exact hN _ (g' j).2
  have hXl := gau_slutsky_det hX _ _ hS
  have hφc : Continuous (fun v : Fin d ⊕ Fin k → ℝ =>
      ((fun i => v (Sum.inl i)), (fun j => v (Sum.inr j)))) := by
    fun_prop
  have hY2 := hXl.continuous_comp hφc
  have hlimω : ∀ ω, (fun v : Fin d ⊕ Fin k → ℝ =>
      ((fun i => v (Sum.inl i)), (fun j => v (Sum.inr j))))
      (gauY L g g' ω + Sum.elim (fun _ => (0:ℝ)) (fun j => softKappa f * (g' j).1)) =
      ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))) := by
    intro ω
    simp [gauY]
  exact TendstoInDistribution.congr (fun _ => Filter.EventuallyEq.refl _ _)
    (ae_of_all _ fun ω => hlimω ω) hY2

end RieszChaos.ProofsB
