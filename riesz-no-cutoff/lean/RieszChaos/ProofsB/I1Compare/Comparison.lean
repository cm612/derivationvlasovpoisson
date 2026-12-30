module

public import RieszChaos.ProofsB.I1Compare.Trunc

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
lemma integral_abs_pow_four_le_of_ae_tendsto
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF_meas : ∀ n, Measurable (F n)) (hG_aesm : AEStronglyMeasurable G μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)))
    {C : ℕ → ℝ} {R : ℝ} (hC : Tendsto C atTop (𝓝 R)) (hR0 : 0 ≤ R)
    (hint : ∀ n, Integrable (fun ω => |F n ω| ^ 4) μ)
    (hbound : ∀ n, ∫ ω, |F n ω| ^ 4 ∂μ ≤ C n) :
    Integrable (fun ω => |G ω| ^ 4) μ ∧
    ∫ ω, |G ω| ^ 4 ∂μ ≤ R := by
  classical
  let G' : Ω → ℝ := hG_aesm.mk G
  have hG'_meas : Measurable G' := hG_aesm.stronglyMeasurable_mk.measurable
  have hG_eq : G =ᵐ[μ] G' := hG_aesm.ae_eq_mk
  have hae' : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G' ω)) := by
    filter_upwards [hae, hG_eq] with ω hω hEq
    simpa [hEq] using hω
  let A : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (|F n ω| ^ 4)
  let B : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (|G' ω| ^ 4)
  have hA_meas : ∀ n, Measurable (A n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (hF_meas n)).pow_const 4)
  have hliminf_eq : ∀ᵐ ω ∂μ, Filter.liminf (fun n => A n ω) atTop = B ω := by
    filter_upwards [hae'] with ω hω
    have hcont : Tendsto (fun n => |F n ω| ^ 4) atTop (𝓝 (|G' ω| ^ 4)) :=
      hω.abs.pow 4
    have hcont2 : Tendsto (fun n => ENNReal.ofReal (|F n ω| ^ 4)) atTop
        (𝓝 (ENNReal.ofReal (|G' ω| ^ 4))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp hcont
    exact hcont2.liminf_eq
  have hfatou : ∫⁻ ω, B ω ∂μ ≤ Filter.liminf (fun n => ∫⁻ ω, A n ω ∂μ) atTop := by
    rw [← lintegral_congr_ae hliminf_eq]
    exact lintegral_liminf_le hA_meas
  have hA_eq : ∀ n, ∫⁻ ω, A n ω ∂μ = ENNReal.ofReal (∫ ω, |F n ω| ^ 4 ∂μ) := by
    intro n
    exact (ofReal_integral_eq_lintegral_ofReal (hint n)
      (Filter.Eventually.of_forall fun ω => by positivity)).symm
  have hliminf_le : Filter.liminf (fun n => ∫⁻ ω, A n ω ∂μ) atTop ≤ ENNReal.ofReal R := by
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro ε hε _
    have hδpos : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
    have hevC : ∀ᶠ n : ℕ in atTop, C n ≤ R + (ε : ℝ) / 2 :=
      hC.eventually (Iic_mem_nhds (by linarith))
    have hu_bound : ∀ᶠ n : ℕ in atTop,
        (∫⁻ ω, A n ω ∂μ) ≤ ENNReal.ofReal (R + (ε : ℝ) / 2) := by
      filter_upwards [hevC] with n hn
      rw [hA_eq n]
      exact ENNReal.ofReal_le_ofReal ((hbound n).trans hn)
    have hfreq : ∃ᶠ n : ℕ in atTop,
        (∫⁻ ω, A n ω ∂μ) ≤ ENNReal.ofReal (R + (ε : ℝ) / 2) :=
      hu_bound.frequently
    have hbdd : IsBoundedUnder (fun x1 x2 : ℝ≥0∞ => x2 ≤ x1) atTop
        (fun n => ∫⁻ ω, A n ω ∂μ) :=
      ⟨0, Filter.Eventually.of_forall fun n => bot_le⟩
    have hle := Filter.liminf_le_of_frequently_le hfreq hbdd
    refine hle.trans ?_
    calc ENNReal.ofReal (R + (ε : ℝ) / 2)
        = ENNReal.ofReal R + ENNReal.ofReal ((ε : ℝ) / 2) :=
          ENNReal.ofReal_add hR0 hδpos.le
      _ ≤ ENNReal.ofReal R + (ε : ℝ≥0∞) := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by
            have hε0 : (0 : ℝ) ≤ (ε : ℝ) := ε.coe_nonneg
            linarith)
  have hB_le : ∫⁻ ω, B ω ∂μ ≤ ENNReal.ofReal R := hfatou.trans hliminf_le
  have hB_ne_top : ∫⁻ ω, B ω ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hB_le
  have hG'_abs_meas : Measurable (fun ω => |G' ω| ^ 4) :=
    (continuous_abs.measurable.comp hG'_meas).pow_const 4
  have hG'_int : Integrable (fun ω => |G' ω| ^ 4) μ := by
    have h := (lintegral_ofReal_ne_top_iff_integrable
      hG'_abs_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by positivity)).1 hB_ne_top
    exact h
  have hG'_bound : ∫ ω, |G' ω| ^ 4 ∂μ ≤ R := by
    have hofReal_le : ENNReal.ofReal (∫ ω, |G' ω| ^ 4 ∂μ) ≤ ENNReal.ofReal R := by
      rw [ofReal_integral_eq_lintegral_ofReal hG'_int
        (Filter.Eventually.of_forall fun ω => by positivity)]
      exact hB_le
    exact (ENNReal.ofReal_le_ofReal_iff hR0).1 hofReal_le
  have hfun_eq : (fun ω => |G ω| ^ 4) =ᵐ[μ] fun ω => |G' ω| ^ 4 := by
    filter_upwards [hG_eq] with ω hω
    rw [hω]
  refine ⟨hG'_int.congr hfun_eq.symm, ?_⟩
  rwa [integral_congr_ae hfun_eq]

lemma integral_abs_pow_four_le_of_eLpNorm_tendsto
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hG_aesm : AEStronglyMeasurable g μ)
    (hf_mem : ∀ n, MemLp (f n) 2 μ) (hg_mem : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0))
    {C : ℕ → ℝ} {R : ℝ} (hC : Tendsto C atTop (𝓝 R)) (hR0 : 0 ≤ R)
    (hf4_int : ∀ n, Integrable (fun ω => |f n ω| ^ 4) μ)
    (hbound : ∀ n, ∫ ω, |f n ω| ^ 4 ∂μ ≤ C n) :
    Integrable (fun ω => |g ω| ^ 4) μ ∧
    ∫ ω, |g ω| ^ 4 ∂μ ≤ R := by
  classical
  have hLp : Tendsto (fun n => (hf_mem n).toLp (f n)) atTop (𝓝 (hg_mem.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (μ := μ) (f := f) hf_mem g hg_mem).2 h
  have hTI : TendstoInMeasure μ
      (fun n => ((hf_mem n).toLp (f n) : Ω → ℝ)) atTop
      (hg_mem.toLp g : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hLp
  obtain ⟨ns, hns_mono, hae_lp⟩ := hTI.exists_seq_tendsto_ae
  have hae_coe : ∀ᵐ ω ∂μ, ∀ i : ℕ,
      ((hf_mem (ns i)).toLp (f (ns i)) : Ω → ℝ) ω = f (ns i) ω :=
    MeasureTheory.ae_all_iff.2 fun i => (hf_mem (ns i)).coeFn_toLp
  have hae_g : (hg_mem.toLp g : Ω → ℝ) =ᵐ[μ] g := hg_mem.coeFn_toLp
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun i => f (ns i) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hae_lp, hae_coe, hae_g] with ω hlp hcoe hgcoeeq
    have hlp' : Tendsto (fun i => ((hf_mem (ns i)).toLp (f (ns i)) : Ω → ℝ) ω)
        atTop (𝓝 ((hg_mem.toLp g : Ω → ℝ) ω)) := hlp
    rw [hgcoeeq] at hlp'
    have hfun : (fun i => ((hf_mem (ns i)).toLp (f (ns i)) : Ω → ℝ) ω) =
        fun i => f (ns i) ω := funext hcoe
    rwa [hfun] at hlp'
  exact integral_abs_pow_four_le_of_ae_tendsto
    (F := fun i => f (ns i)) (G := g) (fun i => hf_meas (ns i)) hG_aesm hae
    (C := fun i => C (ns i))
    (hC.comp hns_mono.tendsto_atTop) hR0
    (fun i => hf4_int (ns i)) (fun i => hbound (ns i))

/-- **Second-chaos comparison, `L²` form.** -/
theorem secondChaos_l2_sub_le
    (hW : IsonormalProcess μ W)
    {A B : H →L[ℝ] H} (resA : HasSpectralResolution A) (resB : HasSpectralResolution B)
    (hAB : IsHilbertSchmidt (A - B)) :
    Integrable (fun ω => (secondChaos resA W μ ω - secondChaos resB W μ ω) ^ 2) μ ∧
    ∫ ω, (secondChaos resA W μ ω - secondChaos resB W μ ω) ^ 2 ∂μ
      ≤ unitSecondChaosSecondMoment * hsNorm (A - B) hAB ^ 2 := by
  classical
  have hMemA : MemLp (secondChaos resA W μ) 2 μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal resA hW).1
  have hMemB : MemLp (secondChaos resB W μ) 2 μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal resB hW).1
  let fA : ℕ → Ω → ℝ := fun n => partialSecondChaos resA W (thresholdFinset resA n)
  let fB : ℕ → Ω → ℝ := fun n => partialSecondChaos resB W (thresholdFinset resB n)
  have hmem_fA : ∀ n, MemLp (fA n) 2 μ := fun n =>
    memLp_partialSecondChaos resA (isSecondChaosL4_of_isonormal resA hW) _
  have hmem_fB : ∀ n, MemLp (fB n) 2 μ := fun n =>
    memLp_partialSecondChaos resB (isSecondChaosL4_of_isonormal resB hW) _
  have hconvA : Tendsto (fun n => eLpNorm (fA n - secondChaos resA W μ) 2 μ)
      atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_partial_threshold resA
      (isSecondChaosLimit_secondChaos_of_isonormal resA hW).2
    simpa [fA, eLpNorm_sub_comm] using h
  have hconvB : Tendsto (fun n => eLpNorm (fB n - secondChaos resB W μ) 2 μ)
      atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_partial_threshold resB
      (isSecondChaosLimit_secondChaos_of_isonormal resB hW).2
    simpa [fB, eLpNorm_sub_comm] using h
  let d : ℕ → Ω → ℝ := fun n => fA n - fB n
  let g : Ω → ℝ := fun ω => secondChaos resA W μ ω - secondChaos resB W μ ω
  have hmem_d : ∀ n, MemLp (d n) 2 μ := fun n => (hmem_fA n).sub (hmem_fB n)
  have hmem_g : MemLp g 2 μ := hMemA.sub hMemB
  have hconv_diff : Tendsto (fun n => eLpNorm (d n - g) 2 μ) atTop (𝓝 0) := by
    have heq : ∀ n, d n - g = (fA n - secondChaos resA W μ) -
        (fB n - secondChaos resB W μ) := by
      intro n; funext ω; simp [d, g]; abel
    have hle : ∀ n, eLpNorm (d n - g) 2 μ ≤
        eLpNorm (fA n - secondChaos resA W μ) 2 μ +
        eLpNorm (fB n - secondChaos resB W μ) 2 μ := by
      intro n
      rw [heq n]
      exact eLpNorm_sub_le (by norm_num)
        (f := fA n - secondChaos resA W μ)
        (g := fB n - secondChaos resB W μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun n => eLpNorm (d n - g) 2 μ)
      (g := fun _ : ℕ => (0 : ℝ≥0∞))
      (h := fun n => eLpNorm (fA n - secondChaos resA W μ) 2 μ +
        eLpNorm (fB n - secondChaos resB W μ) 2 μ)
      (a := 0) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds
    · simpa using hconvA.add hconvB
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact hle n
  have hlim : Tendsto (fun n => ∫ ω, (d n ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (g ω) ^ 2 ∂μ)) :=
    tendsto_integral_sq_of_eLpNorm_tendsto hmem_d hmem_g hconv_diff
  have hN := hsNorm_truncOp_sub_tendsto resA resB hAB
  have hlim_rhs : Tendsto (fun n : ℕ => unitSecondChaosSecondMoment *
      hsNorm (truncOp resA n - truncOp resB n)
        (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
          (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) ^ 2)
      atTop (𝓝 (unitSecondChaosSecondMoment * hsNorm (A - B) hAB ^ 2)) := by
    simpa [mul_comm] using (tendsto_const_nhds (x := unitSecondChaosSecondMoment)).mul (hN.pow 2)
  have hcmp : ∀ n : ℕ, ∫ ω, (d n ω) ^ 2 ∂μ =
      unitSecondChaosSecondMoment * hsNorm (truncOp resA n - truncOp resB n)
        (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
          (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) ^ 2 := by
    intro n
    let FA := thresholdFinset resA n
    let FB := thresholdFinset resB n
    let hCn : IsHilbertSchmidt (truncOp resA n - truncOp resB n) :=
      RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)
    have h := finite_chaos_compare_hsNorm (W := W) (μ := μ) hW
      (fun i : ↥FA => resA.b i.1) (orthonormal_truncFamily resA n)
      (fun i : ↥FA => resA.lam i.1)
      (fun i : ↥FB => resB.b i.1) (orthonormal_truncFamily resB n)
      (fun i : ↥FB => resB.lam i.1) hCn
    have hd_fun : d n = fun ω =>
        finiteChaos W (fun i : ↥FA => resA.b i.1)
          (fun i : ↥FA => resA.lam i.1) ω -
        finiteChaos W (fun i : ↥FB => resB.b i.1)
          (fun i : ↥FB => resB.lam i.1) ω := by
      funext ω
      simp [d, fA, fB, FA, FB, partialSecondChaos_eq_finiteChaos]
    rw [hd_fun]
    exact h.2.1
  have hfun_eq : (fun n : ℕ => ∫ ω, (d n ω) ^ 2 ∂μ) =
      fun n : ℕ => unitSecondChaosSecondMoment *
        hsNorm (truncOp resA n - truncOp resB n)
          (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
            (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)) ^ 2 :=
    funext hcmp
  rw [hfun_eq] at hlim
  have hEq : unitSecondChaosSecondMoment * hsNorm (A - B) hAB ^ 2 =
      ∫ ω, (g ω) ^ 2 ∂μ :=
    tendsto_nhds_unique hlim_rhs hlim
  refine ⟨hmem_g.integrable_sq, ?_⟩
  show (∫ ω, (g ω) ^ 2 ∂μ) ≤ unitSecondChaosSecondMoment * hsNorm (A - B) hAB ^ 2
  rw [hEq]

/-- **Second-chaos comparison, `L⁴` form.** -/
theorem secondChaos_l4_sub_le
    (hW : IsonormalProcess μ W)
    {A B : H →L[ℝ] H} (resA : HasSpectralResolution A) (resB : HasSpectralResolution B)
    (hAB : IsHilbertSchmidt (A - B)) :
    Integrable (fun ω => |secondChaos resA W μ ω - secondChaos resB W μ ω| ^ 4) μ ∧
    ∫ ω, |secondChaos resA W μ ω - secondChaos resB W μ ω| ^ 4 ∂μ
      ≤ secondChaosFourthConst * (hsNorm (A - B) hAB ^ 2) ^ 2 := by
  classical
  have hMemA : MemLp (secondChaos resA W μ) 2 μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal resA hW).1
  have hMemB : MemLp (secondChaos resB W μ) 2 μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal resB hW).1
  let fA : ℕ → Ω → ℝ := fun n => partialSecondChaos resA W (thresholdFinset resA n)
  let fB : ℕ → Ω → ℝ := fun n => partialSecondChaos resB W (thresholdFinset resB n)
  have hmem_fA : ∀ n, MemLp (fA n) 2 μ := fun n =>
    memLp_partialSecondChaos resA (isSecondChaosL4_of_isonormal resA hW) _
  have hmem_fB : ∀ n, MemLp (fB n) 2 μ := fun n =>
    memLp_partialSecondChaos resB (isSecondChaosL4_of_isonormal resB hW) _
  have hconvA : Tendsto (fun n => eLpNorm (fA n - secondChaos resA W μ) 2 μ)
      atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_partial_threshold resA
      (isSecondChaosLimit_secondChaos_of_isonormal resA hW).2
    simpa [fA, eLpNorm_sub_comm] using h
  have hconvB : Tendsto (fun n => eLpNorm (fB n - secondChaos resB W μ) 2 μ)
      atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_partial_threshold resB
      (isSecondChaosLimit_secondChaos_of_isonormal resB hW).2
    simpa [fB, eLpNorm_sub_comm] using h
  let d : ℕ → Ω → ℝ := fun n => fA n - fB n
  let g : Ω → ℝ := fun ω => secondChaos resA W μ ω - secondChaos resB W μ ω
  have hmem_d : ∀ n, MemLp (d n) 2 μ := fun n => (hmem_fA n).sub (hmem_fB n)
  have hmem_g : MemLp g 2 μ := hMemA.sub hMemB
  have hd_meas : ∀ n, Measurable (d n) := by
    intro n
    have h1 : Measurable (partialSecondChaos resA W (thresholdFinset resA n)) :=
      measurable_partialSecondChaos resA (fun i => hW.measurable_coord _) _
    have h2 : Measurable (partialSecondChaos resB W (thresholdFinset resB n)) :=
      measurable_partialSecondChaos resB (fun i => hW.measurable_coord _) _
    exact h1.sub h2
  have hconv_diff : Tendsto (fun n => eLpNorm (d n - g) 2 μ) atTop (𝓝 0) := by
    have heq : ∀ n, d n - g = (fA n - secondChaos resA W μ) -
        (fB n - secondChaos resB W μ) := by
      intro n; funext ω; simp [d, g]; abel
    have hle : ∀ n, eLpNorm (d n - g) 2 μ ≤
        eLpNorm (fA n - secondChaos resA W μ) 2 μ +
        eLpNorm (fB n - secondChaos resB W μ) 2 μ := by
      intro n
      rw [heq n]
      exact eLpNorm_sub_le (by norm_num)
        (f := fA n - secondChaos resA W μ)
        (g := fB n - secondChaos resB W μ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun n => eLpNorm (d n - g) 2 μ)
      (g := fun _ : ℕ => (0 : ℝ≥0∞))
      (h := fun n => eLpNorm (fA n - secondChaos resA W μ) 2 μ +
        eLpNorm (fB n - secondChaos resB W μ) 2 μ)
      (a := 0) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds
    · simpa using hconvA.add hconvB
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact hle n
  let Nseq : ℕ → ℝ := fun n =>
    hsNorm (truncOp resA n - truncOp resB n)
      (RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n))
  let Cseq : ℕ → ℝ := fun n => secondChaosFourthConst * (Nseq n ^ 2) ^ 2
  have hN : Tendsto Nseq atTop (𝓝 (hsNorm (A - B) hAB)) :=
    hsNorm_truncOp_sub_tendsto resA resB hAB
  have hC : Tendsto Cseq atTop
      (𝓝 (secondChaosFourthConst * (hsNorm (A - B) hAB ^ 2) ^ 2)) := by
    have hpow : Tendsto (fun n : ℕ => (Nseq n ^ 2) ^ 2) atTop
        (𝓝 ((hsNorm (A - B) hAB ^ 2) ^ 2)) :=
      (hN.pow 2).pow 2
    simpa [Cseq] using (tendsto_const_nhds (x := secondChaosFourthConst)).mul hpow
  have hcmp4 : ∀ n : ℕ,
      Integrable (fun ω => |d n ω| ^ 4) μ ∧
      ∫ ω, |d n ω| ^ 4 ∂μ ≤ Cseq n := by
    intro n
    let FA := thresholdFinset resA n
    let FB := thresholdFinset resB n
    let hCn : IsHilbertSchmidt (truncOp resA n - truncOp resB n) :=
      RieszChaos.Proofs.hl_isHilbertSchmidt_sub
        (truncOp_isHilbertSchmidt resA n) (truncOp_isHilbertSchmidt resB n)
    have h := finite_chaos_compare_hsNorm (W := W) (μ := μ) hW
      (fun i : ↥FA => resA.b i.1) (orthonormal_truncFamily resA n)
      (fun i : ↥FA => resA.lam i.1)
      (fun i : ↥FB => resB.b i.1) (orthonormal_truncFamily resB n)
      (fun i : ↥FB => resB.lam i.1) hCn
    have hd_fun : d n = fun ω =>
        finiteChaos W (fun i : ↥FA => resA.b i.1)
          (fun i : ↥FA => resA.lam i.1) ω -
        finiteChaos W (fun i : ↥FB => resB.b i.1)
          (fun i : ↥FB => resB.lam i.1) ω := by
      funext ω
      simp [d, fA, fB, FA, FB, partialSecondChaos_eq_finiteChaos]
    have hd_pow : (fun ω => |d n ω| ^ 4) = fun ω =>
        |finiteChaos W (fun i : ↥FA => resA.b i.1)
          (fun i : ↥FA => resA.lam i.1) ω -
        finiteChaos W (fun i : ↥FB => resB.b i.1)
          (fun i : ↥FB => resB.lam i.1) ω| ^ 4 := by
      funext ω; rw [hd_fun]
    constructor
    · rw [hd_pow]; exact h.2.2.1
    · rw [hd_pow]; exact h.2.2.2
  have hR0 : 0 ≤ secondChaosFourthConst * (hsNorm (A - B) hAB ^ 2) ^ 2 :=
    mul_nonneg secondChaosFourthConst_nonneg (sq_nonneg _)
  exact integral_abs_pow_four_le_of_eLpNorm_tendsto
    hd_meas hmem_g.aestronglyMeasurable hmem_d hmem_g hconv_diff
    hC hR0 (fun n => (hcmp4 n).1) (fun n => (hcmp4 n).2)


end RieszChaos.I1
