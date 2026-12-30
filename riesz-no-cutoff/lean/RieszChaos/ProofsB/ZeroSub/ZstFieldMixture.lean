module

public import RieszChaos.ProofsB.ZeroSub.ZstField
public import RieszChaos.ProofsB.ZeroSub.ZstFieldAlgebra
public import RieszChaos.ProofsB.ZeroSub.ZstRowField
public import RieszChaos.ProofsB.ZeroSub.ZstProjectionChange
public import RieszChaos.ProofsB.ZeroSub.ZstMixture

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

private theorem zst_col_sub {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K E : Phase → Pos} {R B : ℝ} (hK : Measurable K) (hE : Measurable E)
    (hKB : Integrable (fun x => ‖K x‖) μ ∧ (∫ x, ‖K x‖ ∂μ) ≤ R)
    (hEB : ∀ x, ‖E x‖ ≤ B) :
    Integrable (fun x => ‖K x - E x‖) μ ∧ (∫ x, ‖K x - E x‖ ∂μ) ≤ R + B := by
  have hi : Integrable (fun x => ‖K x‖ + B) μ := hKB.1.add (integrable_const B)
  have hb (x : Phase) : ‖K x - E x‖ ≤ ‖K x‖ + B :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hEB x))
  have hi' : Integrable (fun x => ‖K x - E x‖) μ :=
    hi.mono' (hK.sub hE).norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [norm_norm] using hb x)
  refine ⟨hi', (integral_mono hi' hi hb).trans ?_⟩
  rw [integral_add hKB.1 (integrable_const B), integral_const, probReal_univ, one_smul]
  exact add_le_add hKB.2 le_rfl

private theorem zst_mix_col {μ ν : Measure Phase}
    {a : Phase → ℝ} {η R : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hμ : Integrable a μ ∧ (∫ x, a x ∂μ) ≤ R)
    (hν : Integrable a ν ∧ (∫ x, a x ∂ν) ≤ R) :
    let ρ := ENNReal.ofReal (1 - η) • μ + ENNReal.ofReal η • ν
    Integrable a ρ ∧ (∫ x, a x ∂ρ) ≤ R := by
  intro ρ
  have h₁ := hμ.1.smul_measure (c := ENNReal.ofReal (1 - η)) ENNReal.ofReal_ne_top
  have h₂ := hν.1.smul_measure (c := ENNReal.ofReal η) ENNReal.ofReal_ne_top
  refine ⟨h₁.add_measure h₂, ?_⟩
  unfold ρ
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hη'), ENNReal.toReal_ofReal hη, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hμ.2 (sub_nonneg.mpr hη'))
    (mul_le_mul_of_nonneg_left hν.2 hη)).trans_eq (by ring)

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zst_field_mixture (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f) {g : Phase → ℝ} (hg : ZlgEnvelope f g)
    (D : LinearisedData α T f) (S : ∀ n : ℕ, ℝ → Config n → Config n)
    (hS : ∀ n, IsRieszParticleFlow α (S n)) :
    ZsbStoppedField D (zsbF (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) hf g) S := by
  let hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have hα2 : α ≤ 2 := hm.trans (by rw [maxSubcriticalAlpha_eq]; norm_num)
  let F := zsbF hα hf g
  let H := zsb_family hα hf hg
  let G := zlgG hα hf g
  obtain ⟨C₁, hC₁, hK₁⟩ := zst_kernel_col_uniform hf.schwartz hα
  obtain ⟨C₂, hC₂, hK₂⟩ := zst_kernel_col_uniform (zsb_G_schwartz hα hf hg) hα
  obtain ⟨E₀, hE₀, hEref⟩ := fc_field_bounded hf hα D.frame
  obtain ⟨E₁, hE₁, hEmix⟩ := H.field
  obtain ⟨L, hL, hδ⟩ := zlg_field hα hf hg
  let E := E₀ + E₁
  let C := C₁ + C₂ + E
  have hE : 0 ≤ E := by unfold E; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨M, hM, hw⟩ := zst_pair_weight hα hα2 H (C := E + C) (by positivity)
  apply zst_stopped_of_sweeps hf H hS
  intro φ
  obtain ⟨ψ, hψ⟩ := zst_canonical_adjoint h1 hm hf D φ
  obtain ⟨A⟩ := zst_adjoint_curve hf D h1 hm φ ψ hψ
  refine ⟨ψ, zst_field_sweeps_of_pairs H ?_⟩
  let R := L + (A.B * L + 2 * (A.B * C))
  let B := A.B + A.B * C
  have hB : 0 ≤ B := add_nonneg A.nonneg (mul_nonneg A.nonneg hC)
  have hR : 0 ≤ R := by unfold R; positivity [A.nonneg]
  refine ⟨A.B * M, B + B * E + R + B * R, mul_nonneg A.nonneg hM, by positivity,
    fun n hn => ⟨zstFieldSweep A hS n, fun z _ t => zst_field_endpoints A hf hS n z t, ?_⟩⟩
  intro s hs
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval ⟨hs.1.le, hs.2.le⟩
  have hn' : 1 ≤ n := hn
  let ρ := F n
  let μ := vlasovMeasure ρ s
  let μ₀ := vlasovMeasure f s
  let μg := vlasovMeasure G s
  let η := zovEta n
  let U := rieszField α f s
  let V := rieszField α ρ s
  let K (y x : Phase) := rieszKernel α (x.1 - y.1)
  let J (t : ℝ) (x y : Phase) := A.g t s x (linearisedForceKernel α ρ s x y) +
    zstRowProjection A ρ s t y
  haveI : IsProbabilityMeasure μ := zer_oneParticle_isProb _ (H.prob n s hs')
  haveI : IsProbabilityMeasure μ₀ :=
    D.frame.isProbabilityMeasure_vlasovMeasure hf.isProbabilityMeasure_vlasovMeasure_zero hs'
  haveI : IsProbabilityMeasure μg :=
    zer_oneParticle_isProb _ ⟨fun z => (zlgG_pos hα hf hg s z).le, zlgG_integral hα hf hg hs'⟩
  have hη : 0 ≤ η := zovEta_nonneg n
  have hη' : η ≤ 1 := le_trans (zovEta_le_half n) (by norm_num)
  have hμ : μ = ENNReal.ofReal (1 - η) • μ₀ + ENNReal.ofReal η • μg :=
    zst_mixture_measure hα hf hg n hs'
  have hUm : Measurable U := fc_field_measurable hf hs'
  have hVm : Measurable V := H.field_meas n hn' s hs'
  have hUb (x : Pos) : ‖U x‖ ≤ E := (hEref s hs' x).trans (le_add_of_nonneg_right hE₁)
  have hVb (x : Pos) : ‖V x‖ ≤ E := (hEmix n hn' s hs' x).1.trans (le_add_of_nonneg_left hE₀)
  have hK (y : Phase) : Measurable (K y) :=
    (Proofs.pr_rieszKernel_measurable α).comp (measurable_fst.sub_const _)
  have hcol {W : Pos → Pos} (hWm : Measurable W) (hW : ∀ x, ‖W x‖ ≤ E) (y : Phase) :
      (Integrable (fun x => ‖K y x - W x.1‖) μ₀ ∧ (∫ x, ‖K y x - W x.1‖ ∂μ₀) ≤ C) ∧
      (Integrable (fun x => ‖K y x - W x.1‖) μg ∧ (∫ x, ‖K y x - W x.1‖ ∂μg) ≤ C) := by
    obtain ⟨hi₀, hI₀⟩ := zst_col_sub (hK y) (hWm.comp measurable_fst) (hK₁ s hs' y.1)
      (fun x => hW x.1)
    obtain ⟨hig, hIg⟩ := zst_col_sub (hK y) (hWm.comp measurable_fst) (hK₂ s hs' y.1)
      (fun x => hW x.1)
    exact ⟨⟨hi₀, hI₀.trans (by unfold C; linarith)⟩, ⟨hig, hIg.trans (by unfold C; linarith)⟩⟩
  have hcol' (y : Phase) :
      Integrable (fun x => ‖linearisedForceKernel α ρ s x y‖) μ ∧
      (∫ x, ‖linearisedForceKernel α ρ s x y‖ ∂μ) ≤ C := by
    change Integrable (fun x => ‖K y x - V x.1‖) μ ∧ (∫ x, ‖K y x - V x.1‖ ∂μ) ≤ C
    rw [hμ]
    exact zst_mix_col hη hη' (hcol hVm hVb y).1 (hcol hVm hVb y).2
  have hrow (x : Phase) := zst_force_row_zero hα (zsb_slice hα hf hg hn') hs' x
  obtain ⟨hd, hJ⟩ := zst_row_field hf.hT A ρ hs hC hE hM hVm hVb hcol' hrow (hw n hn' s hs')
  refine ⟨J, hJ, fun z _ t _ => ?_⟩
  have hηN : η ≤ (n : ℝ)⁻¹ := by
    calc
      _ ≤ (n : ℝ)^(-2 : ℝ) := zovEta_le_pow n
      _ ≤ (n : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (by norm_num)
      _ = _ := Real.rpow_neg_one _
  have hVU (x : Pos) : ‖V x - U x‖ ≤ L * η :=
    hδ η ⟨zovEta_pos hn', hη'⟩ s hs' x
  have hUV (x : Pos) : ‖U x - V x‖ ≤ η * L := by
    simpa only [norm_sub_rev, mul_comm] using hVU x
  have hcd (y : Phase) : |A.c t s y - zstRowProjection A ρ s t y| ≤ (n : ℝ)⁻¹ * R := by
    rw [A.projection s hs t t.2 y]
    unfold zstRowProjection
    change |-(∫ x, A.g t s x (K y x - U x.1) ∂μ₀) -
        -(∫ x, A.g t s x (K y x - V x.1) ∂μ)| ≤ _
    rw [hμ]
    have h := zst_first_projection_change μ₀ μg hη hη' (K y) (U ∘ Prod.fst) (V ∘ Prod.fst)
      (hK y) (hUm.comp measurable_fst) (hVm.comp measurable_fst) (A.g t s)
      (A.meas s hs t t.2).1 A.nonneg (fun x => (A.bound s hs t t.2 x).1) (fun x => hUV x.1)
      (hcol hUm hUb y).1.1 (hcol hUm hUb y).2.1 (hcol hUm hUb y).1.2 (hcol hUm hUb y).2.2
    refine h.trans ((mul_le_mul_of_nonneg_right hηN (by positivity [A.nonneg])).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
    unfold R
    change A.B * L + 2 * (A.B * C) ≤ L + (A.B * L + 2 * (A.B * C))
    exact le_add_of_nonneg_left hL
  have hdiff (x : Pos) : ‖V x - U x‖ ≤ (n : ℝ)⁻¹ * R := by
    refine (hVU x).trans ((by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right hηN hL : L * η ≤ (n : ℝ)⁻¹ * L).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
    unfold R
    exact le_add_of_nonneg_right (by positivity [A.nonneg])
  exact zst_field_algebra_change α f ρ s (A.g t s) (A.c t s) (zstRowProjection A ρ s t)
    hn (S n s z) hB (fun x => ((A.bound s hs t t.2 x).1).trans (le_add_of_nonneg_right
      (mul_nonneg A.nonneg hC))) (fun x => (hd t t.2 x).trans (le_add_of_nonneg_left A.nonneg))
    hVb hdiff hcd

#print axioms zst_field_mixture

end RieszChaos.ProofsB
