module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.CoarseRowsKernel
public import ChaosF.Section6.Proofs.CoarseFirstRows
public import RepulsiveChaos.Infra.Product.P2
public import ChaosF.Section3.Proofs.SparseCells

/-! # Omission estimates for the capped light-edge rows -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset S6 S7
open scoped ENNReal

private noncomputable def arr_light_kernel (F : Pred) (N : ℕ) (s : ℝ) (z w : Phase) : ℝ :=
  min 1 (coarseB F N s z w / scTau N^2)

private lemma arr_light_kernel_bounds (F : Pred) (N : ℕ) (s : ℝ) (z w : Phase) :
    0 ≤ arr_light_kernel F N s z w ∧ arr_light_kernel F N s z w ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (coarseB_nonneg F N s z w) (sq_nonneg _)), min_le_left _ _⟩

private lemma arr_light_log {N : ℕ} (hN : 2 ≤ N) :
    Real.logb 2 (1 / scRf N) + 2 ≤ 4 * logScale N := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn₀ _
  have hinv : (N : ℝ)⁻¹ ≤ scRf N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hrat : 1 / scRf N ≤ (N : ℝ) := by
    apply (div_le_iff₀ hR).mpr
    have hh := (inv_le_iff_one_le_mul₀ hn₀).mp hinv
    exact mul_comm (scRf N) (N : ℝ) ▸ hh
  have hlog := (Real.log_le_log (div_pos one_pos hR) hrat).trans
    (Real.log_le_log hn₀ (show (N : ℝ) ≤ 2 * N by linarith))
  have hL := st_logScale_one hN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hh : Real.logb 2 (1 / scRf N) ≤ 2 * logScale N := by
    rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    have hm := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * logScale N by linarith)
    change Real.log (1 / scRf N) ≤ logScale N at hlog
    linarith
  linarith

private lemma arr_light_mean {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s)
    (z : Phase) :
    (∫⁻ w, ENNReal.ofReal (arr_light_kernel F N s z w) ∂μ) ≤
      ENNReal.ofReal ((32 * coarseMassK (max Cf 0) cf + 1) * logScale N / (N : ℝ)) := by
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from (by decide : 0 < 2).trans_le h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hC : 0 ≤ coarseMassK Cf cf := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
  have hL := st_logScale_one h.two
  have hmean := coarseB_mean s P Bs T pad Cf cf h hpad μ 1 zero_le_one hμ z
  let A := 8*1*coarseMassK Cf cf*(Real.logb 2 (1/scRf N)+2)+1
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((scTau N^2)⁻¹) * ENNReal.ofReal (coarseB F N s z w) ∂μ := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (arr_light_kernel F N s z w) ≤
        ENNReal.ofReal ((scTau N^2)⁻¹) * ENNReal.ofReal (coarseB F N s z w)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg (scTau N))), inv_mul_eq_div]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ENNReal.ofReal ((scTau N^2)⁻¹) * ∫⁻ w, ENNReal.ofReal (coarseB F N s z w) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((scTau N^2)⁻¹) * ENNReal.ofReal (charge N * scTau N^2 * A) := by gcongr
    _ = ENNReal.ofReal (charge N * A) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg (scTau N)))]
      congr 1
      field_simp [hτ.ne']
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      have hA : A ≤ (32 * coarseMassK (max Cf 0) cf + 1) * logScale N := by
        unfold A
        rw [max_eq_left h.env.data.C_pos.le]
        nlinarith only [mul_le_mul_of_nonneg_left (arr_light_log h.two) hC, hL]
      unfold charge
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hA hn₀.le)

private lemma arr_light_fiber (U : Phase → Phase → ℝ)
    (hU : Measurable (Function.uncurry U)) (z : Phase) : Measurable (U z) :=
  hU.comp (measurable_const.prodMk measurable_id)

private lemma arr_light_mean_real {F : Pred} {N : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hm : Measurable (Function.uncurry (arr_light_kernel F N s)))
    (M : ℝ) (hM : 0 ≤ M) (z : Phase)
    (hbound : (∫⁻ w, ENNReal.ofReal (arr_light_kernel F N s z w) ∂μ) ≤
      ENNReal.ofReal (M * logScale N / (N : ℝ))) :
    (N : ℝ) * (∫ w, arr_light_kernel F N s z w ∂μ) ≤ M * RepulsiveChaos.logScale N ^ 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from (by decide : 0 < 2).trans_le hN)
  have hmeas := arr_light_fiber (arr_light_kernel F N s) hm z
  have hInt : Integrable (arr_light_kernel F N s z) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun w => by
        simpa [Real.norm_of_nonneg (arr_light_kernel_bounds F N s z w).1] using
          (arr_light_kernel_bounds F N s z w).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun w => (arr_light_kernel_bounds F N s z w).1)] at hbound
  have hlog₀ : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have h' := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (mul_nonneg hM hlog₀) hn.le)).mp hbound
  rw [pow_one, mul_comm (N : ℝ)]
  exact (le_div_iff₀ hn).mp h'

theorem arr_light_rows (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ Λ _ _ S =>
      ∀ i ∈ S, ∑ k ∈ S.erase i, min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau L.nn ^ 2) ≤ Λ := by
  classical
  intro Cl ml Ct mt
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,fun F N L b hN h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨Np, hp⟩ := coarse_large_scales pad Cf hpad
  let M := 32 * coarseMassK (max Cf 0) cf + 1
  have hM : 0 < M := by
    have hh := coarseMassK_nonneg (max Cf 0) cf (le_max_right _ _)
    unfold M
    positivity
  obtain ⟨C, hC, m, N₀, ho⟩ := RepulsiveChaos.omit_rows_proof (α := Phase)
    (100315*eta) a M 1 (by norm_num [eta]) ha hM
  refine ⟨C, 1, hC, one_pos, m, Np + N₀, ?_⟩
  intro F N L b hN hsetup _
  let s := L.I.from' b
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hpos := hsetup.env.data.pad_pos
    exact ⟨by linarith [hsetup.ok.start, hsetup.mem.1], by linarith [hsetup.ok.stop,hsetup.mem.2]⟩
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hsetup.env.data.toDensData s hs).1
  have hτ := (hp N (by omega) hsetup.two).1
  have hm : Measurable (Function.uncurry (arr_light_kernel F N s)) :=
    measurable_const.min ((coarseBC_meas s P Bs T pad Cf cf hsetup hτ).1.div_const _)
  have hmean (z : Phase) :=
    arr_light_mean_real hsetup.two μ hm M hM.le z
      (arr_light_mean s P Bs T pad Cf cf hsetup hτ μ (by simp [μ]) z)
  obtain ⟨D, _, G, hG, hGprob, hD⟩ := ho N (by omega) hsetup.two μ (arr_light_kernel F N s) hm
    (arr_light_kernel_bounds F N s) hmean
  have hsample : SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G :=
    ⟨hG, by simpa only [one_mul, likelihoodScale] using hGprob⟩
  refine ⟨G, hsample, ?_⟩
  intro Z hZ S₀ _ _
  obtain ⟨hcard, hrow⟩ := hD Z hZ
  refine ⟨D Z, ?_, ?_⟩
  · unfold likelihoodScale logScale
    simpa only [mul_right_comm C] using hcard
  · intro S hS i hi
    have hsub : S.erase i ⊆ univ.filter (fun j => j ≠ i ∧ j ∉ D Z) := by
      intro j hj
      obtain ⟨hne, hjS⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_univ _, hne, (mem_sdiff.mp (hS hjS)).2⟩
    refine (sum_le_sum fun k _ => ?_).trans
      ((sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (arr_light_kernel_bounds F N s (Z i) (Z j)).1)).trans
        (hrow i))
    change min 1 (Tw F L b Z (Icc F.α F.θ) i k / scTau N^2) ≤ arr_light_kernel F N s (Z i) (Z k)
    unfold Tw arr_light_kernel
    rw [coarseB_eq]
    exact min_le_min le_rfl (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

end ChaosF.Proofs
