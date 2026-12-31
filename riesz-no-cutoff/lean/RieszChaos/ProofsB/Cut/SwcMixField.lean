module

public import RieszChaos.ProofsB.Cut.SwcMixForceMoment
public import RieszChaos.ProofsB.Cut.CoulMixtureBare

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal

theorem cut_swc_mix_affine_slice (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (N : ℕ) {s : ℝ}
    (hs : s ∈ profileTimeInterval D.T) :
    D.F N s = fun z => (1-2*cut_mix_rate N)*D.g s z+2*cut_mix_rate N*D.F 1 s z := by
  obtain ⟨G,_,_,_,_,_,_,_,H⟩ := hm.mixture
  have h₁ : cut_mix_rate 1 = 1/2 := by simp [cut_mix_rate] <;> norm_num
  funext z
  have h := H 1 s z hs
  change D.F 1 s z = (1-cut_mix_rate 1)*D.g s z+cut_mix_rate 1*G (D.flow.Φ 0 s z) at h
  rw [h,h₁]
  rw [H N s z hs]
  change (1-cut_mix_rate N)*D.g s z+cut_mix_rate N*G (D.flow.Φ 0 s z) = _
  ring

theorem cut_swc_mix_kernel_row (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal ‖rieszKernel D.α (x-position z)‖ ∂vlasovMeasure (D.F N) s)
        ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,H⟩ := cut_swc_mix_kin_bound D hm
  refine ⟨C+1,by positivity,?_⟩
  intro N hN s hs x
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let q := fun z : Phase => ENNReal.ofReal ‖ind_Kin D.α 1 (x-position z)‖
  have hq : Measurable q := by
    have hK : Measurable (fun z : Phase => rieszKernel D.α (x-position z)) :=
      (pr_rieszKernel_measurable _).comp (measurable_const.sub measurable_fst)
    exact (hK.ite (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const)
      measurable_const).norm.ennreal_ofReal
  calc
    _ ≤ ∫⁻ z, q z+1 ∂μ := by
      apply lintegral_mono
      intro z
      let y := x-position z
      by_cases hy : ‖y‖ ≤ 1
      · change ENNReal.ofReal ‖rieszKernel D.α y‖ ≤ ENNReal.ofReal ‖ind_Kin D.α 1 y‖ + 1
        simp [ind_Kin,hy]
      · apply le_add_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((pr_norm_riesz_le D.hα y).trans
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hy) (by linarith [D.hα.1])))
    _ = (∫⁻ z, q z ∂μ)+1 := by rw [lintegral_add_left hq]; simp
    _ ≤ ENNReal.ofReal C + 1 := add_le_add (by
      simpa only [q,Real.one_rpow,mul_one] using H N hN s hs 1 zero_lt_one x) le_rfl
    _ = _ := by rw [ENNReal.ofReal_add hC zero_le_one,ENNReal.ofReal_one]

set_option maxHeartbeats 600000 in
theorem cut_swc_mix_field_shift (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C E : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      let M := ∫ z : Phase, rieszKernel D.α (x-position z) ∂vlasovMeasure (D.F N) s
      ‖M‖ ≤ C ∧ ‖M-rieszField D.α D.g s x‖ ≤ E*(N:ℝ)^(-2:ℝ) := by
  obtain ⟨C,hC,H⟩ := cut_swc_mix_kernel_row D hm
  obtain ⟨B,hB,Hg⟩ := (cut_path_trial D).field_boundedLipschitz.bounded
  obtain ⟨A,hA,Hf⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨A₀,hA₀,Hg₀⟩ := hm.schwartz.bound 0 8
  refine ⟨C,2*(C+B),hC,by positivity,?_⟩
  intro N hN s hs x M
  have ht := profileTimeInterval_subset hs
  let K := fun z : Phase => rieszKernel D.α (x-position z)
  have hG (z : Phase) : D.g s z ≤ A₀*japaneseBracket z^(-(8:ℝ)) := by
    have hh := Hg₀ s ht z
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hm.nonnegative s ht z)] at hh
    rw [show (-8:ℝ) = -((8:ℕ):ℝ) by norm_num,Real.rpow_neg (japaneseBracket_pos z).le,
      Real.rpow_natCast,← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) _)).2
    rwa [mul_comm]
  have hgi := cut_slice_riesz_row D.hα (hm.schwartz.contDiff s ht).continuous.measurable
    (hm.nonnegative s ht) hA₀ hG x
  have hFi (n : ℕ) (hn : 1 ≤ n) := cut_slice_riesz_row D.hα (D.meas n hn s ht)
      (fun z => (Hf n s ht z).1) hA (fun z => (Hf n s ht z).2) x
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      ‖∫ z, K z ∂vlasovMeasure (D.F n) s‖ ≤ C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff hC).1
    rw [ofReal_integral_eq_lintegral_ofReal (hFi n hn).norm (ae_of_all _ fun _ => norm_nonneg _)]
    exact H n hn s hs x
  refine ⟨hbound N hN,?_⟩
  let E := rieszField D.α D.g s x
  let M₁ := ∫ z, K z ∂vlasovMeasure (D.F 1) s
  let θ := 2*cut_mix_rate N
  have hgLeb := (cut_slice_integrable_density (hm.schwartz.contDiff s ht).continuous.measurable
    (hm.nonnegative s ht) K).1 hgi
  have hFLeb := (cut_slice_integrable_density (D.meas 1 le_rfl s ht)
    (fun z => (Hf 1 s ht z).1) K).1 (hFi 1 le_rfl)
  have hEμ : (∫ z : Phase, K z ∂vlasovMeasure D.g s) = E :=
    cut_slice_kernel_fubini (hm.schwartz.contDiff s ht).continuous.measurable
      (hm.nonnegative s ht) (fun y => rieszKernel D.α (x-y)) hgi
  have hM : M = (1-θ) • E+θ • M₁ := by
    unfold M M₁
    rw [cut_slice_integral_density (D.meas N hN s ht) (fun z => (Hf N s ht z).1),
      cut_slice_integral_density (D.meas 1 le_rfl s ht) (fun z => (Hf 1 s ht z).1),
      ← hEμ,cut_slice_integral_density (hm.schwartz.contDiff s ht).continuous.measurable
        (hm.nonnegative s ht),cut_swc_mix_affine_slice D hm N ht]
    change (∫ z, ((1-θ)*D.g s z+θ*D.F 1 s z) • K z) = _
    calc
      _ = ∫ z, (1-θ) • (D.g s z • K z) + θ • (D.F 1 s z • K z) := by
        congr 1
        funext z
        rw [add_smul,mul_smul,mul_smul]
      _ = (∫ z, (1-θ) • (D.g s z • K z)) + (∫ z, θ • (D.F 1 s z • K z)) :=
        integral_add (hgLeb.smul (1-θ)) (hFLeb.smul θ)
      _ = _ := by rw [integral_smul,integral_smul]
  have hθ : 0 ≤ θ := (mul_pos (by norm_num) (cut_mix_rate_pos hN)).le
  have hsub : M-E = θ • (M₁-E) := by rw [hM,sub_smul,one_smul,smul_sub]; abel
  rw [hsub,norm_smul,Real.norm_of_nonneg hθ]
  have hE : ‖E‖ ≤ B := Hg s ht (x,0)
  have hθ' : θ ≤ 2*(N:ℝ)^(-2:ℝ) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  calc
    _ ≤ θ*(C+B) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hbound 1 le_rfl) hE)) hθ
    _ ≤ (2*(N:ℝ)^(-2:ℝ))*(C+B) := mul_le_mul_of_nonneg_right hθ' (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
