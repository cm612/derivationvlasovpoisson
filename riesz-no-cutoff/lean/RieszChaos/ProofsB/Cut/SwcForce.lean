module

public import RieszChaos.ProofsB.Mid.MidN8ConditionalForceActual
public import RieszChaos.ProofsB.S11Inputs

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset S11

/-- With the source, omitted label, and partner frozen, the discrepancy
with the omitted force deleted depends only on independent complement labels. -/
noncomputable def cut_swc_frozen_force (α : ℝ) {N : ℕ} (i j k : Fin N)
    (x y E : Pos) (W : Config N) : Pos :=
  (N : ℝ)⁻¹ • ((∑ l ∈ Finset.univ \ {i,j,k}, rieszKernel α (x - position (W l))) +
    rieszKernel α (x - y)) - E

theorem cut_swc_frozen_force_eq {α s : ℝ} {g : ℝ → Phase → ℝ} {N : ℕ}
    (i j k : Fin N) (hik : i ≠ k) (hjk : j ≠ k) (Z : Config N) :
    predictionDeltaNoJ α g s N j Z i =
      cut_swc_frozen_force α i j k (position (Z i)) (position (Z k))
        (rieszField α g s (position (Z i))) Z := by
  classical
  let S : Finset (Fin N) := Finset.univ \ {i,j,k}
  have hk : k ∉ S := by simp [S]
  have he : (Finset.univ.erase i).erase j = insert k S := by
    ext l
    simp only [S, mem_erase, mem_univ, and_true, mem_insert, mem_sdiff, true_and,
      mem_singleton]
    constructor
    · rintro ⟨hlj, hli⟩
      by_cases h : l = k
      · exact Or.inl h
      · exact Or.inr (by simp [hli, hlj, h])
    · rintro (rfl | h)
      · exact ⟨hjk.symm, hik.symm⟩
      · exact ⟨(not_or.mp (not_or.mp h).2).1, (not_or.mp h).1⟩
  unfold predictionDeltaNoJ newtonAccelNoJ cut_swc_frozen_force
  rw [he, sum_insert hk, one_div, add_comm]

set_option maxHeartbeats 400000 in
/-- Conditional mean of the omitted-label discrepancy. The measure supplies the
centered fluctuation, and the separate generating field supplies the centering
error. All three excluded labels contribute to the missing mean. -/
theorem cut_swc_frozen_force_mean {α : ℝ} {N : ℕ} (hN : 0 < N)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y E : Pos) {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hK : Integrable (fun z : Phase => rieszKernel α (x - position z)) μ)
    {R : ℝ}
    (hR : ∫ W : Config N,
      ‖(N : ℝ)⁻¹ • ∑ l ∈ Finset.univ \ {i,j,k},
        (rieszKernel α (x - position (W l)) -
          ∫ z : Phase, rieszKernel α (x - position z) ∂μ)‖
        ∂(Measure.pi fun _ : Fin N => μ) ≤ R) :
    let M := ∫ z : Phase, rieszKernel α (x - position z) ∂μ
    (∫ W : Config N, ‖cut_swc_frozen_force α i j k x y E W‖
        ∂(Measure.pi fun _ : Fin N => μ)) ≤
      R + (N : ℝ)⁻¹ * (‖rieszKernel α (x - y)‖ + 3 * ‖M‖) + ‖M - E‖ := by
  classical
  intro M
  let S : Finset (Fin N) := {i,j,k}
  let K (z : Phase) := rieszKernel α (x - position z)
  let μN := Measure.pi fun _ : Fin N => μ
  let U (W : Config N) := (N : ℝ)⁻¹ • ∑ l ∈ Finset.univ \ S, (K (W l) - M)
  let V : Pos := (N : ℝ)⁻¹ • (rieszKernel α (x - y) - (3 : ℝ) • M) + (M - E)
  have hcard : S.card = 3 := by simp [S, hij, hik, hjk]
  have h3 : 3 ≤ N := by simpa [hcard] using S.card_le_univ
  have hNc : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hcount : ((Finset.univ \ S).card : ℝ) = (N : ℝ) - 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard,
      Nat.cast_sub h3]
    norm_num
  have hbalance : (N : ℝ)⁻¹ * ((N : ℝ) - 3) + (N : ℝ)⁻¹ * 3 = 1 := by
    field_simp
    ring
  have hsplit (W : Config N) : cut_swc_frozen_force α i j k x y E W = U W + V := by
    unfold cut_swc_frozen_force U V
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcount]
    simp only [smul_sub, smul_add, smul_smul]
    have hscalar : (N : ℝ)⁻¹ * ((N : ℝ) - 3) = 1 - (N : ℝ)⁻¹ * 3 := by
      linarith only [hbalance]
    rw [hscalar, sub_smul, one_smul]
    abel
  have hU : Integrable U μN :=
    (integrable_finsetSum _ fun l _ =>
      (measurePreserving_eval (fun _ : Fin N => μ) l).integrable_comp_of_integrable
        (hK.sub (integrable_const M))).smul ((N : ℝ)⁻¹)
  have hnorm : ‖V‖ ≤ (N : ℝ)⁻¹ * (‖rieszKernel α (x - y)‖ + 3 * ‖M‖) + ‖M - E‖ := by
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    simp [norm_smul]
  calc
    _ = ∫ W : Config N, ‖U W + V‖ ∂μN := by simp_rw [hsplit]; rfl
    _ ≤ ∫ W : Config N, (‖U W‖ + ‖V‖) ∂μN :=
      integral_mono (hU.add (integrable_const V)).norm
        (hU.norm.add (integrable_const ‖V‖)) (fun W => norm_add_le _ _)
    _ = (∫ W : Config N, ‖U W‖ ∂μN) + ‖V‖ := by
      change (∫ W : Config N, ((fun W : Config N => ‖U W‖) + (fun _ : Config N => ‖V‖)) W ∂μN) = _
      rw [integral_add' hU.norm (integrable_const ‖V‖)]
      simp
    _ ≤ _ := (add_le_add hR hnorm).trans_eq (by ring)

open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- Conditional bound on the profile law after omitting the bare force from j.
The scale is uniform over time, the frozen positions, and the remaining labels. -/
theorem cut_swc_frozen_profile_mean {α T d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : IsRieszExponent α) (hd : 0 ≤ d)
    (hdhalf : d < 1 / 2) (hαd : α ≤ 2 - d) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (N : ℕ), 1 ≤ N →
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ∀ x y : Pos,
        (∫ W : Config N,
          ‖cut_swc_frozen_force α i j k x y (rieszField α f s x) W‖
          ∂productLaw f s N) ≤ C * (N : ℝ) ^ (-(1 + d) / 3) +
            ‖rieszKernel α (x - y)‖ / (N : ℝ) := by
  obtain ⟨C, hC, hcentered⟩ := mid_N8_force_actual hα.1 hd hdhalf hαd hf hframe
  obtain ⟨B, hB, hKnorm⟩ := inddb_mu_kernel_unif hα hf hframe
  obtain ⟨L, hL, hfield⟩ := inddb_field_unif hα hf hframe
  refine ⟨C + 3 * L, by positivity, ?_⟩
  intro s hs N hN i j k hij hik hjk x y
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hN0 : 0 < N := hN
  have hNℝ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have := hf.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hK : Integrable (fun z : Phase => rieszKernel α (x - position z)) (vlasovMeasure f s) := by
    refine ⟨((measurable_rieszKernel α).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm]
    exact (hKnorm s hs' x).trans_lt ENNReal.ofReal_lt_top
  have hh := cut_swc_frozen_force_mean hN0 i j k hij hik hjk x y (rieszField α f s x)
    hK (hcentered s hs' x N hN0 (Finset.univ \ {i,j,k}))
  dsimp only at hh
  rw [← indd_marginal hα hf hframe hs', sub_self, norm_zero, add_zero] at hh
  have hpow : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 + d) / 3) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hNℝ (by linarith)
  have hterm := mul_le_mul hpow (mul_le_mul_of_nonneg_left (hfield s hs' x) (by norm_num : (0:ℝ) ≤ 3))
    (by positivity) (by positivity)
  change (∫ W : Config N, ‖cut_swc_frozen_force α i j k x y (rieszField α f s x) W‖
    ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ≤ _
  exact hh.trans (by rw [div_eq_mul_inv ‖rieszKernel α (x - y)‖]; nlinarith only [hterm])

end RieszChaos.ProofsB
