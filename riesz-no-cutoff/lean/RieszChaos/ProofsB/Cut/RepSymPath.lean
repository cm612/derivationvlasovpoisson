module

public import RieszChaos.ProofsB.Cut.RepRowAll
public import RieszChaos.ProofsB.Cut.RepRowScales
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs
public import RieszChaos.ProofsB.S5.S5PositionFactor
public import RieszChaos.ProofsB.S3.GoodS1Uniform

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped BigOperators

theorem cut_repeat_sym_bracket_components (z : Phase) :
    ‖position z‖ ≤ japaneseBracket z ∧ ‖velocity z‖ ≤ japaneseBracket z := by
  constructor
  · rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq]
    change ‖z.1‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    nlinarith [sq_nonneg ‖z.2‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq]
    change ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    nlinarith [sq_nonneg ‖z.1‖]

theorem cut_repeat_sym_phase_components (z : Phase) :
    phaseNorm z ≤ ‖position z‖ + ‖velocity z‖ := by
  have h0 : 0 ≤ phaseNorm z := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ h0 (add_nonneg (norm_nonneg _) (norm_nonneg _)), phaseNorm_sq]
  change ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2
  nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]

private theorem cut_repeat_sym_integral_speed {h u B : ℝ} {v : ℝ → Pos}
    (hu : u ∈ Icc 0 h) (hh : h ≤ 1) (hB : 0 ≤ B)
    (hv : ∀ t ∈ Icc 0 h, ‖v t‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..u, v t‖ ≤ B := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := u) (C := B) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le hu.1] at ht
    exact hv t ⟨ht.1.le, ht.2.trans hu.2⟩
  · rw [sub_zero, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right hB (hu.2.trans hh)

private theorem cut_repeat_sym_tested_position {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n N : ℕ} {s u : ℝ} {i j k : Fin N}
    {Z : Config N} (hn : 0 < n) :
    position (testedPath α χ row Φ n s N i j k n u Z) =
      position (Z k) + ∫ t in (0 : ℝ)..u, velocity (testedPath α χ row Φ n s N i j k n t Z) := by
  cases n with
  | zero => omega
  | succ n => simp only [testedPath, integralUpdate, position, velocity]

set_option maxHeartbeats 500000 in
private theorem cut_repeat_sym_ind_velocity {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} (hα : IsRieszExponent α)
    (hf : BaseProfile α T f) {s u K : ℝ} (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 1)
    (hK : 0 ≤ K)
    (hfield : ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f t x‖ ≤ K)
    (z : Phase) : ‖velocity (independentPath flow.Φ s u z)‖ ≤ ‖velocity z‖ + K := by
  let F := fun t => (s + t, position (independentPath flow.Φ s t z))
  have hF : ContinuousOn F (Icc 0 u) :=
    (continuous_const.add continuous_id).continuousOn.prodMk
      (continuous_fst.comp_continuousOn
        ((continuousOn_independentPath flow.characteristic hs hf.hT.le (le_refl 1) z).mono
          (Icc_subset_Icc_right hu.2)))
  have htime (t : ℝ) (ht : t ∈ Icc 0 u) : s + t ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2, hu.2]⟩
  have hm : MapsTo F (Icc 0 u) (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun t ht => ⟨htime t ht, mem_univ _⟩
  have hc := (rieszField_continuousOn hα hf.toC2).comp hF hm
  rw [independentPath_velocity_eq_integral flow.characteristic hs hf.hT.le hu.1 hu.2 z hc]
  exact (norm_add_le _ _).trans (add_le_add_right
    (cut_repeat_sym_integral_speed ⟨hu.1, le_rfl⟩ hu.2 hK
      (fun t ht => hfield _ (htime t ht) _)) _)

/-- A crude polynomial phase envelope holds even on the bad event. -/
theorem cut_repeat_sym_global_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) :
    ∃ B ≥ 0, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j k : Fin N) (Z : Config N), i ≠ j → (k = i ∨ k = j) →
      ∀ u ∈ Icc 0 (signH row N),
        japaneseBracket (predictedPath α χ row flow.Φ n s N i j k u Z) ≤
          B * (N : ℝ) ^ ((row.b : ℝ) * α) * japaneseBracket (Z k) := by
  obtain ⟨K, hK, hQ⟩ := predictionQ_norm_le_bracket_uniform hα hχ
  refine ⟨4 + 2 * K, by positivity, ?_⟩
  intro N hN s hs n hn i j k Z hij hk u hu
  let E := (N : ℝ) ^ ((row.b : ℝ) * α)
  have hb : 0 ≤ (row.b : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hE : 1 ≤ E := Real.one_le_rpow hN1 (mul_nonneg hb hα.pos.le)
  have hB := signB_pos' row hN
  have hBh := (signBPrime_le_signB_le_signH row hrow hN).2
  have hd1 : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hQB (Y W : Pos) : ‖predictionQ α χ row N (signB row N) Y W‖ ≤ K * E := by
    have hBr := predictionRadius_ge_lval row hd1 hN hB hBh W
    have hBr' : signB row N ≤ predictionRadius row N (signB row N) W + ‖Y‖ := by
      linarith [norm_nonneg Y]
    have hp := Real.rpow_le_rpow_of_nonpos hB hBr' (neg_nonpos.mpr hα.pos.le)
    have heq : signB row N ^ (-α) = E := by
      dsimp [signB, lengthScale, E]
      rw [← Real.rpow_mul hNp.le]
      rw [show -(row.b : ℝ) * -α = (row.b : ℝ) * α by ring]
    exact (hQ row hrow hN hB hBh Y W).trans
      (mul_le_mul_of_nonneg_left (hp.trans_eq heq) hK)
  let P := fun t => testedPath α χ row flow.Φ n s N i j k n t Z
  have hv (t : ℝ) (ht : t ∈ Icc 0 (signH row N)) :
      ‖velocity (P t)‖ ≤ ‖velocity (Z k)‖ + K * E := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let rhs := fun v => ((N : ℝ)⁻¹) • ∑ l ∈ predictionIndexSet i j,
      predictionQ α χ row N (signB row N)
        (position (testedPath α χ row flow.Φ n s N i j k m v Z -
          backgroundPath α χ row flow.Φ n s N i j n l v Z))
        (velocity (testedPath α χ row flow.Φ n s N i j k m v Z -
          backgroundPath α χ row flow.Φ n s N i j n l v Z))
    have heq : velocity (P t) = velocity (Z k) + ∫ v in (0 : ℝ)..t, rhs v := by
      have hp' : P t = testedPath α χ row flow.Φ n s N i j k (m + 1) t Z :=
        congrArg (fun m' => testedPath α χ row flow.Φ n s N i j k m' t Z) hm
      rw [hp']
      rfl
    have hconst (v : ℝ) (_ : v ∈ Icc 0 (signH row N)) : ‖rhs v‖ ≤ K * E := by
      simp only [rhs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNp.le)]
      calc
        _ ≤ (N : ℝ)⁻¹ * ∑ l ∈ predictionIndexSet i j, K * E :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun l _ => hQB _ _)) (inv_nonneg.mpr hNp.le)
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (K * E)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (show (predictionIndexSet i j).card ≤ N by simpa using Finset.card_le_univ (predictionIndexSet i j))
        _ = _ := by field_simp
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add_right
      (cut_repeat_sym_integral_speed ht (signH_le_one hrow hN) (by positivity) hconst) _)
  have hp : ‖position (P u)‖ ≤ ‖position (Z k)‖ + (‖velocity (Z k)‖ + K * E) := by
    change ‖position (testedPath α χ row flow.Φ n s N i j k n u Z)‖ ≤ _
    rw [cut_repeat_sym_tested_position hn]
    exact (norm_add_le _ _).trans (add_le_add_right
      (cut_repeat_sym_integral_speed hu (signH_le_one hrow hN) (by positivity) hv) _)
  have hpred : predictedPath α χ row flow.Φ n s N i j k u Z = P u := by
    rcases hk with hk | hk <;> subst k <;> simp [P, predictedPath, hij, hij.symm]
  rw [hpred]
  have hbr (z : Phase) : japaneseBracket z ≤ 1 + phaseNorm z := by
    have hz0 : 0 ≤ phaseNorm z := Real.sqrt_nonneg _
    rw [← sq_le_sq₀ (japaneseBracket_pos z).le (by linarith), japaneseBracket_sq,
      ← phaseNorm_sq]
    nlinarith [hz0]
  have hz := cut_repeat_sym_bracket_components (Z k)
  have hz1 := one_le_japaneseBracket (Z k)
  have h1 := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 2 * K * E by positivity)
  have h2 := mul_le_mul_of_nonneg_right hE (japaneseBracket_pos (Z k)).le
  calc
    _ ≤ 1 + (‖position (P u)‖ + ‖velocity (P u)‖) :=
      (hbr _).trans (add_le_add_right (cut_repeat_sym_phase_components _) _)
    _ ≤ (4 + 2 * K) * E * japaneseBracket (Z k) := by
      nlinarith only [hp, hv u hu, hz.1, hz.2, hz1, h1, h2]
    _ = _ := rfl

/-- The good prediction grows only linearly in its own initial mark. -/
theorem cut_repeat_sym_good_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ B ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j k : Fin N) (Z : Config N), i ≠ j → (k = i ∨ k = j) →
      PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ u ∈ Icc 0 (signH row N),
        phaseNorm (predictedPath α χ row flow.Φ n s N i j k u Z) ≤
          B * japaneseBracket (Z k) := by
  obtain ⟨C, hC, hCb⟩ := hf.field_boundedLipschitz.bounded
  have hfield (t : ℝ) (ht : t ∈ profileTimeInterval T) (x : Pos) :
      ‖rieszField α f t x‖ ≤ C := hCb t ht (x, 0)
  refine ⟨5 + 2 * C, by positivity, ?_⟩
  filter_upwards [cut_repeat_all_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow 0, eventually_ge_atTop (1 : ℕ)] with N hclose hsc hN
  intro s hs n hn i j k Z hij hk hg u hu
  let P := testedPath α χ row flow.Φ n s N i j k n u Z
  let I := fun t => independentPath flow.Φ s t (Z k)
  let b := signBPrime row N
  let h := signH row N
  let B := signB row N
  let q := predictionTarget row N 0
  have hh : 0 < h := signH_pos row hN
  have hb : 0 < b := signBPrime_pos' row hN
  have hh1 := signH_le_one hrow hN
  have hnorm : ‖scalePhase b h (P - I u)‖ ≤ 2 * (B / b) * q :=
    ((hclose s hs n hn i j Z hij hg).1 k hk n le_rfl).1 u hu
  have hR := S11.signRstar_le_one hrow hN
  have hW : signW row N ≤ 1 := by
    have hw : 0 ≤ (row.w : ℝ) := by
      rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (neg_nonpos.mpr hw)
  have hpos : ‖position (P - I u)‖ ≤ 1 := by
    have hmul := (div_le_iff₀ hb).1
      ((position_norm_div_le_norm_scalePhase hb hh _).trans hnorm)
    have he : (2 * (B / b) * q) * b = 2 * B * q := by field_simp [hb.ne', hh.ne'] <;> ring
    rw [he] at hmul
    dsimp [B, q] at hmul
    linarith only [hmul, hsc.2.1, hR]
  have hvel : ‖velocity (P - I u)‖ ≤ 1 := by
    have hmul := (velocity_norm_mul_le_norm_scalePhase hb hh _).trans hnorm
    rw [mul_comm] at hmul
    have hv := (le_div_iff₀ (div_pos hh hb)).2 hmul
    have he : 2 * (B / b) * q / (h / b) = 2 * (B / h) * q := by field_simp [hb.ne', hh.ne'] <;> ring
    rw [he] at hv
    dsimp [B, h, q] at hv
    linarith only [hv, hsc.2.2.1, hW]
  have hIv (t : ℝ) (ht : t ∈ Icc 0 h) : ‖velocity (I t)‖ ≤ ‖velocity (Z k)‖ + C :=
    cut_repeat_sym_ind_velocity hα hf hs ⟨ht.1, ht.2.trans hh1⟩ hC hfield (Z k)
  have hIp : ‖position (I u)‖ ≤ ‖position (Z k)‖ + (‖velocity (Z k)‖ + C) := by
    change ‖position (independentPath flow.Φ s u (Z k))‖ ≤ _
    rw [independentPath_position_eq_integral flow.characteristic hs hf.hT.le hu.1
      (hu.2.trans hh1) (Z k)]
    exact (norm_add_le _ _).trans (add_le_add_right
      (cut_repeat_sym_integral_speed hu hh1 (by positivity) hIv) _)
  have hpred : predictedPath α χ row flow.Φ n s N i j k u Z = P := by
    rcases hk with hk | hk <;> subst k <;> simp [P, predictedPath, hij, hij.symm]
  rw [hpred]
  have hp := norm_sub_norm_le (position P) (position (I u))
  have hv := norm_sub_norm_le (velocity P) (velocity (I u))
  change ‖position P - position (I u)‖ ≤ 1 at hpos
  change ‖velocity P - velocity (I u)‖ ≤ 1 at hvel
  have hz := cut_repeat_sym_bracket_components (Z k)
  have hz1 := one_le_japaneseBracket (Z k)
  have h1 := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 2 + 2 * C by positivity)
  exact (cut_repeat_sym_phase_components P).trans (by
    nlinarith only [hp, hv, hpos, hvel, hIp, hIv u hu, hz.1, hz.2, h1])

end RieszChaos.ProofsB
