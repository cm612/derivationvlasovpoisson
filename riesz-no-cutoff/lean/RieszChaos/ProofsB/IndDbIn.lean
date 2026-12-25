module

public import RieszChaos.ProofsB.IndDbT01
public import RieszChaos.ProofsB.IndDbBall
public import RieszChaos.ProofsB.IndDbPi
public import RieszChaos.ProofsB.IndDbMeas

@[expose] public section

/-!
# The inner-cut term `T2in` (`IndDb`, task 5)

* `inddb_triple_count`: `∫⁻ ofReal (c² Σ_{i,j,k} g_ijk) dP_N ≤ ofReal (c² N³) · K`.
* `inddb_ind_kin_lintegral_le`: `∫ |ind_kin(z, ·)| dμ ≤ 2 C_k b^(3-α)` for each `z`.
* `inddb_T2in_bound`: `E|T2in| ≤ N · C_1 h² r^d · 2 C_k b^(3-α)`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Triple counting: `∫⁻ ofReal (c² Σ_i Σ_j Σ_k g_ijk) dP_N ≤ ofReal (c² N³) · K`. -/
theorem inddb_triple_count {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (c : ℝ)
    (g : Fin N → Fin N → Fin N → Config N → ℝ) (hgm : ∀ i j k, Measurable (g i j k))
    (hg0 : ∀ i j k Z, 0 ≤ g i j k Z) (K : ℝ≥0∞)
    (hK : ∀ i j k, ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N) ≤ K) :
    ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k Z)
        ∂(productLaw f s N) ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 3) * K := by
  have h1 : ∀ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k Z) =
      ENNReal.ofReal (c ^ 2) * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ENNReal.ofReal (g i j k Z) := by
    intro Z
    rw [ENNReal.ofReal_mul (sq_nonneg c),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => hg0 i j k Z)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun k _ => hg0 i j k Z)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hg0 i j k Z)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum : ∫⁻ Z : Config N, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ENNReal.ofReal (g i j k Z)
      ∂(productLaw f s N) = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N) := by
    rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ =>
      Finset.measurable_sum _ (fun k _ => (hgm i j k).ennreal_ofReal)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [lintegral_finsetSum _ (fun j _ => Finset.measurable_sum _
      (fun k _ => (hgm i j k).ennreal_ofReal))]
    apply Finset.sum_congr rfl
    intro j _
    rw [lintegral_finsetSum _ (fun k _ => (hgm i j k).ennreal_ofReal)]
  rw [hsum]
  calc ENNReal.ofReal (c ^ 2) * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N)
      ≤ ENNReal.ofReal (c ^ 2) * ∑ _i : Fin N, ∑ _j : Fin N, ∑ _k : Fin N, K := by
        gcongr with i _ j _ k _
        exact hK i j k
    _ = ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 3) * K := by
        rw [ENNReal.ofReal_mul (sq_nonneg c)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show ((N : ℝ) ^ 3) = ((N * N * N : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        push_cast
        ring

/-- The centred inner kernel is bounded in `L¹(μ)` in the second variable, uniformly in the
first: `∫ |ind_kin(z, u)| dμ(u) ≤ 2 C_k b^(3-α)`. -/
theorem inddb_ind_kin_lintegral_le {α T b : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (Ck : ℝ) (hCk0 : 0 ≤ Ck)
    (hCk : ∀ x : Pos, ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position z)‖)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (Ck * b ^ (3 - α)))
    (hb : 0 < b) (z : Phase) :
    ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal (2 * Ck * b ^ (3 - α)) := by
  have hX : 0 ≤ Ck * b ^ (3 - α) := mul_nonneg hCk0 (Real.rpow_nonneg hb.le _)
  set x : Pos := position z with hx
  have hmK : Measurable (fun u : Phase => ENNReal.ofReal (‖ind_Kin α b (x - position u)‖)) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.comp
      ((indd_Kin_meas α b).comp (measurable_const.sub measurable_fst)))
  have hIb : ‖∫ w : Phase, ind_Kin α b (x - position w) ∂(vlasovMeasure f s)‖ ≤ Ck * b ^ (3 - α) := by
    have hnn : 0 ≤ᵐ[vlasovMeasure f s] (fun w : Phase => ‖ind_Kin α b (x - position w)‖) :=
      Eventually.of_forall fun _ => norm_nonneg _
    have hmeas : Measurable (fun w : Phase => ‖ind_Kin α b (x - position w)‖) :=
      measurable_norm.comp ((indd_Kin_meas α b).comp (measurable_const.sub measurable_fst))
    have hint := norm_integral_le_integral_norm
      (fun w : Phase => ind_Kin α b (x - position w)) (μ := vlasovMeasure f s)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable] at hint
    exact hint.trans (ENNReal.toReal_le_of_le_ofReal hX (hCk x))
  have hpt : ∀ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ≤
      ENNReal.ofReal (‖ind_Kin α b (x - position u)‖) + ENNReal.ofReal (Ck * b ^ (3 - α)) := by
    intro u
    unfold ind_kin
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    have h1 := norm_sub_le (ind_Kin α b (x - position u))
      (∫ w : Phase, ind_Kin α b (x - position w) ∂(vlasovMeasure f s))
    linarith
  calc _ ≤ ∫⁻ u : Phase, (ENNReal.ofReal (‖ind_Kin α b (x - position u)‖) +
          ENNReal.ofReal (Ck * b ^ (3 - α))) ∂(vlasovMeasure f s) := lintegral_mono hpt
    _ = (∫⁻ u : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position u)‖) ∂(vlasovMeasure f s)) +
          ENNReal.ofReal (Ck * b ^ (3 - α)) := by
        rw [lintegral_add_left hmK]
        simp
    _ ≤ ENNReal.ofReal (Ck * b ^ (3 - α)) + ENNReal.ofReal (Ck * b ^ (3 - α)) :=
        add_le_add (hCk x) le_rfl
    _ = ENNReal.ofReal (2 * Ck * b ^ (3 - α)) := by
        rw [← ENNReal.ofReal_add hX hX]
        congr 1
        ring

set_option maxHeartbeats 800000 in
/-- **T2in bound.** `E|T2in| ≤ N · C_1 h² r^d · 2 C_k b^(1+d)`, where
`T2in = N⁻² Σ_{i,j,k distinct} ind_g(Z i)(Z j)(ind_kin(Z i)(Z k))`. -/
theorem inddb_T2in_bound {α T h r b d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} {N : ℕ} [IsProbabilityMeasure (vlasovMeasure f s)]
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (hN : 1 ≤ N) (C1 Ck : ℝ) (hC1 : 0 ≤ C1) (hCk0 : 0 ≤ Ck)
    (hr : 0 ≤ r) (hb : 0 < b) (hb1 : b ≤ 1) (hd : d ≤ 2 - α)
    (hL1 : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (shlGrad T h α χ r f Φ s z w)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (C1 * h ^ 2 * r ^ d))
    (hCk : ∀ x : Pos, ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kin α b (x - position z)‖)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (Ck * b ^ (3 - α))) :
    ∫⁻ Z : Config N, ENNReal.ofReal |(N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
          (ind_kin α f b s (Z i) (Z k)) else 0)| ∂(productLaw f s N)
      ≤ ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcN : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 3 = N := by
    field_simp <;> ring
  have hX0 : 0 ≤ C1 * h ^ 2 * r ^ d :=
    mul_nonneg (mul_nonneg hC1 (sq_nonneg h)) (Real.rpow_nonneg hr d)
  have hKb0 : 0 ≤ 2 * Ck * b ^ (1 + d) :=
    mul_nonneg (mul_nonneg (by norm_num) hCk0) (Real.rpow_nonneg hb.le _)
  have hpow : b ^ (3 - α) ≤ b ^ (1 + d) :=
    Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  -- per-s kernel integral bound
  have hKb : ∀ z : Phase, ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖)
      ∂(vlasovMeasure f s) ≤ ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    intro z
    refine (inddb_ind_kin_lintegral_le (T := T) Ck hCk0 hCk hb z).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hCk0)
  set c : ℝ := (N : ℝ)⁻¹ with hc
  let g : Fin N → Fin N → Fin N → Config N → ℝ := fun i j k Z =>
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then shlGrad T h α χ r f Φ s (Z i) (Z j) *
      ‖ind_kin α f b s (Z i) (Z k)‖ else 0
  have hgm : ∀ i j k, Measurable (g i j k) := by
    intro i j k
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · have hpij : Measurable (fun Z : Config N => (Z i, Z j)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j)
      have hpik : Measurable (fun Z : Config N => (Z i, Z k)) :=
        Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply k)
      have hsg := (inddb_shlGrad_meas hG).comp hpij
      have hkin := (inddb_ind_kin_meas (f := f) (s := s) α b).comp hpik
      simp only [g, if_pos hc3]
      exact hsg.mul (measurable_norm.comp hkin)
    · simp only [g, if_neg hc3]; exact measurable_const
  have hg0 : ∀ i j k Z, 0 ≤ g i j k Z := by
    intro i j k Z
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · simp only [g, if_pos hc3]
      exact mul_nonneg (inddb_shlGrad_nonneg _ _) (norm_nonneg _)
    · simp only [g, if_neg hc3, le_refl]
  have hpt : ∀ Z : Config N, ENNReal.ofReal |c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then ind_g T h α χ r f Φ s (Z i) (Z j)
        (ind_kin α f b s (Z i) (Z k)) else 0)|
      ≤ ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k Z) := by
    intro Z
    apply ENNReal.ofReal_le_ofReal
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)))
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · simp only [g, if_pos hc3]
      rw [← Real.norm_eq_abs]
      exact indd_ind_g_le hG (Z i) (Z j) _
    · simp only [g, if_neg hc3, abs_zero, le_refl]
  have hK : ∀ i j k, ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N) ≤
      ENNReal.ofReal (C1 * h ^ 2 * r ^ d) * ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    intro i j k
    by_cases hc3 : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · obtain ⟨hij, hjk, hik⟩ := hc3
      have hF : Measurable (fun p : Phase × Phase × Phase =>
          ENNReal.ofReal (shlGrad T h α χ r f Φ s p.1 p.2.1 *
            ‖ind_kin α f b s p.1 p.2.2‖)) := by
        have hp1 : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.1)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        have hp2 : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have hA := (inddb_shlGrad_meas hG).comp hp1
        have hB := (inddb_ind_kin_meas (f := f) (s := s) α b).comp hp2
        exact ENNReal.measurable_ofReal.comp (hA.mul (measurable_norm.comp hB))
      have heq : ∀ Z : Config N, ENNReal.ofReal (g i j k Z) =
          ENNReal.ofReal (shlGrad T h α χ r f Φ s (Z i) (Z j) * ‖ind_kin α f b s (Z i) (Z k)‖) := by
        intro Z
        simp only [g, if_pos (And.intro hij (And.intro hjk hik))]
      have hint := inddb_triple_lintegral (f := f) (s := s) hij hik hjk
        (fun z w u => ENNReal.ofReal (shlGrad T h α χ r f Φ s z w * ‖ind_kin α f b s z u‖)) hF
      calc ∫⁻ Z : Config N, ENNReal.ofReal (g i j k Z) ∂(productLaw f s N)
          = ∫⁻ Z : Config N, ENNReal.ofReal (shlGrad T h α χ r f Φ s (Z i) (Z j) *
              ‖ind_kin α f b s (Z i) (Z k)‖) ∂(productLaw f s N) := lintegral_congr heq
        _ = ∫⁻ z : Phase, ∫⁻ w : Phase, ∫⁻ u : Phase,
              ENNReal.ofReal (shlGrad T h α χ r f Φ s z w * ‖ind_kin α f b s z u‖)
                ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := hint
        _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
              ENNReal.ofReal (2 * Ck * b ^ (1 + d)) ∂(vlasovMeasure f s) := by
          refine lintegral_mono (fun z => ?_)
          have step1 : ∀ w : Phase, ∫⁻ u : Phase,
              ENNReal.ofReal (shlGrad T h α χ r f Φ s z w * ‖ind_kin α f b s z u‖)
                ∂(vlasovMeasure f s) =
              ENNReal.ofReal (shlGrad T h α χ r f Φ s z w) *
                ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ∂(vlasovMeasure f s) := by
            intro w
            simp_rw [ENNReal.ofReal_mul (inddb_shlGrad_nonneg z w)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hIne : ∫⁻ u : Phase, ENNReal.ofReal (‖ind_kin α f b s z u‖) ∂(vlasovMeasure f s)
              ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKb z)
          simp_rw [step1]
          rw [lintegral_mul_const' _ _ hIne]
          exact mul_le_mul' (hL1 z) (hKb z)
        _ = ENNReal.ofReal (C1 * h ^ 2 * r ^ d) * ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
          rw [lintegral_const, measure_univ, mul_one]
    · simp only [g, if_neg hc3]; simp
  have hcount := inddb_triple_count c g hgm hg0 _ hK
  have e1 : ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) =
      ENNReal.ofReal N * ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
        ENNReal.ofReal (2 * Ck * b ^ (1 + d)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hNpos.le hX0) , ENNReal.ofReal_mul hNpos.le]
  calc _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          g i j k Z) ∂(productLaw f s N) := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (c ^ 2 * (N : ℝ) ^ 3) * (ENNReal.ofReal (C1 * h ^ 2 * r ^ d) *
          ENNReal.ofReal (2 * Ck * b ^ (1 + d))) := hcount
    _ = ENNReal.ofReal ((N : ℝ) * (C1 * h ^ 2 * r ^ d) * (2 * Ck * b ^ (1 + d))) := by
        rw [e1, hc, hcN]; ring

end RieszChaos.ProofsB
