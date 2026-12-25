module

public import ChaosF.Final.Proofs.FluxInt
public import ChaosF.Final.Proofs.TrjFarC
public import ChaosF.Final.Proofs.TrjFarH
public import ChaosF.Final.Proofs.TrjNearA

/-! # Part F, `flx_Fix` step 1 (prefix `flf_`): the fixed-time gap bound on a good set.

For a fixed time `t`, on a good set of configurations (confidence `a`), the particle gap
`∑_i |F_i - E_t(X_i)|` is at most `C (N D + p² N⁻¹ ε⁻²)`. The centred part is `trf_centred`, the
absolute pair sums of the cut-off difference `K_ε - K_D` are `trf_abs`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter Metric Finset
open scoped ENNReal

/-- The cutoff majorant of `|K_ε - K_D|`: `8 / max(c,‖x‖)²` on `‖x‖ ≤ 2D`, `0` beyond. -/
noncomputable def flf_kap (N : ℕ) (c : ℝ) (x : ChaosF.Pos) : ℝ :=
  if ‖x‖ ≤ 2 * trfD N then 8 / (max c ‖x‖) ^ 2 else 0

lemma flf_kap_meas (N : ℕ) (c : ℝ) : Measurable (flf_kap N c) := by
  unfold flf_kap
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) (by fun_prop) measurable_const

lemma flf_kap_nonneg (N : ℕ) (c : ℝ) (x : ChaosF.Pos) : 0 ≤ flf_kap N c x := by
  unfold flf_kap
  split_ifs
  · positivity
  · exact le_rfl

lemma flf_kap_symm (N : ℕ) (c : ℝ) (x : ChaosF.Pos) : flf_kap N c (-x) = flf_kap N c x := by
  unfold flf_kap
  simp only [norm_neg]

lemma flf_kap_le (N : ℕ) (c : ℝ) (x : ChaosF.Pos) : flf_kap N c x ≤ 8 / max c ‖x‖ ^ 2 := by
  unfold flf_kap
  split_ifs
  · exact le_rfl
  · positivity

lemma flf_kap_zero (N : ℕ) (c : ℝ) (x : ChaosF.Pos) (h : 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) < ‖x‖) :
    flf_kap N c x = 0 := by
  have hn : ¬ (‖x‖ ≤ 2 * trfD N) := by
    unfold trfD
    exact not_le.mpr h
  unfold flf_kap
  exact if_neg hn

/-- The cut force and the centred kernel differ by `(9/8) κ`. -/
lemma flf_core_diff {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hεD : ε ≤ trfD N) (x : ChaosF.Pos) :
    ‖coreForce ζ ε x - trfK N x‖ ≤ 9 / 8 * flf_kap N ε x := by
  have hD : 0 < trfD N := trfD_pos hN
  rcases lt_or_ge ‖x‖ (trfD N) with hx | hx
  · have hκ : flf_kap N ε x = 8 / (max ε ‖x‖) ^ 2 := by
      unfold flf_kap
      exact if_pos (by linarith)
    rw [hκ]
    have hMpos : 0 < max ‖x‖ (trfD N) := lt_of_lt_of_le hD (le_max_right _ _)
    have hεpos : 0 < max ε ‖x‖ := lt_of_lt_of_le hε (le_max_left _ _)
    have hmM : max ε ‖x‖ ≤ max ‖x‖ (trfD N) := max_le (hεD.trans (le_max_right _ _)) (le_max_left _ _)
    have h1 : ‖coreForce ζ ε x‖ ≤ 8 / (max ε ‖x‖) ^ 2 := by
      refine (coreForce_le_softened ζ hζ hε x).trans ?_
      have hle : max ε ‖x‖ ≤ ε + ‖x‖ := max_le (by linarith [norm_nonneg x]) (by linarith [norm_nonneg x])
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hεpos 2) (pow_le_pow_left₀ hεpos.le hle 2)
    have h2 : ‖trfK N x‖ ≤ 1 / (max ε ‖x‖) ^ 2 := by
      rw [trfK, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc ((max ‖x‖ (trfD N)) ^ 3)⁻¹ * ‖x‖ ≤ ((max ‖x‖ (trfD N)) ^ 3)⁻¹ * max ‖x‖ (trfD N) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = 1 / (max ‖x‖ (trfD N)) ^ 2 := by field_simp
        _ ≤ 1 / (max ε ‖x‖) ^ 2 :=
            one_div_le_one_div_of_le (pow_pos hεpos 2) (pow_le_pow_left₀ hεpos.le hmM 2)
    calc ‖coreForce ζ ε x - trfK N x‖ ≤ ‖coreForce ζ ε x‖ + ‖trfK N x‖ := norm_sub_le _ _
      _ ≤ 8 / (max ε ‖x‖) ^ 2 + 1 / (max ε ‖x‖) ^ 2 := add_le_add h1 h2
      _ = 9 / 8 * (8 / (max ε ‖x‖) ^ 2) := by field_simp; ring
  · have hεx : ε ≤ ‖x‖ := hεD.trans hx
    have hcf : coreForce ζ ε x = trfK N x := by
      rw [trn_coreForce_far hζ hε hεx, trfK, max_eq_left hx]
    rw [hcf, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (flf_kap_nonneg N ε x)

lemma flf_eps_le_D {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) : coreRadius β N ≤ trfD N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coreRadius trfD
  exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [hβ.1])

lemma flf_eps_ge {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ coreRadius β N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold coreRadius
  exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [hβ.2])

lemma flf_p_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ likelihoodScale N := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have he : (0 : ℝ) ≤ 100315 * eta := by unfold eta; norm_num
  unfold likelihoodScale
  exact Real.one_le_rpow hNr he

/-- Pointwise (real) gap bound on a configuration. -/
lemma flf_gap_real {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) :
    ∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖ ≤
      ∑ i : Fin N, ‖∑ j ∈ univ.erase i, charge N • trfK N ((Z i).1 - (Z j).1) - E f t (Z i).1‖ +
        9 / 8 * ∑ i : Fin N, ∑ j ∈ univ.erase i,
          charge N * flf_kap N (coreRadius β N) ((Z i).1 - (Z j).1) := by
  have hN1 : 1 ≤ N := by omega
  have hεD := flf_eps_le_D hβ hN1
  have hε : 0 < coreRadius β N := flx_hr β (by omega)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hdecomp : ∀ i : Fin N, newtonForce ζ β Z i - E f t (Z i).1 =
      (∑ j ∈ univ.erase i, charge N • trfK N ((Z i).1 - (Z j).1) - E f t (Z i).1) +
        ∑ j ∈ univ.erase i, charge N • (coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1) -
          trfK N ((Z i).1 - (Z j).1)) := by
    intro i
    unfold newtonForce CoulombCutoff.particleForce
    simp only [charge, Finset.smul_sum, smul_sub, Finset.sum_sub_distrib]
    abel
  have hnorm : ∀ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖ ≤
      ‖∑ j ∈ univ.erase i, charge N • trfK N ((Z i).1 - (Z j).1) - E f t (Z i).1‖ +
        9 / 8 * ∑ j ∈ univ.erase i, charge N * flf_kap N (coreRadius β N) ((Z i).1 - (Z j).1) := by
    intro i
    rw [hdecomp i]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    calc charge N * ‖coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1) - trfK N ((Z i).1 - (Z j).1)‖
        ≤ charge N * (9 / 8 * flf_kap N (coreRadius β N) ((Z i).1 - (Z j).1)) :=
          mul_le_mul_of_nonneg_left (flf_core_diff hζ hN1 hε hεD _) hq
      _ = 9 / 8 * (charge N * flf_kap N (coreRadius β N) ((Z i).1 - (Z j).1)) := by ring
  calc ∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖
      ≤ ∑ i : Fin N, (‖∑ j ∈ univ.erase i, charge N • trfK N ((Z i).1 - (Z j).1) - E f t (Z i).1‖ +
        9 / 8 * ∑ j ∈ univ.erase i, charge N * flf_kap N (coreRadius β N) ((Z i).1 - (Z j).1)) :=
          Finset.sum_le_sum fun i _ => hnorm i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Intersection of two sets of confidence `a + 1` has confidence `a` (constant `1`). -/
lemma flf_union {N : ℕ} {a : ℝ} (ha : 0 < a) {μ : Measure (Config N)} {G₁ G₂ : Set (Config N)}
    (hN : 1 ≤ N) (h₁ : SampleGood (a + 1) 1 μ G₁) (h₂ : SampleGood (a + 1) 1 μ G₂) :
    SampleGood a 1 μ (G₁ ∩ G₂) := by
  obtain ⟨m₁, b₁⟩ := h₁
  obtain ⟨m₂, b₂⟩ := h₂
  refine ⟨m₁.inter m₂, ?_⟩
  rw [compl_inter]
  have hp := flf_p_one hN
  set p := likelihoodScale N with hpdef
  have hexp : Real.exp (-(a + 1) * p) = Real.exp (-a * p) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 2 * Real.exp (-p) ≤ 1 := by
    have hpos := Real.exp_pos p
    have h2e : (2 : ℝ) ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hA : 2 * Real.exp (-(a + 1) * p) ≤ 1 * Real.exp (-a * p) := by
    rw [hexp, one_mul]
    calc 2 * (Real.exp (-a * p) * Real.exp (-p)) = Real.exp (-a * p) * (2 * Real.exp (-p)) := by ring
      _ ≤ Real.exp (-a * p) * 1 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-a * p) := mul_one _
  calc μ (G₁ᶜ ∪ G₂ᶜ) ≤ μ G₁ᶜ + μ G₂ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (1 * Real.exp (-(a + 1) * p)) + ENNReal.ofReal (1 * Real.exp (-(a + 1) * p)) :=
        add_le_add b₁ b₂
    _ = ENNReal.ofReal (2 * Real.exp (-(a + 1) * p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (1 * Real.exp (-a * p)) := ENNReal.ofReal_le_ofReal hA

/-- Step 1: the fixed-time gap bound on a good set of confidence `a`. -/
theorem flf_good (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
          flx_gap ζ β f t Z ≤ ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
            likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
  obtain ⟨C₁, hC₁, N₁, h1⟩ := trf_centred T pad Cf cf (a + 1) (by linarith)
  obtain ⟨C₃, hC₃, N₃, h3⟩ := trf_abs T pad Cf cf (a + 1) (by linarith)
  refine ⟨C₁ + 9 / 8 * C₃, by positivity, max N₁ N₃, fun f hf N hN hN2 t ht => ?_⟩
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNb : N₃ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  obtain ⟨G₁, hG₁, hsum₁⟩ := h1 f hf.toBaseData N hNa hN2 t ht
  obtain ⟨G₂, hG₂, hsum₂⟩ := h3 f hf.toBaseData N hNb hN2 t ht (coreRadius β N) (flf_eps_ge hβ hN1)
    (flf_eps_le_D hβ hN1) (flf_kap N (coreRadius β N)) (flf_kap_meas _ _) (flf_kap_nonneg _ _)
    (flf_kap_symm _ _) (flf_kap_le _ _) (flf_kap_zero _ _)
  refine ⟨G₁ ∩ G₂, flf_union ha hN1 hG₁ hG₂, ?_⟩
  intro Z hZ
  have hgap : flx_gap ζ β f t Z = ENNReal.ofReal (∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖) := by
    unfold flx_gap
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  have s1 := hsum₁ Z hZ.1
  have s2 := hsum₂ Z hZ.2
  have hq : charge N / coreRadius β N ^ 2 = (N : ℝ)⁻¹ / coreRadius β N ^ 2 := rfl
  rw [hq] at s2
  have e1 := flf_gap_real hζ hβ hN2 f t Z
  have hX0 : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hY0 : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) := by
    apply mul_nonneg (sq_nonneg _)
    exact div_nonneg (inv_nonneg.2 (by positivity)) (sq_nonneg _)
  have hid : C₁ * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) = C₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
  have hid2 : (C₁ + 9 / 8 * C₃) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) =
      C₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) + 9 / 8 * (C₃ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) + C₁ * (likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) := by
    ring
  have hbd : ∑ i : Fin N, ‖newtonForce ζ β Z i - E f t (Z i).1‖ ≤
      (C₁ + 9 / 8 * C₃) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) := by
    rw [hid2]
    have hC1Y : 0 ≤ C₁ * (likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2)) :=
      mul_nonneg hC₁.le hY0
    have hC3 : 0 ≤ 9 / 8 * (C₃ * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
      have := add_nonneg hX0 hY0
      positivity
    linarith
  rw [hgap]
  exact ENNReal.ofReal_le_ofReal hbd

end ChaosF.Proofs
