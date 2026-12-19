module

public import CoulombCutoff.Long.S5Paths.SlowPartnersLocal
public import CoulombCutoff.Long.S2Law.Delete

/-!
# rev3 §5.4: ingredients of `impulse_below_V_marks` (node B.5.9)

Generic pieces of the proof that large row sums of the kernel `B` (`slowKernel`) are rare
(rev3 L1786-1803):
* `delete_rows_rare`: Lemma `delete` (symmetric form, `delete_lemma_symmetric`, B.2.7) read as a
  bound on the number of labels with full row sum `> N^θ`;
* `slow_kernel_exp`: the numerology of B.5.12 for the kernel, `H b + N H³ η⁴ V³ ≤ 2 L^{-δ} ξ` and
  `(N H η²)⁻¹ + η²/S ≤ 2 L^{-δ} ξ` (`Hb_over_xi`, `NH3_eta4_V3`, `kernel_sup` of `Exponents`);
* `initial_integral_le`: `∫ F f_in dz ≤ (1 + C_g) ∫ F g_0 dz` for bounded measurable `F ≥ 0`
  (`midAux_initial_le`), used at the global scales where the marks are i.i.d. `f_in dz`.

Main declarations: `delete_rows_rare`, `slow_kernel_exp`, `initial_integral_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Few large rows** (Lemma `delete`, symmetric form; rev3 L876-901, B.2.7): under the
hypotheses of `delete_lemma_symmetric`, the number of labels `j` whose full row sum
`∑_{k ≠ j} K(z_j, z_k)` exceeds `N^θ` is at most `C P_*` (`C ≥ 1`) outside probability
`e^{-c P_* log N}`: such labels are not retained by `omitGood`. -/
theorem delete_rows_rare {θ : ℝ} (hθ : 0 < θ) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ C₁ : ℝ, ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      ∀ K : Phase → Phase → ℝ, Measurable (Function.uncurry K) → (∀ z z', K z z' = K z' z) →
      (∀ z z', 0 ≤ K z z' ∧ K z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', K z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | C * Pstar < ((Finset.univ.filter (fun j : Fin N =>
              (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * Pstar * Real.log N))) := by
  obtain ⟨σ₀, hσ, c, C, hc, hdel⟩ := delete_lemma_symmetric θ hθ
  refine ⟨σ₀, hσ, c, max C 1, hc, le_max_right _ _, fun C₁ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hdel C₁
  refine ⟨N₀, fun N hN μ hμ K hm hs hK hI P hP => ?_⟩
  refine le_trans (measure_mono ?_) (hN₀ N hN μ hμ K hm hs hK hI P hP)
  intro Z hZ hgood
  obtain ⟨hcard, -, hrow⟩ := hgood
  have hZ' : max C 1 * P < ((Finset.univ.filter (fun j : Fin N =>
      (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ) := hZ
  have hsub : Finset.univ.filter (fun j : Fin N =>
      (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k)) ⊆
      (omitGood K ((N : ℝ) ^ θ) Z)ᶜ := by
    intro j hj
    rw [Finset.mem_compl]
    intro hjg
    have h1 := hrow j hjg
    rw [Finset.mem_filter] at hj
    linarith [hj.2]
  have hP0 : 0 ≤ P := (Real.rpow_nonneg (Nat.cast_nonneg N) θ).trans hP
  have h1 : ((Finset.univ.filter (fun j : Fin N =>
      (N : ℝ) ^ θ < ∑ k ∈ Finset.univ.erase j, K (Z j) (Z k))).card : ℝ) ≤ C * P :=
    (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hcard
  have h2 : C * P ≤ max C 1 * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0
  linarith

/-- **Numerology of the kernel `B`** (rev3 L1776-1800; B.5.9, B.5.12): at a path scale
(`N ≥ 2`), `ξ > 0`, `H > 0`, `H b + N H³ η⁴ V³ ≤ 2 L^{-δ} ξ` (`Hb_over_xi`, `NH3_eta4_V3`) and
`(N H η²)⁻¹ + η²/S ≤ 2 L^{-δ} ξ` (`kernel_sup_std/ext`). -/
theorem slow_kernel_exp {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    0 < (rangeOf β).xi β N H U ∧ 0 < H ∧
    H * (rangeOf β).bsc N + N * H ^ 3 * etaScale β N ^ 4 * (rangeOf β).Vcut N H U ^ 3 ≤
      2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U) ∧
    ((N : ℝ) * H * etaScale β N ^ 2)⁻¹ + etaScale β N ^ 2 / (rangeOf β).Sslow β N H U ≤
      2 * (lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U) := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hH0, -, h0, h1, z0, z1, -, -⟩ := scale_exponents hr hN hs
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  have hHh : H = lScale N ^ (-h) := by
    rw [hh, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hθ : (rangeOf β).theta N H U = (rangeOf β).thetaE h z := PathRange.theta_eq _ _ _ _
  set θ := (rangeOf β).thetaE h z with hθdef
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
  have hxi : (rangeOf β).xi β N H U = lScale N ^ (-QExp β - θ) := by
    unfold PathRange.xi; rw [hη, hθ, ← Real.rpow_add hL0, ← sub_eq_add_neg]
  have hS : (rangeOf β).Sslow β N H U = lScale N ^ (-QExp β + θ + deltaPath) := by
    unfold PathRange.Sslow; rw [hη, hθ, ← Real.rpow_add hL0, ← add_assoc]
  have hV : (rangeOf β).Vcut N H U = lScale N ^ (h - ((rangeOf β).eV + θ) / 3) := by
    unfold PathRange.Vcut
    rw [hθ, hHh, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; congr 1; ring
  have hb : (rangeOf β).bsc N = lScale N ^ (rangeOf β).eb := rfl
  have key : -h + (rangeOf β).eb ≤ -deltaPath + (-QExp β - θ) ∧
      42 + ((-h) * (3 : ℕ) + (-QExp β) * (4 : ℕ) + (h - ((rangeOf β).eV + θ) / 3) * (3 : ℕ)) ≤
        -deltaPath + (-QExp β - θ) ∧
      -(42 + (-h) + (-QExp β) * (2 : ℕ)) ≤ -deltaPath + (-QExp β - θ) ∧
      (-QExp β) * (2 : ℕ) - (-QExp β + θ + deltaPath) = -deltaPath + (-QExp β - θ) := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hθdef]
      rw [hr] at z1 h1 ⊢
      have z1' : z ≤ 0.47 := by norm_num [stdRange] at z1; linarith
      have h1' : h ≤ 4.26 := by norm_num [stdRange] at h1; linarith
      have hs' : StdExp (QExp β) h z := ⟨q0, q1, h0, h1', z0, z1'⟩
      have e1 := Hb_over_xi q1 h0 z0
      have e2 := NH3_eta4_V3 q0
      have e3 := (kernel_sup_std hs').1
      simp only [PathRange.thetaE, stdRange, deltaPath] at e1 e2 e3 ⊢
      push_cast
      refine ⟨by linarith, by linarith, by linarith, by ring⟩
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hθdef]
      rw [hr] at z1 h1 ⊢
      have z1' : z ≤ 0.75 := by norm_num [extRange] at z1; linarith
      have h1' : h ≤ 4.02 := by norm_num [extRange] at h1; linarith
      have hs' : ExtExp (QExp β) h z := ⟨q0, q1, h0, h1', z0, z1'⟩
      have e1 := Hb_over_xi_ext q1 h0 z0
      have e2 := NH3_eta4_V3_ext q0
      have e3 := (kernel_sup_ext hs').1
      simp only [PathRange.thetaE, extRange, deltaPath] at e1 e2 e3 ⊢
      push_cast
      refine ⟨by linarith, by linarith, by linarith, by ring⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hp : ∀ (x : ℝ) (m : ℕ), (lScale N ^ x) ^ m = lScale N ^ (x * m) := fun x m => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hgoal : lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U =
      lScale N ^ (-deltaPath + (-QExp β - θ)) := by
    rw [hxi, ← Real.rpow_add hL0]
  refine ⟨by rw [hxi]; exact Real.rpow_pos_of_pos hL0 _, hH0, ?_, ?_⟩
  · have t1 : H * (rangeOf β).bsc N ≤ lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U := by
      rw [hgoal, hHh, hb, ← Real.rpow_add hL0]; exact mono _ _ k1
    have t2 : (N : ℝ) * H ^ 3 * etaScale β N ^ 4 * (rangeOf β).Vcut N H U ^ 3 ≤
        lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U := by
      rw [hgoal]
      calc (N : ℝ) * H ^ 3 * etaScale β N ^ 4 * (rangeOf β).Vcut N H U ^ 3
          = lScale N ^ (42 + ((-h) * (3 : ℕ) + (-QExp β) * (4 : ℕ) +
              (h - ((rangeOf β).eV + θ) / 3) * (3 : ℕ))) := by
            rw [hNL, hV, hHh, hη]
            simp only [hp, ← Real.rpow_add hL0]
            congr 1; ring
        _ ≤ _ := mono _ _ k2
    linarith
  · have t1 : ((N : ℝ) * H * etaScale β N ^ 2)⁻¹ ≤
        lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U := by
      rw [hgoal]
      calc ((N : ℝ) * H * etaScale β N ^ 2)⁻¹
          = lScale N ^ (-(42 + (-h) + (-QExp β) * (2 : ℕ))) := by
            rw [hNL, hHh, hη, hp, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
              Real.rpow_neg hL0.le]
        _ ≤ _ := mono _ _ k3
    have t2 : etaScale β N ^ 2 / (rangeOf β).Sslow β N H U ≤
        lScale N ^ (-deltaPath) * (rangeOf β).xi β N H U := by
      rw [hgoal, hη, hS, hp, ← Real.rpow_sub hL0, k4]
    linarith

/-- **Integrals against `f_in dz`** (rev3 L1748-1750; `f_in ≤ (1 + C_g) g_0`,
`midAux_initial_le`): for bounded measurable `F ≥ 0`,
`∫ F d(f_in dz) ≤ (1 + C_g) ∫ F d(g_0 dz)`. -/
theorem initial_integral_le {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) {F : Phase → ℝ} (hFm : Measurable F)
    (hF0 : ∀ z, 0 ≤ F z) {M : ℝ} (hFM : ∀ z, F z ≤ M) :
    ∫ z, F z ∂(initialMeasure fin) ≤
      (1 + Cg) * ∫ z, F z ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) 0) := by
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hCg : 0 < Cg := hP.moll_const.1
  have hprobm : IsProbabilityMeasure (initialMeasure fin) := midAux_isProb hP.datum
  have hprobg := vlasovMeasure_ref_isProb hP hS ⟨le_rfl, hP.T_pos.le⟩
  set μ := initialMeasure fin with hμ
  set ν := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) 0 with hν
  have hle : μ ≤ ENNReal.ofReal (1 + Cg) • ν := by
    rw [Measure.le_iff']
    intro s
    rw [smul_apply, smul_eq_mul]
    exact midAux_initial_le hP.datum hP.moll_const hN1 hS.char s
  have hF0' : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall hF0
  have hF0'' : 0 ≤ᵐ[ν] F := Filter.Eventually.of_forall hF0
  rw [integral_eq_lintegral_of_nonneg_ae hF0' hFm.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hF0'' hFm.aestronglyMeasurable]
  have hfin : ∫⁻ z, ENNReal.ofReal (F z) ∂ν ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal M)
      (fun z => ENNReal.ofReal_le_ofReal (hFM z))) ?_)
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have h1 : ∫⁻ z, ENNReal.ofReal (F z) ∂μ ≤
      ENNReal.ofReal (1 + Cg) * ∫⁻ z, ENNReal.ofReal (F z) ∂ν := by
    refine (lintegral_mono' hle le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul]
  calc (∫⁻ z, ENNReal.ofReal (F z) ∂μ).toReal
      ≤ (ENNReal.ofReal (1 + Cg) * ∫⁻ z, ENNReal.ofReal (F z) ∂ν).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    _ = (1 + Cg) * (∫⁻ z, ENNReal.ofReal (F z) ∂ν).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]

end CoulombCutoff
