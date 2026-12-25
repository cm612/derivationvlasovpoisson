module

public import ChaosF.Final.Proofs.SmcL3
public import ChaosF.Final.Proofs.SmcB
public import ChaosF.Final.Proofs.FluxFix
public import ChaosF.Final.Proofs.SmcXInt

/-! # Part F, `smc_fix` (L6b): the fixed-time gap bound for a core `K` by the coupling with the core.

On the coupling set `smc_G` the two flows agree on `[0,T]` (`smc_flow_eq`) and the `K`-force is the core force on the
occurring distances (`smc_pf_eq_newton`), so the `K`-gap integrand is the core gap along the core flow.  Off `smc_G` the gap
is `<= N (C₁ eps^-2 + C₀)` and `P(smc_G^c) <= C e^{-cp}` beats the power `N^{11/6}` (`smx_i_exp_bound`).  The core input is
the hypothesis `flx_Fix` (`flf_fix`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology
open ChaosF.Proofs

/-- `∑_i |F^K_i - E_t(X_i)|`, the particle gap for the force `K` (moved here from `SmcStmt`). -/
noncomputable def smc_gap {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ≥0∞ :=
  ∑ i, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ℝ≥0∞)

/-- The `K`-force equals the core force on configurations whose pairs are `>= r_N` apart. -/
theorem smc_pf_eq_newton {ζ : ℝ → ℝ} {β C₁ : ℝ} {N : ℕ} {K : Pos → Pos} (hK : smc_Core ζ β C₁ N K)
    (W : Config N) (hW : ∀ i j : Fin N, i ≠ j → smc_r N ≤ ‖(W i).1 - (W j).1‖) (i : Fin N) :
    CoulombCutoff.particleForce K W i = newtonForce ζ β W i := by
  unfold newtonForce CoulombCutoff.particleForce
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact hK.eq_core _ (hW i j (Finset.ne_of_mem_erase hj).symm)

/-- The particle force of a core `K` is bounded by `C₁ eps^(-2)`. -/
theorem smc_pf_bound {ζ : ℝ → ℝ} {β C₁ : ℝ} {N : ℕ} {K : Pos → Pos} (hK : smc_Core ζ β C₁ N K)
    (hN0 : 0 < N) (W : Config N) (i : Fin N) :
    ‖CoulombCutoff.particleForce K W i‖ ≤ C₁ * coreRadius β N ^ (-2 : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  unfold CoulombCutoff.particleForce
  rw [norm_smul, norm_inv, Real.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.univ.erase i, K ((W i).1 - (W j).1)‖ ≤ (N : ℝ) * (C₁ * coreRadius β N ^ (-2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ (fun j _ => hK.bounded _)).trans ?_)
    rw [nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hB : 0 ≤ C₁ * coreRadius β N ^ (-2 : ℝ) := (norm_nonneg _).trans (hK.bounded 0)
    exact mul_le_mul_of_nonneg_right hc hB
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((W i).1 - (W j).1)‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C₁ * coreRadius β N ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)
    _ = C₁ * coreRadius β N ^ (-2 : ℝ) := by field_simp

/-- The particle gap of a core `K` is bounded pointwise by `N (C₁ eps^-2 + C₀)`. -/
theorem smc_gap_le {ζ : ℝ → ℝ} {β C₁ T pad C₀ c₀ : ℝ} {N : ℕ} {K : Pos → Pos} (hK : smc_Core ζ β C₁ N K)
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) (hN0 : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) (W : Config N) :
    smc_gap K f t W ≤ ENNReal.ofReal ((N : ℝ) * (C₁ * coreRadius β N ^ (-2 : ℝ) + C₀)) := by
  unfold smc_gap
  have hB : 0 ≤ C₁ * coreRadius β N ^ (-2 : ℝ) := (norm_nonneg _).trans (hK.bounded 0)
  have hterm : ∀ i : Fin N, ((‖CoulombCutoff.particleForce K W i - E f t (W i).1‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal (C₁ * coreRadius β N ^ (-2 : ℝ) + C₀) := by
    intro i
    have hcoe : ((‖CoulombCutoff.particleForce K W i - E f t (W i).1‖₊ : NNReal) : ENNReal) =
        ENNReal.ofReal ‖CoulombCutoff.particleForce K W i - E f t (W i).1‖ := by
      rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    rw [hcoe]
    refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (smc_pf_bound hK hN0 W i) ?_))
    exact fi_E_bound hf ht _
  calc ∑ i, ((‖CoulombCutoff.particleForce K W i - E f t (W i).1‖₊ : NNReal) : ENNReal)
      ≤ ∑ _i : Fin N, ENNReal.ofReal (C₁ * coreRadius β N ^ (-2 : ℝ) + C₀) := Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal ((N : ℝ) * (C₁ * coreRadius β N ^ (-2 : ℝ) + C₀)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ENNReal.ofReal_natCast]

/-- `coreRadius^(-2) = N^(2 beta)`. -/
theorem smc_eps_pow {β : ℝ} {N : ℕ} (hN0 : 0 < N) : coreRadius β N ^ (-2 : ℝ) = (N : ℝ) ^ (2 * β) := by
  unfold coreRadius
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N)]
  congr 1
  ring

/-- The analytic core of the coupling tail: `N^(1/3) (C₁ N^(2β) + C₀) e^{-cp} <= (C₁ + C₀) K`. -/
theorem smc_tail_alg {β C₁ C₀ c : ℝ} (hβ : BetaRange β) (hC₁ : 1 ≤ C₁) (hC₀ : 0 < C₀) (hc : 0 < c) {K : ℝ}
    (hK : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-c * likelihoodScale N) ≤ K) {N : ℕ} (hN1 : 1 ≤ N) :
    ((C₁ * (N : ℝ) ^ (2 * β) + C₀) * Real.exp (-c * likelihoodScale N)) * (N : ℝ) ^ (1 / 3 : ℝ) ≤
      (C₁ + C₀) * K := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hE : 0 ≤ Real.exp (-c * likelihoodScale N) := (Real.exp_pos _).le
  have h1 : (N : ℝ) ^ (2 * β + 1 / 3) ≤ (N : ℝ) ^ (11 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [hβ.2])
  have h2 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (11 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hKN := hK N hN1
  have e1 : (N : ℝ) ^ (2 * β + 1 / 3) = (N : ℝ) ^ (2 * β) * (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_add hN0 _ _
  have e2 : (C₁ * (N : ℝ) ^ (2 * β) + C₀) * Real.exp (-c * likelihoodScale N) * (N : ℝ) ^ (1 / 3 : ℝ)
      = C₁ * ((N : ℝ) ^ (2 * β) * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-c * likelihoodScale N)
        + C₀ * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-c * likelihoodScale N) := by ring
  rw [e2]
  have p1 : C₁ * ((N : ℝ) ^ (2 * β) * (N : ℝ) ^ (1 / 3 : ℝ)) * Real.exp (-c * likelihoodScale N)
      ≤ C₁ * K := by
    rw [← e1]
    calc C₁ * (N : ℝ) ^ (2 * β + 1 / 3) * Real.exp (-c * likelihoodScale N)
        ≤ C₁ * ((N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-c * likelihoodScale N)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by
            exact mul_le_mul_of_nonneg_right h1 hE) (by linarith)
      _ ≤ C₁ * K := mul_le_mul_of_nonneg_left hKN (by linarith)
  have p2 : C₀ * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-c * likelihoodScale N) ≤ C₀ * K := by
    calc C₀ * (N : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-c * likelihoodScale N)
        ≤ C₀ * ((N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-c * likelihoodScale N)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hE) hC₀.le
      _ ≤ C₀ * K := mul_le_mul_of_nonneg_left hKN hC₀.le
  linarith

/-- **smc_fix** (L6b): the fixed-time gap bound for the cores `K`, from the core bound `flx_Fix` by the coupling. -/
theorem smc_fix (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hFx : flx_Fix ζ β T pad C₀ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      ∀ K : Pos → Pos, smc_Core ζ β C₁ N K → ∀ t ∈ Icc 0 T,
      ∫⁻ Z, smc_gap K f t Z ∂(General.particleLaw (N := N) K f t) ≤
        ENNReal.ofReal (C * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
  obtain ⟨Cf, hCf, hF⟩ := hFx
  obtain ⟨Cg, cg, hCg, hcg, hG⟩ := smc_G_compl ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hMR
  obtain ⟨Kx, hKx0, hKx⟩ := ChaosF.Proofs.SmcX.smx_i_exp_bound cg hcg
  have hC1 : 0 < C₁ := by linarith
  have hCK : 0 ≤ Cg * (C₁ + C₀) * Kx := mul_nonneg (mul_nonneg hCg.le (by linarith)) hKx0
  refine ⟨Cf + Cg * (C₁ + C₀) * Kx, add_pos_of_pos_of_nonneg hCf hCK, fun f hf N hN K hK t ht => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hfl : Measurable (fun Z : Config N => General.flow K t Z) :=
    (ChaosF.BarrierProofs.bf_flow_general K (smc_flowKernel ζ hζ β C₁ N hN1 K hK) N hN1).2.2.2.1.comp
      (measurable_const.prodMk measurable_id)
  have hflt : Measurable (particleFlow ζ β t : Config N → Config N) :=
    (tag_flow_meas ζ hζ β hN1).comp (measurable_const.prodMk measurable_id)
  have hgm : Measurable (fun Z : Config N => flx_gap ζ β f t Z) := by
    have hfun : (fun Z : Config N => flx_gap ζ β f t Z) = (fun Z : Config N => flx_gap ζ β (fi_f T f) t Z) :=
      funext fun Z => (fi_gap_eq ht Z).symm
    rw [hfun]
    exact fi_gapZ_meas hζ hf hN0 t
  have hh : Measurable (fun Z : Config N => flx_gap ζ β f t (particleFlow ζ β t Z)) := hgm.comp hflt
  set Bpt : ℝ := (N : ℝ) * (C₁ * coreRadius β N ^ (-2 : ℝ) + C₀) with hBpt
  have hBpt0 : 0 ≤ Bpt := by
    have hB : 0 ≤ C₁ * coreRadius β N ^ (-2 : ℝ) := by
      rw [smc_eps_pow hN0]; exact mul_nonneg (by linarith) (Real.rpow_nonneg hNR.le _)
    exact mul_nonneg hNR.le (by linarith)
  -- the pointwise comparison of the `K`-gap with the core gap plus the bad indicator
  have hpt : ∀ Z : Config N, smc_gap K f t (General.flow K t Z) ≤
      flx_gap ζ β f t (particleFlow ζ β t Z) + (smc_G (N := N) ζ β T K)ᶜ.indicator (fun _ => ENNReal.ofReal Bpt) Z := by
    intro Z
    by_cases hZ : Z ∈ smc_G (N := N) ζ β T K
    · rw [smc_flow_eq ζ hζ β C₁ T N hN1 K hK Z hZ t ht,
        Set.indicator_of_notMem (show Z ∉ (smc_G (N := N) ζ β T K)ᶜ from fun h => h hZ), add_zero]
      unfold smc_gap flx_gap
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      rw [smc_pf_eq_newton hK (particleFlow ζ β t Z) (fun i j hij => hZ.1.2 i j hij t ht) i]
    · rw [Set.indicator_of_mem (show Z ∈ (smc_G (N := N) ζ β T K)ᶜ from hZ)]
      exact (smc_gap_le hK hf hN0 ht _).trans le_add_self
  have hmapLE : ∫⁻ Z, smc_gap K f t Z ∂(General.particleLaw (N := N) K f t) ≤
      ∫⁻ Z, smc_gap K f t (General.flow K t Z) ∂(productLaw f 0 N) := by
    unfold General.particleLaw
    exact lintegral_map_le _ hfl.aemeasurable
  have hint : ∫⁻ Z, smc_gap K f t (General.flow K t Z) ∂(productLaw f 0 N) ≤
      ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N) +
        ∫⁻ Z, (smc_G (N := N) ζ β T K)ᶜ.indicator (fun _ => ENNReal.ofReal Bpt) Z ∂(productLaw f 0 N) := by
    calc ∫⁻ Z, smc_gap K f t (General.flow K t Z) ∂(productLaw f 0 N)
        ≤ ∫⁻ Z, (flx_gap ζ β f t (particleFlow ζ β t Z) +
            (smc_G (N := N) ζ β T K)ᶜ.indicator (fun _ => ENNReal.ofReal Bpt) Z) ∂(productLaw f 0 N) :=
          lintegral_mono hpt
      _ = _ := lintegral_add_left hh _
  have hind : ∫⁻ Z, (smc_G (N := N) ζ β T K)ᶜ.indicator (fun _ => ENNReal.ofReal Bpt) Z ∂(productLaw f 0 N)
      ≤ ENNReal.ofReal Bpt * productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ :=
    lintegral_indicator_const_le _ _
  have hGb := hG f hf N hN K hK
  -- the exponential tail times the polynomial prefactor
  have hKey : Bpt * (Cg * Real.exp (-cg * likelihoodScale N)) ≤ Cg * (C₁ + C₀) * Kx *
      ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hε := smc_eps_pow (β := β) hN0
    have hBpt' : Bpt = (N : ℝ) * (C₁ * (N : ℝ) ^ (2 * β) + C₀) := by rw [hBpt, hε]
    have hY : (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [Real.rpow_neg hNR.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hNR _).ne']
    have htail := smc_tail_alg hβ hC₁ hC hcg hKx hN1
    have hcoef : 0 ≤ Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
      have : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hNR.le _
      exact mul_nonneg (mul_nonneg hCg.le hNR.le) this
    have eqA : (N : ℝ) * (C₁ * (N : ℝ) ^ (2 * β) + C₀) * (Cg * Real.exp (-cg * likelihoodScale N)) =
        (Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
          (((C₁ * (N : ℝ) ^ (2 * β) + C₀) * Real.exp (-cg * likelihoodScale N)) * (N : ℝ) ^ (1 / 3 : ℝ)) := by
      have h' : (Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
          (((C₁ * (N : ℝ) ^ (2 * β) + C₀) * Real.exp (-cg * likelihoodScale N)) * (N : ℝ) ^ (1 / 3 : ℝ)) =
          (N : ℝ) * (C₁ * (N : ℝ) ^ (2 * β) + C₀) * (Cg * Real.exp (-cg * likelihoodScale N)) *
            ((N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      rw [h', hY, mul_one]
    rw [hBpt', eqA]
    calc (Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
          (((C₁ * (N : ℝ) ^ (2 * β) + C₀) * Real.exp (-cg * likelihoodScale N)) * (N : ℝ) ^ (1 / 3 : ℝ))
        ≤ (Cg * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ((C₁ + C₀) * Kx) :=
          mul_le_mul_of_nonneg_left htail hcoef
      _ = Cg * (C₁ + C₀) * Kx * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
  have hA : ENNReal.ofReal Bpt * productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ ≤
      ENNReal.ofReal (Cg * (C₁ + C₀) * Kx * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    calc ENNReal.ofReal Bpt * productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ
        ≤ ENNReal.ofReal Bpt * ENNReal.ofReal (Cg * Real.exp (-cg * likelihoodScale N)) :=
          mul_le_mul_of_nonneg_left hGb (by positivity)
      _ = ENNReal.ofReal (Bpt * (Cg * Real.exp (-cg * likelihoodScale N))) :=
          (ENNReal.ofReal_mul hBpt0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hKey
  have hYX : (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) := by
    have : 0 ≤ likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (inv_nonneg.2 hNR.le) (sq_nonneg _))
    linarith
  have hY0 : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := mul_nonneg hNR.le (Real.rpow_nonneg hNR.le _)
  have hX : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
      likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) := hY0.trans hYX
  have hFb := hF f hf N hN t ht
  rw [flf_lint_map hζ hf hN ht] at hFb
  calc ∫⁻ Z, smc_gap K f t Z ∂(General.particleLaw (N := N) K f t)
      ≤ ∫⁻ Z, smc_gap K f t (General.flow K t Z) ∂(productLaw f 0 N) := hmapLE
    _ ≤ ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N) +
        ∫⁻ Z, (smc_G (N := N) ζ β T K)ᶜ.indicator (fun _ => ENNReal.ofReal Bpt) Z ∂(productLaw f 0 N) := hint
    _ ≤ ∫⁻ Z, flx_gap ζ β f t (particleFlow ζ β t Z) ∂(productLaw f 0 N) +
        ENNReal.ofReal (Cg * (C₁ + C₀) * Kx * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := add_le_add le_rfl (hind.trans hA)
    _ ≤ ENNReal.ofReal (Cf * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) +
        ENNReal.ofReal (Cg * (C₁ + C₀) * Kx * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)))) := add_le_add hFb le_rfl
    _ ≤ ENNReal.ofReal (Cf * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) +
        ENNReal.ofReal (Cg * (C₁ + C₀) * Kx * (((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hYX hCK))
    _ = ENNReal.ofReal ((Cf + Cg * (C₁ + C₀) * Kx) * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
          likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hCf.le hX) (mul_nonneg hCK hX)]
        congr 1
        ring

end ChaosF
