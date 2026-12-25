module

public import ChaosF.Final.Proofs.SmcXDual

/-! # Part F, flux correction (F4): the time integral of `N^-1 A_t` is `<= C D`.

The bad event of `smx_Int` has probability `<= C e^{-c p}`; off it the time integral of the particle gap is
`<= C N D`, and on it the gap is bounded by the polynomial force cap times `T`. Tonelli in `(t, Z)` turns the time
integral of `A_t` into the particle expectation of the time integral of the gap. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter Metric
open scoped ENNReal

/-- The time clamp into `[0,T]`. -/
noncomputable def smx_i_clamp (T : ℝ) (t : ℝ) : ℝ := max 0 (min t T)

lemma smx_i_clamp_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : smx_i_clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩

lemma smx_i_clamp_eq {T t : ℝ} (ht : t ∈ Icc 0 T) : smx_i_clamp T t = t := by
  unfold smx_i_clamp
  rw [min_eq_left ht.2, max_eq_right ht.1]

lemma smx_i_clamp_cont (T : ℝ) : Continuous (smx_i_clamp T) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The datum with its time slices clamped into `[0,T]` (jointly measurable, and equal to `f` on `[0,T]`). -/
noncomputable def smx_i_f (T : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → ℝ := fun s => f (smx_i_clamp T s)

lemma smx_i_cont {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    Continuous (fun q : ℝ × Phase => f (smx_i_clamp T q.1) q.2) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hmaps : ∀ q : ℝ × Phase, (smx_i_clamp T q.1, q.2) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) :=
    fun q => ⟨smx_htp hf (smx_i_clamp_mem hf.T_pos q.1), mem_univ _⟩
  exact hc.comp_continuous (((smx_i_clamp_cont T).comp continuous_fst).prodMk continuous_snd) hmaps

lemma smx_i_cont2 {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    Continuous (fun q : (ℝ × Pos) × Pos => f (smx_i_clamp T q.1.1) (q.1.2, q.2)) :=
  (smx_i_cont hf).comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

lemma smx_i_rho_meas {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    Measurable (fun p : ℝ × Pos => ∫ v : Pos, f (smx_i_clamp T p.1) (p.2, v)) :=
  (smx_i_cont2 hf).stronglyMeasurable.integral_prod_right'.measurable

lemma smx_i_E_meas {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    Measurable (fun p : ℝ × Pos => E (smx_i_f T f) p.1 p.2) := by
  have hρ : Measurable (fun q : (ℝ × Pos) × Pos => ∫ v : Pos, f (smx_i_clamp T q.1.1) (q.2, v)) :=
    (smx_i_rho_meas hf).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hK : Measurable (fun q : (ℝ × Pos) × Pos => CoulombCutoff.coulombKernel 1 (q.1.2 - q.2)) :=
    smx_r_K_meas.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hG : Measurable (fun q : (ℝ × Pos) × Pos =>
      (∫ v : Pos, f (smx_i_clamp T q.1.1) (q.2, v)) • CoulombCutoff.coulombKernel 1 (q.1.2 - q.2)) :=
    hρ.smul hK
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

lemma smx_i_E_eq {T t : ℝ} {f : ℝ → Phase → ℝ} (ht : t ∈ Icc 0 T) (x : Pos) :
    E (smx_i_f T f) t x = E f t x := by
  simp only [E, CoulombCutoff.selfField, CoulombCutoff.spatialDensity, smx_i_f, smx_i_clamp_eq ht]

lemma smx_i_E_bound {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Pos) : ‖E f t x‖ ≤ C₀ := by
  have h := hf.field_score_derivatives t (smx_htp hf ht) (x, 0) 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero] at h
  have h' : ‖E f t x‖ + ‖score f t (x, 0)‖ ≤ C₀ := h
  linarith [norm_nonneg (score f t (x, 0))]

lemma smx_i_gap_meas {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {β T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) :
    Measurable (fun q : ℝ × Config N => smx_gap K (smx_i_f T f) q.1 (General.flow K q.1 q.2)) := by
  unfold smx_gap
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have hfl := smx_flow_joint hK hN1
  have hN_i : Measurable (fun q : ℝ × Config N => CoulombCutoff.particleForce K (General.flow K q.1 q.2) i) :=
    (smx_d_newton_meas hK hN0 i).comp hfl
  have hpos : Measurable (fun q : ℝ × Config N => ((General.flow K q.1 q.2) i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp hfl)
  have hE_i : Measurable (fun q : ℝ × Config N => E (smx_i_f T f) q.1 ((General.flow K q.1 q.2) i).1) :=
    (smx_i_E_meas hf).comp (measurable_fst.prodMk hpos)
  exact measurable_coe_nnreal_ennreal.comp (hN_i.sub hE_i).nnNorm

lemma smx_i_gap_eq {K : Pos → Pos} {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T)
    (Z : Config N) : smx_gap K (smx_i_f T f) t Z = smx_gap K f t Z := by
  unfold smx_gap
  simp only [smx_i_E_eq ht]

lemma smx_i_gap_le {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {β T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN0 : 0 < N) {t : ℝ} (ht : t ∈ Icc 0 T) (Z : Config N) :
    smx_gap K f t Z ≤ ENNReal.ofReal ((N : ℝ) * (CK / ε ^ 2 + C₀)) := by
  unfold smx_gap
  have hC0 : 0 ≤ C₀ := hf.C_pos.le
  have hterm : ∀ i : Fin N, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal (CK / ε ^ 2 + C₀) := by
    intro i
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [coe_nnNorm]
    calc ‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖
        ≤ ‖CoulombCutoff.particleForce K Z i‖ + ‖E f t (Z i).1‖ := norm_sub_le _ _
      _ ≤ CK / ε ^ 2 + C₀ := add_le_add (smx_d_newton_bound hK hN0 i Z) (smx_i_E_bound hf ht _)
  calc ∑ i, ((‖CoulombCutoff.particleForce K Z i - E f t (Z i).1‖₊ : NNReal) : ENNReal)
      ≤ ∑ _i : Fin N, ENNReal.ofReal (CK / ε ^ 2 + C₀) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal ((N : ℝ) * (CK / ε ^ 2 + C₀)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma smx_i_eps_bound {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) (CK : ℝ) :
    CK / (coreRadius β N) ^ 2 ≤ |CK| * (N : ℝ) ^ (3 / 2 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have hε2 : (coreRadius β N) ^ 2 = (N : ℝ) ^ (-(2 * β)) := by
    unfold coreRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    ring
  have hεpos : 0 < (coreRadius β N) ^ 2 := by
    unfold coreRadius; positivity
  have hprod : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(2 * β)) := by
    rw [← Real.rpow_add hx0]
    apply Real.one_le_rpow hx1
    linarith [hβ.2]
  rw [div_le_iff₀ hεpos, hε2]
  nlinarith [hprod, abs_nonneg CK, le_abs_self CK]

lemma smx_i_exp_bound (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-c * likelihoodScale N) ≤ K := by
  refine ⟨((Nat.factorial 20 : ℕ) : ℝ) / c ^ 20, by positivity, fun N hN => ?_⟩
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have ha : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := rfl
  have ha' : (100315 * eta : ℝ) = 100315 / 1000000 := by unfold eta; norm_num
  set a : ℝ := 100315 * eta with hadef
  set y : ℝ := c * (N : ℝ) ^ a with hy
  have hxa0 : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hx0 a
  have hy0 : 0 < y := by rw [hy]; positivity
  have hneg : -c * likelihoodScale N = -y := by rw [ha, hy]; ring
  rw [hneg]
  have h1 : y ^ 20 / (Nat.factorial 20 : ℝ) ≤ Real.exp y := Real.pow_div_factorial_le_exp (x := y) hy0.le 20
  have hpos : 0 < y ^ 20 / (Nat.factorial 20 : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial 20 : ℝ) := by exact_mod_cast Nat.factorial_pos 20
    positivity
  have h2 : Real.exp (-y) ≤ (Nat.factorial 20 : ℝ) / y ^ 20 := by
    rw [Real.exp_neg]
    have := inv_anti₀ hpos h1
    rw [inv_div] at this
    exact this
  have hyy : y ^ 20 = c ^ 20 * (N : ℝ) ^ (a * ((20 : ℕ) : ℝ)) := by
    rw [hy, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ a) 20, ← Real.rpow_mul hx0.le]
  have key : (N : ℝ) ^ (11 / 6 : ℝ) * ((Nat.factorial 20 : ℝ) / y ^ 20) =
      ((Nat.factorial 20 : ℝ) / c ^ 20) * (N : ℝ) ^ ((11 / 6 : ℝ) - a * ((20 : ℕ) : ℝ)) := by
    rw [Real.rpow_sub hx0, hyy]
    have hc0 : c ^ 20 ≠ 0 := by positivity
    have hN0' : (N : ℝ) ^ (a * ((20 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    field_simp
  have hexp : (11 / 6 : ℝ) - a * ((20 : ℕ) : ℝ) ≤ 0 := by
    rw [ha']; norm_num
  have hle : (N : ℝ) ^ ((11 / 6 : ℝ) - a * ((20 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 hexp
  have hK0 : (0 : ℝ) ≤ ((Nat.factorial 20 : ℕ) : ℝ) / c ^ 20 := by positivity
  calc (N : ℝ) ^ (11 / 6 : ℝ) * Real.exp (-y)
      ≤ (N : ℝ) ^ (11 / 6 : ℝ) * ((Nat.factorial 20 : ℝ) / y ^ 20) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
    _ = ((Nat.factorial 20 : ℝ) / c ^ 20) * (N : ℝ) ^ ((11 / 6 : ℝ) - a * ((20 : ℕ) : ℝ)) := key
    _ ≤ ((Nat.factorial 20 : ℝ) / c ^ 20) * 1 := mul_le_mul_of_nonneg_left hle hK0
    _ = ((Nat.factorial 20 : ℕ) : ℝ) / c ^ 20 := mul_one _

lemma smx_i_gapZ_meas {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {β T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN0 : 0 < N) (t : ℝ) :
    Measurable (fun Z : Config N => smx_gap K (smx_i_f T f) t Z) := by
  unfold smx_gap
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have hN_i : Measurable (fun Z : Config N => CoulombCutoff.particleForce K Z i) := smx_d_newton_meas hK hN0 i
  have hpos : Measurable (fun Z : Config N => (Z i).1) := measurable_fst.comp (measurable_pi_apply i)
  have hE_i : Measurable (fun Z : Config N => E (smx_i_f T f) t (Z i).1) :=
    (smx_i_E_meas hf).comp (measurable_const.prodMk hpos)
  exact measurable_coe_nnreal_ennreal.comp (hN_i.sub hE_i).nnNorm

lemma smx_i_eps_le_one {β : ℝ} {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- The Int input, quantified over the force bundle at each `N`. -/
def smx_Int (ζ : ℝ → ℝ) (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K →
      (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

theorem smx_F4_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ C₁ : ℝ) (hβ : BetaRange β)
    (hI : smx_Int ζ β T pad C₀ c₀ C₁) (CB : ℝ) :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K →
        ∫⁻ t in Icc 0 T, (ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) ≤
          ENNReal.ofReal (C4 * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, c, hC, hc, hbad⟩ := hI
  obtain ⟨Kx, hK0, hKx⟩ := smx_i_exp_bound c hc
  refine ⟨C + (|C₁| + |C₀|) * |T| * C * Kx + |CB| * |T| + 1, ?_, ?_⟩
  · have h1 : 0 ≤ (|C₁| + |C₀|) * |T| * C * Kx :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (abs_nonneg T)) hC.le) hK0
    have h2 : 0 ≤ |CB| * |T| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  intro f hf N hN K hKc
  have hK := smx_force_of_core ζ hζ β C₁ N (by omega) K hKc
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hT : 0 < T := hf.T_pos
  have hC0 : 0 ≤ C₀ := hf.C_pos.le
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  haveI := tag_productLaw_prob hf N
  -- the time-slice representation of the gap
  have hgE : ∀ t ∈ Icc 0 T, smx_A K f N t =
      ∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N) := by
    intro t ht
    unfold smx_A General.particleLaw
    have h1 : ∫⁻ Z, smx_gap K f t Z ∂((productLaw f 0 N).map (General.flow K t)) =
        ∫⁻ Z, smx_gap K (smx_i_f T f) t Z ∂((productLaw f 0 N).map (General.flow K t)) :=
      lintegral_congr fun Z => (smx_i_gap_eq ht Z).symm
    have hflow : Measurable (General.flow K t) :=
      (smx_flow_joint hK hN1).comp (measurable_const.prodMk measurable_id)
    rw [h1]
    exact lintegral_map (smx_i_gapZ_meas (β := β) hK hf hN0 t) hflow
  -- joint measurability of the gap in (t, Z)
  have hjoint := smx_i_gap_meas (β := β) hK hf hN1 hN0
  have hGt : Measurable (fun t : ℝ =>
      ∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N)) :=
    hjoint.lintegral_prod_right'
  have hGeq : ∀ Z : Config N, ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z) =
      ∫⁻ t in Icc 0 T, smx_gap K (smx_i_f T f) t (General.flow K t Z) :=
    fun Z => setLIntegral_congr_fun measurableSet_Icc (fun t ht => (smx_i_gap_eq ht _).symm)
  have hGm : Measurable (fun Z : Config N => ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) := by
    have hfun : (fun Z : Config N => ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) =
        (fun Z : Config N => ∫⁻ t in Icc 0 T, smx_gap K (smx_i_f T f) t (General.flow K t Z)) :=
      funext hGeq
    rw [hfun]
    exact (hjoint.comp measurable_swap).lintegral_prod_right'
  -- the swap (Tonelli) identity
  have hswap : ∫⁻ t in Icc 0 T, ∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N) =
      ∫⁻ Z, (∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) ∂(productLaw f 0 N) := by
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    exact lintegral_congr fun Z => (hGeq Z).symm
  have hBad : MeasurableSet {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
      ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} :=
    measurableSet_lt measurable_const hGm
  have hMb0 : 0 ≤ (N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀) :=
    mul_nonneg hNr.le (add_nonneg ((norm_nonneg _).trans (hK.bound 0)) hC0)
  -- pointwise: the time integral of the gap is at most the good bound plus the bad cap
  have hpt : ∀ Z : Config N, ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z) ≤
      ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
        Set.indicator {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)}
          (fun _ => ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T)) Z := by
    intro Z
    by_cases hZ : ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
        ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)
    · rw [Set.indicator_of_mem (show Z ∈ {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
          ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} from hZ)]
      have hle : ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z) ≤
          ∫⁻ _t in Icc 0 T, ENNReal.ofReal ((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) :=
        setLIntegral_mono' measurableSet_Icc (fun t ht => smx_i_gap_le (β := β) hK hf hN0 ht (General.flow K t Z))
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hMb0] at hle
      exact hle.trans le_add_self
    · push_neg at hZ
      rw [Set.indicator_of_notMem (fun h => (not_lt.mpr hZ) h), add_zero]
      exact hZ
  -- integrate over the particle law: the bad event has probability <= C e^{-c p}
  have hbadN := hbad f hf N hN K hKc
  have hint : ∫⁻ Z, (∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) ∂(productLaw f 0 N) ≤
      ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
        ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) *
          (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
            ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} := by
    calc ∫⁻ Z, (∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) ∂(productLaw f 0 N)
        ≤ ∫⁻ Z, (ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
            Set.indicator {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
              ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)}
              (fun _ => ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T)) Z)
            ∂(productLaw f 0 N) := lintegral_mono hpt
      _ = ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
            ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) *
              (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
                ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const hBad]
  -- the real estimate
  set e : ℝ := Real.exp (-c * likelihoodScale N) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hD0 : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hNr _
  have hD : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (11 / 6 : ℝ) := by
    rw [← Real.rpow_add hNr]; norm_num
  have hXle : C₁ / (coreRadius β N) ^ 2 + C₀ ≤ (|C₁| + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 := smx_i_eps_bound hβ hN1 C₁
    have h2 : C₀ ≤ |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by
      have := smx_i_eps_le_one (β := β) hN1
      nlinarith [abs_nonneg C₀, le_abs_self C₀]
    have h3 : (|C₁| + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ) =
        |C₁| * (N : ℝ) ^ (3 / 2 : ℝ) + |C₀| * (N : ℝ) ^ (3 / 2 : ℝ) := by ring
    linarith
  have hreal : (N : ℝ)⁻¹ * (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T * (C * e)) ≤
      (|C₁| + |C₀|) * |T| * C * Kx * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hTC : 0 ≤ T * (C * e) := mul_nonneg hT.le (mul_nonneg hC.le he0)
    have hlhs : (N : ℝ)⁻¹ * (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T * (C * e)) =
        (C₁ / (coreRadius β N) ^ 2 + C₀) * (T * (C * e)) := by
      rw [show ((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T * (C * e) =
        (N : ℝ) * ((C₁ / (coreRadius β N) ^ 2 + C₀) * (T * (C * e))) by ring, ← mul_assoc,
        inv_mul_cancel₀ hNr.ne', one_mul]
    rw [hlhs]
    calc (C₁ / (coreRadius β N) ^ 2 + C₀) * (T * (C * e))
        ≤ ((|C₁| + |C₀|) * (N : ℝ) ^ (3 / 2 : ℝ)) * (T * (C * e)) :=
          mul_le_mul_of_nonneg_right hXle hTC
      _ = (|C₁| + |C₀|) * T * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * ((N : ℝ) ^ (11 / 6 : ℝ) * e)) := by
          rw [hD]; ring
      _ ≤ (|C₁| + |C₀|) * T * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by positivity) hT.le) hC.le)
          exact mul_le_mul_of_nonneg_left (hKx N hN1) hD0.le
      _ ≤ (|C₁| + |C₀|) * |T| * C * Kx * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
          have hTa : T ≤ |T| := le_abs_self T
          have hpos8 : (0 : ℝ) ≤ (|C₁| + |C₀|) * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) :=
            mul_nonneg (mul_nonneg (by positivity) hC.le) (mul_nonneg hD0.le hK0)
          have h1 : (|C₁| + |C₀|) * T * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) ≤
              (|C₁| + |C₀|) * |T| * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) := by
            have hm : 0 ≤ (|C₁| + |C₀|) * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) := hpos8
            calc (|C₁| + |C₀|) * T * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx)
                = ((|C₁| + |C₀|) * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx)) * T := by ring
              _ ≤ ((|C₁| + |C₀|) * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx)) * |T| :=
                  mul_le_mul_of_nonneg_left hTa hm
              _ = (|C₁| + |C₀|) * |T| * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) := by ring
          have h2 : (|C₁| + |C₀|) * |T| * C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) * Kx) =
              (|C₁| + |C₀|) * |T| * C * Kx * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
          linarith
  -- ENNReal bookkeeping
  have hCD : (N : ℝ)⁻¹ * (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) = C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) = (N : ℝ) * (C * (N : ℝ) ^ (-(1 / 3 : ℝ))) by ring,
      ← mul_assoc, inv_mul_cancel₀ hNr.ne', one_mul]
  have hCB : CB * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ |CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self CB) hD0.le
  have hMT : 0 ≤ ((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T := mul_nonneg hMb0 hT.le
  have hCe : 0 ≤ C * e := mul_nonneg hC.le he0
  have hbadE : (productLaw f 0 N) {Z : Config N | ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) <
      ∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)} ≤ ENNReal.ofReal (C * e) := hbad f hf N hN K hKc
  have hint2 : ∫⁻ Z, (∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) ∂(productLaw f 0 N) ≤
      ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
        ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * ENNReal.ofReal (C * e) :=
    hint.trans (by gcongr)
  have hinvN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hNr.le
  have eA : ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) =
      ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    rw [← ENNReal.ofReal_mul hinvN, hCD]
  have eB : ENNReal.ofReal ((N : ℝ)⁻¹) *
      (ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * ENNReal.ofReal (C * e)) =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ((((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * (C * e))) := by
    rw [← ENNReal.ofReal_mul hMT, ← ENNReal.ofReal_mul hinvN]
  have eC : ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T ≤
      ENNReal.ofReal (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T) := by
    calc ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T
        ≤ ENNReal.ofReal (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCB) zero_le
      _ = ENNReal.ofReal (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) hD0.le)]
  have hTT : |CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T ≤ |CB| * |T| * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    calc |CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T
        = (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ))) * T := rfl
      _ ≤ (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ))) * |T| :=
          mul_le_mul_of_nonneg_left (le_abs_self T) (mul_nonneg (abs_nonneg _) hD0.le)
      _ = |CB| * |T| * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  have hexp : (C + (|C₁| + |C₀|) * |T| * C * Kx + |CB| * |T| + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ)) =
      C * (N : ℝ) ^ (-(1 / 3 : ℝ)) + (|C₁| + |C₀|) * |T| * C * Kx * (N : ℝ) ^ (-(1 / 3 : ℝ)) +
        |CB| * |T| * (N : ℝ) ^ (-(1 / 3 : ℝ)) + (N : ℝ) ^ (-(1 / 3 : ℝ)) := by ring
  have hY : 0 ≤ ((N : ℝ)⁻¹ * ((((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * (C * e))) :=
    mul_nonneg hinvN (mul_nonneg hMT hCe)
  have hCD0 : 0 ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ)) := mul_nonneg hC.le hD0.le
  have hXB : 0 ≤ |CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T := mul_nonneg (mul_nonneg (abs_nonneg _) hD0.le) hT.le
  have hfin : ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
      ENNReal.ofReal ((N : ℝ)⁻¹ * ((((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * (C * e))) +
      ENNReal.ofReal (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T) ≤
      ENNReal.ofReal ((C + (|C₁| + |C₀|) * |T| * C * Kx + |CB| * |T| + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := by
    rw [← ENNReal.ofReal_add hCD0 hY, ← ENNReal.ofReal_add (add_nonneg hCD0 hY) hXB]
    apply ENNReal.ofReal_le_ofReal
    linarith [hreal, hTT, hexp, hD0]
  calc (∫⁻ t in Icc 0 T, (ENNReal.ofReal ((N : ℝ)⁻¹) * smx_A K f N t +
        ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))))
      = ∫⁻ t in Icc 0 T, (ENNReal.ofReal ((N : ℝ)⁻¹) *
          (∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N)) +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :=
        setLIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hgE t ht])
    _ = (∫⁻ t in Icc 0 T, ENNReal.ofReal ((N : ℝ)⁻¹) *
          (∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N))) +
            (∫⁻ _t in Icc 0 T, ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ)))) :=
        lintegral_add_right _ measurable_const
    _ = ENNReal.ofReal ((N : ℝ)⁻¹) *
          (∫⁻ t in Icc 0 T, (∫⁻ Z, smx_gap K (smx_i_f T f) t (General.flow K t Z) ∂(productLaw f 0 N))) +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T := by
        rw [lintegral_const_mul _ hGt, setLIntegral_const, Real.volume_Icc, sub_zero]
    _ = ENNReal.ofReal ((N : ℝ)⁻¹) *
          (∫⁻ Z, (∫⁻ t in Icc 0 T, smx_gap K f t (General.flow K t Z)) ∂(productLaw f 0 N)) +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T := by
        rw [hswap]
    _ ≤ ENNReal.ofReal ((N : ℝ)⁻¹) * (ENNReal.ofReal (C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
          ENNReal.ofReal (((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * ENNReal.ofReal (C * e)) +
          ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T := by
        gcongr
    _ = ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
          ENNReal.ofReal ((N : ℝ)⁻¹ * ((((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * (C * e))) +
            ENNReal.ofReal (CB * (N : ℝ) ^ (-(1 / 3 : ℝ))) * ENNReal.ofReal T := by
        rw [mul_add, eA, eB]
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ))) +
          ENNReal.ofReal ((N : ℝ)⁻¹ * ((((N : ℝ) * (C₁ / (coreRadius β N) ^ 2 + C₀)) * T) * (C * e))) +
            ENNReal.ofReal (|CB| * (N : ℝ) ^ (-(1 / 3 : ℝ)) * T) := by
        gcongr
    _ ≤ ENNReal.ofReal ((C + (|C₁| + |C₀|) * |T| * C * Kx + |CB| * |T| + 1) * (N : ℝ) ^ (-(1 / 3 : ℝ))) := hfin

end ChaosF.Proofs.SmcX
