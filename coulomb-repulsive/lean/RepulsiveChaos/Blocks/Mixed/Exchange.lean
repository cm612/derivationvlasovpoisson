module
public import RepulsiveChaos.Blocks.Mixed.Kernel
public import RepulsiveChaos.Blocks.Mixed.Path

/-! Exchange of sums and integrals, error integrands and scales for the mixed impulse split
(MS22-MS26 of `harness/blueprint/lean/MixedSplit.lean`). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set Filter Topology
open Classical


lemma ms25_tendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun N : ℕ => logScale N * (N : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have hq : 0 < p / 2 := by positivity
  have hC : 0 ≤ (2:ℝ) ^ (p/2) / (p/2) := by positivity
  have hup : Tendsto (fun N : ℕ => (2:ℝ) ^ (p/2) / (p/2) * (N : ℝ) ^ (-(p/2))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul ((2:ℝ) ^ (p/2) / (p/2))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (1:ℝ) ≤ 2 * N := by linarith
    have : 0 ≤ logScale N := Real.log_nonneg h1
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0:ℝ) < N := by linarith
    have e1 : ((2:ℝ) * N) ^ (p/2) = 2 ^ (p/2) * (N:ℝ) ^ (p/2) := Real.mul_rpow (by norm_num) hNpos.le
    have e2 : (N:ℝ) ^ (p/2) * (N:ℝ) ^ (-p) = (N:ℝ) ^ (-(p/2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hlog : logScale N ≤ ((2:ℝ) * N) ^ (p/2) / (p/2) := Real.log_le_rpow_div (by positivity) hq
    calc logScale N * (N:ℝ) ^ (-p) ≤ (((2:ℝ) * N) ^ (p/2) / (p/2)) * (N:ℝ) ^ (-p) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = (2:ℝ) ^ (p/2) / (p/2) * ((N:ℝ) ^ (p/2) * (N:ℝ) ^ (-p)) := by rw [e1]; ring
      _ = (2:ℝ) ^ (p/2) / (p/2) * (N:ℝ) ^ (-(p/2)) := by rw [e2]


lemma ms25_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ logScale N := by
  have : (1:ℝ) ≤ 2 * N := by have : (1:ℝ) ≤ N := by exact_mod_cast hN
                             linarith
  exact Real.log_nonneg this

lemma ms25_H (N : ℕ) (hN : 0 < (N:ℝ)) : blockH N = (N:ℝ) ^ (-1/6:ℝ) := by
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; norm_num

lemma ms25_lambda (δ : ℝ) (N : ℕ) (hN : 0 < (N:ℝ)) :
    localLambda δ N = (N:ℝ) ^ (-1/6 - 49/50*δ) := by
  have hpos : 0 ≤ charge N / coreRadius δ N := by unfold charge coreRadius; positivity
  have h1 : (N:ℝ)⁻¹ = (N:ℝ) ^ (-1:ℝ) := (Real.rpow_neg_one _).symm
  have h2 : ((N:ℝ) ^ (-1/12-δ/100)) ^ 2 = (N:ℝ) ^ (2*(-1/12-δ/100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  unfold localLambda scatterS
  rw [Real.sq_sqrt hpos]
  unfold charge coreRadius bumpW
  rw [h1, h2, ← Real.rpow_sub hN, ← Real.rpow_sub hN]
  congr 1; ring

/-- (MS25) The smallness conditions for large `N`: `4 K L (C₀ H) ≤ W/4` and `4 K L ⌈C* N^{1/6-δ/8}⌉₊ λ ≤ 1` eventually (`H/W = N^{-1/12+δ/100}`, `λ = N^{-1/6-0.98δ}`). -/
theorem mixed_small_scales (δ Cstar C₀ K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      4 * K * logScale N * (C₀ * blockH N) ≤ bumpW δ N / 4 ∧
      4 * K * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤ 1 := by
  have hp1pos : 0 < 1/12 - δ/100 := by linarith
  have hp2pos : 0 < 221/200 * δ := by positivity
  have hEA : ∀ᶠ N : ℕ in atTop, (16 * (|K| * |C₀|)) * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) < 1 := by
    have h := (ms25_tendsto _ hp1pos).const_mul (16 * (|K| * |C₀|))
    rw [mul_zero] at h; exact h.eventually_lt_const one_pos
  have hEB : ∀ᶠ N : ℕ in atTop, (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) < 1 := by
    have h := (ms25_tendsto _ hp2pos).const_mul (4 * |K| * (|Cstar| + 1))
    rw [mul_zero] at h; exact h.eventually_lt_const one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hEA.and hEB)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  obtain ⟨hA', hB'⟩ := hN₀ N hN
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hL : 0 ≤ logScale N := ms25_nonneg N (by omega)
  have hWpos : 0 < bumpW δ N := by unfold bumpW; positivity
  have hq : 0 ≤ (N:ℝ) ^ (-(1/12 - δ/100)) := by positivity
  have hsplit : (N:ℝ) ^ (-1/6:ℝ) = bumpW δ N * (N:ℝ) ^ (-(1/12 - δ/100)) := by
    unfold bumpW; rw [← Real.rpow_add hNpos]; congr 1; ring
  constructor
  · rw [ms25_H N hNpos, hsplit]
    have hX0 : 0 ≤ logScale N * (N:ℝ) ^ (-(1/12 - δ/100)) := mul_nonneg hL hq
    have hKC : K * C₀ ≤ |K| * |C₀| := by rw [← abs_mul]; exact le_abs_self _
    have h3 : 16 * (K * C₀) * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 16 * (K * C₀) ≤ 16 * (|K| * |C₀|) by linarith) hX0
      linarith
    have h4 : 4 * K * C₀ * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) ≤ 1/4 := by linarith
    calc 4 * K * logScale N * (C₀ * (bumpW δ N * (N:ℝ) ^ (-(1/12 - δ/100))))
        = bumpW δ N * (4 * K * C₀ * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100)))) := by ring
      _ ≤ bumpW δ N * (1/4) := mul_le_mul_of_nonneg_left h4 hWpos.le
      _ = bumpW δ N / 4 := by ring
  · have ha1 : (1:ℝ) ≤ (N:ℝ) ^ (1/6 - δ/8) := Real.one_le_rpow (by linarith) (by linarith)
    have ha0 : 0 ≤ (N:ℝ) ^ (1/6 - δ/8) := by positivity
    have hceil : (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) ≤ (|Cstar| + 1) * (N:ℝ) ^ (1/6 - δ/8) := by
      unfold likelihoodScale
      by_cases hc : Cstar * (N:ℝ) ^ (1/6 - δ/8) ≤ 0
      · rw [Nat.ceil_eq_zero.2 hc]; simp; positivity
      · push Not at hc
        have h1 := Nat.ceil_lt_add_one hc.le
        have h2 : Cstar * (N:ℝ) ^ (1/6 - δ/8) ≤ |Cstar| * (N:ℝ) ^ (1/6 - δ/8) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) ha0
        nlinarith [abs_nonneg Cstar]
    have hal : (N:ℝ) ^ (1/6 - δ/8) * localLambda δ N = (N:ℝ) ^ (-(221/200 * δ)) := by
      rw [ms25_lambda δ N hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    have hlam : 0 ≤ localLambda δ N := by unfold localLambda scatterS; positivity
    have hc0 : (0:ℝ) ≤ (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) := Nat.cast_nonneg _
    have h4L : 0 ≤ 4 * |K| * logScale N := by positivity
    have key : 4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤
        (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) := by
      calc 4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N
          ≤ 4 * |K| * logScale N * ((|Cstar| + 1) * (N:ℝ) ^ (1/6 - δ/8)) * localLambda δ N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil h4L) hlam
        _ = (4 * |K| * (|Cstar| + 1)) * (logScale N * ((N:ℝ) ^ (1/6 - δ/8) * localLambda δ N)) := by ring
        _ = (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) := by rw [hal]
    have hK : 4 * K * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤
        4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N := by
      have hKa : K ≤ |K| := le_abs_self K
      have hpos : 0 ≤ 4 * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 hKa) hpos]
    linarith


/-- (MS26) Generic integration step: if `0 ≤ Y`, `Y u ≤ c₁ D u + E u` for a.e. `u ∈ Icc 0 t`, `D` and `E` integrable, then `∫_{Icc 0 t} Y ≤ c₁ ∫ D + ∫ E`. -/
theorem integrate_le_of_ae_le {Y D E : ℝ → ℝ} {t c₁ : ℝ} (hY : ∀ u, 0 ≤ Y u) (hD : IntegrableOn D (Icc 0 t)) (hE : IntegrableOn E (Icc 0 t))
    (h : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), Y u ≤ c₁ * D u + E u) :
    ∫ u in Icc 0 t, Y u ≤ c₁ * (∫ u in Icc 0 t, D u) + ∫ u in Icc 0 t, E u := by
  have h1 : ∫ u in Icc 0 t, Y u ≤ ∫ u in Icc 0 t, (c₁ * D u + E u) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hY) ((hD.const_mul c₁).add hE) h
  rw [integral_add (hD.const_mul c₁) hE, integral_const_mul] at h1
  exact h1

/-! ## MS24 helpers: measurability and bounds of the error integrands -/

lemma ms24_meas_core (ε σ : ℝ) : Measurable (coreForce ε σ) := by
  unfold coreForce
  refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_norm) ?_ ?_
  · unfold CoulombCutoff.coulombKernel
    fun_prop
  · fun_prop

lemma ms24_pf_meas {N : ℕ} (δ σ : ℝ) (γ : ℝ → Config N) (hc : Continuous γ) (i j : Fin N) :
    Measurable (fun u => physicalPairForce δ σ (γ u) i j) := by
  unfold physicalPairForce
  have hd : Continuous (fun u => (γ u i).1 - (γ u j).1) := by fun_prop
  exact measurable_const.mul ((ms24_meas_core _ σ).comp hd.measurable).norm

lemma ms24_pf_bound {N : ℕ} (δ σ : ℝ) (hε : 0 < coreRadius δ N) (hσ : σ ≤ 1) (Z : Config N) (i j : Fin N) :
    0 ≤ physicalPairForce δ σ Z i j ∧
      physicalPairForce δ σ Z i j ≤ charge N * (2 / (coreRadius δ N * coreRadius δ N)) := by
  refine ⟨physicalPairForce_nonneg δ σ Z i j, ?_⟩
  unfold physicalPairForce
  apply mul_le_mul_of_nonneg_left _ (by unfold charge; positivity)
  have h := (core_force_bounds _ σ hε hσ ((Z i).1 - (Z j).1)).1
  refine h.trans ?_
  have hn := norm_nonneg ((Z i).1 - (Z j).1)
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hε hε)
  nlinarith

lemma ms24_double_meas {N : ℕ} (A : ℝ → Finset (Fin N)) (T : ℝ → Fin N → Finset (Fin N))
    (hA : ∀ i, MeasurableSet {u | i ∈ A u}) (hT : ∀ i j, MeasurableSet {u | j ∈ T u i})
    (G : Fin N → Fin N → ℝ → ℝ) (hG : ∀ i j, Measurable (G i j)) :
    Measurable (fun u => ∑ i ∈ A u, ∑ j ∈ T u i, G i j u) := by
  have e : (fun u => ∑ i ∈ A u, ∑ j ∈ T u i, G i j u) =
      fun u => ∑ i, if i ∈ A u then ∑ j, if j ∈ T u i then G i j u else 0 else 0 := by
    funext u
    rw [sum_mem_eq (A u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [sum_mem_eq (T u i)]
    · rfl
  rw [e]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hA i) (Finset.measurable_sum _ fun j _ => Measurable.ite (hT i j) (hG i j) measurable_const)
      measurable_const

lemma ms24_double_le {N : ℕ} (S : Finset (Fin N)) (T : Fin N → Finset (Fin N)) (g : Fin N → Fin N → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hgK : ∀ i j, g i j ≤ K) :
    ∑ i ∈ S, ∑ j ∈ T i, g i j ≤ N * (N * K) := by
  have h1 : ∀ i ∈ S, ∑ j ∈ T i, g i j ≤ N * K := fun i _ => sum_le_N_mul (T i) (g i) K (hgK i) hK
  calc ∑ i ∈ S, ∑ j ∈ T i, g i j ≤ ∑ i ∈ S, (N:ℝ) * K := Finset.sum_le_sum h1
    _ ≤ (N:ℝ) * (N * K) := by
      have := sum_le_N_mul S (fun _ => (N:ℝ) * K) ((N:ℝ) * K) (fun _ => le_rfl) (by positivity)
      simpa using this

lemma ms24_integrableOn_of_bdd_Icc {f : ℝ → ℝ} (hf : Measurable f) (t K : ℝ)
    (h0 : ∀ u ∈ Icc 0 t, 0 ≤ f u) (hK : ∀ u ∈ Icc 0 t, f u ≤ K) : IntegrableOn f (Icc 0 t) := by
  refine Integrable.mono' (g := fun _ => K) (integrable_const K) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [Real.norm_of_nonneg (h0 u hu)]
  exact hK u hu

lemma ms24_speed_bound {N : ℕ} (γ : ℝ → Config N) (hc : Continuous γ) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 t, ∀ i j, pairSpeed (γ u) i j ≤ 2 * M := by
  have hT : Continuous (fun u => ∑ i, ‖(γ u i).2‖) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn hT.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u hu i j => ?_⟩
  have hT0 : ∑ k, ‖(γ u k).2‖ ≤ C := by
    have h := hC u hu
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  have hi : ‖(γ u i).2‖ ≤ ∑ k, ‖(γ u k).2‖ :=
    Finset.single_le_sum (f := fun k => ‖(γ u k).2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hj : ‖(γ u j).2‖ ≤ ∑ k, ‖(γ u k).2‖ :=
    Finset.single_le_sum (f := fun k => ‖(γ u k).2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  unfold pairSpeed
  calc ‖(γ u i).2 - (γ u j).2‖ ≤ ‖(γ u i).2‖ + ‖(γ u j).2‖ := norm_sub_le _ _
    _ ≤ 2 * max C 0 := by linarith [le_max_left C 0]

lemma ms24_pairDist_meas {N : ℕ} (γ : ℝ → Config N) (hc : Continuous γ) (i j : Fin N) :
    Measurable (fun u => pairDist (γ u) i j) := by
  unfold pairDist
  have hd : Continuous (fun u => (γ u i).1 - (γ u j).1) := by fun_prop
  exact hd.norm.measurable

lemma ms24_speed_meas {N : ℕ} (γ : ℝ → Config N) (hc : Continuous γ) (i j : Fin N) :
    Measurable (fun u => pairSpeed (γ u) i j) := by
  unfold pairSpeed
  have hd : Continuous (fun u => (γ u i).2 - (γ u j).2) := by fun_prop
  exact hd.norm.measurable

/-- (MS24) The error integrands: `extY`, `impY`, `mixedY` are measurable and bounded (`F ≤ charge ε⁻²` for `σ ≤ 1` by MS11, speeds bounded on `[0,t]` by continuity of the block path), hence integrable on `[0,t]`;
`∫_{Icc 0 t} extY ≤ blockExterior b es t` (the second summand of `blockExterior` is `≥ 0`), `∫_{Icc 0 t} impY = blockImpulse b es t`, `∫_{Icc 0 t} mixedY = mixedImpulse b es t` (definitions, `rfl`). -/
theorem error_integrands {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ} (hS : MixedSetting b es t Cocc) :
    IntegrableOn (fun u => extY b es u) (Icc 0 t) ∧ IntegrableOn (fun u => impY b es u) (Icc 0 t) ∧
    IntegrableOn (fun u => mixedY b es u) (Icc 0 t) ∧
    ∫ u in Icc 0 t, extY b es u ≤ blockExterior b es t ∧ ∫ u in Icc 0 t, impY b es u = blockImpulse b es t ∧
    ∫ u in Icc 0 t, mixedY b es u = mixedImpulse b es t := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := hS.two_le; omega)
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hcont : Continuous (blockPath b) := (blockPath_regular b hS.good).1
  have hσ := hS.sigma_le
  have hc0 : 0 ≤ charge N * (2 / (coreRadius b.δ N * coreRadius b.δ N)) := by
    unfold charge; positivity
  have hAm : ∀ i, MeasurableSet {u | i ∈ blockActive b es u} := measurableSet_mem_blockActive b es
  -- extY
  have hExtM : Measurable (fun u => extY b es u) := by
    unfold extY
    refine ms24_double_meas (fun u => blockActive b es u) (fun u i => Finset.univ.filter (fun j => j ∉ blockActive b es u))
      hAm ?_ (fun i j u => physicalPairForce b.δ b.σ (blockPath b u) i j)
      (fun i j => ms24_pf_meas b.δ b.σ (blockPath b) hcont i j)
    intro i j
    have : {u | j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u)} = {u | j ∈ blockActive b es u}ᶜ := by
      ext u; simp
    rw [this]; exact (hAm j).compl
  have hExtB : ∀ u, 0 ≤ extY b es u ∧ extY b es u ≤ N * (N * (charge N * (2 / (coreRadius b.δ N * coreRadius b.δ N)))) := by
    intro u
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (ms24_pf_bound _ _ hε hσ _ i j).1, ?_⟩
    unfold extY
    exact ms24_double_le _ (fun _ => Finset.univ.filter (fun j => j ∉ blockActive b es u))
      (fun i j => physicalPairForce b.δ b.σ (blockPath b u) i j) _ hc0
      (fun i j => (ms24_pf_bound _ _ hε hσ _ i j).2)
  have hExtI : IntegrableOn (fun u => extY b es u) (Icc 0 t) :=
    ms24_integrableOn_of_bdd_Icc hExtM t _ (fun u _ => (hExtB u).1) (fun u _ => (hExtB u).2)
  -- impY
  obtain ⟨M, hM0, hM⟩ := ms24_speed_bound (blockPath b) hcont t
  have hImpM : Measurable (fun u => impY b es u) := by
    unfold impY
    refine ms24_double_meas (fun u => blockActive b es u)
      (fun u i => (blockActive b es u).filter (fun j => i < j)) hAm ?_
      (fun i j u => physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j)
      (fun i j => (ms24_pf_meas b.δ b.σ (blockPath b) hcont i j).mul (ms24_speed_meas (blockPath b) hcont i j))
    intro i j
    have : {u | j ∈ (blockActive b es u).filter (fun j => i < j)} =
        {u | j ∈ blockActive b es u} ∩ {_u | i < j} := by
      ext u; simp
    rw [this]; exact (hAm j).inter (MeasurableSet.const _)
  have hKc : 0 ≤ charge N * (2 / (coreRadius b.δ N * coreRadius b.δ N)) * (2 * M) :=
    mul_nonneg hc0 (by linarith)
  have hImpB : ∀ u ∈ Icc 0 t, 0 ≤ impY b es u ∧
      impY b es u ≤ N * (N * (charge N * (2 / (coreRadius b.δ N * coreRadius b.δ N)) * (2 * M))) := by
    intro u hu
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (ms24_pf_bound _ _ hε hσ _ i j).1 (norm_nonneg _), ?_⟩
    unfold impY
    refine ms24_double_le _ (fun i => (blockActive b es u).filter (fun j => i < j))
      (fun i j => physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j) _ hKc ?_
    intro i j
    exact mul_le_mul (ms24_pf_bound _ _ hε hσ _ i j).2 (hM u hu i j) (norm_nonneg _) hc0
  have hImpI : IntegrableOn (fun u => impY b es u) (Icc 0 t) :=
    ms24_integrableOn_of_bdd_Icc hImpM t _ (fun u hu => (hImpB u hu).1) (fun u hu => (hImpB u hu).2)
  -- mixedY
  have hMixM : Measurable (fun u => mixedY b es u) := by
    unfold mixedY
    refine ms24_double_meas (fun u => blockActive b es u)
      (fun u i => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N))
      hAm ?_ (fun i j u => physicalPairForce b.δ b.σ (blockPath b u) i j)
      (fun i j => ms24_pf_meas b.δ b.σ (blockPath b) hcont i j)
    intro i j
    have : {u | j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)} =
        {u | j ∈ blockActive b es u}ᶜ ∩ {u | pairDist (blockPath b u) i j ≤ groupRadius N} := by
      ext u; simp
    rw [this]
    exact (hAm j).compl.inter (measurableSet_le (ms24_pairDist_meas (blockPath b) hcont i j) measurable_const)
  have hMixB : ∀ u, 0 ≤ mixedY b es u ∧ mixedY b es u ≤ N * (N * (charge N * (2 / (coreRadius b.δ N * coreRadius b.δ N)))) := by
    intro u
    refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (ms24_pf_bound _ _ hε hσ _ i j).1, ?_⟩
    unfold mixedY
    exact ms24_double_le _ (fun _ => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) _ _ ≤ groupRadius N))
      (fun i j => physicalPairForce b.δ b.σ (blockPath b u) i j) _ hc0
      (fun i j => (ms24_pf_bound _ _ hε hσ _ i j).2)
  have hMixI : IntegrableOn (fun u => mixedY b es u) (Icc 0 t) :=
    ms24_integrableOn_of_bdd_Icc hMixM t _ (fun u _ => (hMixB u).1) (fun u _ => (hMixB u).2)
  -- integrals
  have hExtEq : ∫ u in Icc 0 t, extY b es u ≤ blockExterior b es t := by
    have h2 : 0 ≤ physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t := by
      unfold physicalExterior
      exact setIntegral_nonneg measurableSet_Icc (fun u _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ i j)
    have h1 : ∫ u in Icc 0 t, extY b es u = physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t := rfl
    unfold blockExterior
    rw [h1]
    linarith
  exact ⟨hExtI, hImpI, hMixI, hExtEq, rfl, rfl⟩

lemma ms22_foldl_sub {N : ℕ} (L : List (GroupEntry N)) :
    ∀ acc : Finset (Fin N), acc ⊆ (L.map GroupEntry.labels).foldl (· ∪ ·) acc := by
  induction L with
  | nil => intro acc; simp
  | cons e L ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    exact fun x hx => ih _ (Finset.mem_union_left _ hx)

lemma pairGain_nonneg_ms (ε g W : ℝ) (hε : 0 ≤ ε) (x v : Pos) : 0 ≤ pairGain ε g W x v := by
  unfold pairGain
  split_ifs
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [norm_nonneg x]) (by positivity))
  · exact le_rfl

/-- (MS22) `Y ≤ 10 s² gainSum` at regular `u ≤ t` (`d0 ≤ W/4`): every genuine pair `i ∈ B u`, `j ∉ B u`, `pairDist ≤ g` has `j ∈ J`, `relX = X_i - X_j` (so `‖relX‖ = pairDist ≤ g`), `W/2 ≤ ‖relVel‖` (MS17 iii) and MS11 `pair_force_le_gain`;
the other pairs of `gainSum` have `pairGain ≥ 0`. -/
theorem mixedY_le_gain {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ} (hS : MixedSetting b es t Cocc)
    (hd0 : b.C₀ * blockH N ≤ bumpW b.δ N / 4) {u : ℝ} (hu : u ∈ Icc 0 t) (hr : RegTime b es u) :
    mixedY b es u ≤ 10 * scatterS b.δ N ^ 2 * gainSum b es u := by
  have hSc := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  have hε : 0 < coreRadius b.δ N := hSc.1
  have hSS := fun j => source_structure hS hu hr (j := j)
  have hsub : initialBlockSet b ⊆ blockActive b es u := by
    unfold blockActive activePrefix
    exact ms22_foldl_sub _ _
  calc mixedY b es u
      = ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          pairDist (blockPath b u) i j ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i j := rfl
    _ ≤ ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          pairDist (blockPath b u) i j ≤ groupRadius N),
          10 * scatterS b.δ N ^ 2 * pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
            (relX b es u i j) (relVel b u i j) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_filter] at hj
      obtain ⟨hjA, hd⟩ := hj.2
      have hcont : continuedPosition b es u j = (blockPath b u j).1 := ((hSS j).2.1 hjA).2.2
      have hv : bumpW b.δ N / 2 ≤ ‖relVel b u i j‖ := ((hSS j).2.2 i hi hjA hd).2 hd0
      have hx : ‖relX b es u i j‖ ≤ groupRadius N := by
        unfold relX
        rw [hcont]
        unfold pairDist at hd
        exact hd
      have hF := pair_force_le_gain b.δ b.σ N hS.two_le hS.delta_pos hS.delta_le hS.sigma_le
        (relX b es u i j) (relVel b u i j) hx hv
      have hrx : relX b es u i j = (blockPath b u i).1 - (blockPath b u j).1 := by
        unfold relX; rw [hcont]
      unfold physicalPairForce
      rw [← hrx]
      exact hF
    _ ≤ ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
          10 * scatterS b.δ N ^ 2 * pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N)
            (relX b es u i j) (relVel b u i j) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        unfold mixedJ
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun hin => hj.2.1 (hsub hin)⟩
      · intro j _ _
        exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (pairGain_nonneg_ms _ _ _ hε.le _ _)
    _ = 10 * scatterS b.δ N ^ 2 * gainSum b es u := by
      unfold gainSum
      simp only [Finset.mul_sum]

/-- Interval integral as a set integral with the indicator of `[e, ∞)` on `[0,t]`. -/
lemma ms23_sub_interval {f : ℝ → ℝ} {e t : ℝ} (he : 0 ≤ e) (het : e ≤ t) :
    ∫ u in e..t, f u = ∫ u in Icc 0 t, (Ici e).indicator f u := by
  have hset : Icc 0 t ∩ Ici e = Icc e t := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, h1⟩
  rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le het]

/-- (MS23) EXCHANGE OF SUMS AND INTEGRAL: for `t ∈ [0,len]`: `mixedDerivSum` is integrable on `[0,t]` and
`mixedTest χ b es t = mixedRows χ b es t + s² ∫_{[0,t]} mixedDerivSum χ b es u du`.
Here MS9 (`mixedTerm_ftc`) enters as the hypothesis `hftc` (its library version is in progress in `Mixed/Path.lean`). -/
theorem mixedTest_exchange_of_ftc (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ}
    (hS : MixedSetting b es t Cocc)
    (hftc : ∀ (i j : Fin N) {a t' : ℝ}, 0 ≤ a → a ≤ t' → t' ≤ b.len →
      IntervalIntegrable (fun u => mixedDeriv χ b es u i j) volume a t' ∧
        mixedTerm χ b es t' i j - mixedTerm χ b es a i j = ∫ u in a..t', mixedDeriv χ b es u i j) :
    IntegrableOn (fun u => mixedDerivSum χ b es u) (Icc 0 t) ∧
      mixedTest χ b es t = mixedRows χ b es t + scatterS b.δ N ^ 2 * ∫ u in Icc 0 t, mixedDerivSum χ b es u := by
  have ht : t ∈ Icc 0 b.len := hS.t_mem
  have ht0 : 0 ≤ t := ht.1
  have htl : t ≤ b.len := ht.2
  have hlen0 : 0 ≤ b.len := hS.len_nonneg
  have hmono : ∀ i u, u ≤ t → i ∈ blockActive b es u → i ∈ blockActive b es t :=
    fun i u hu h => blockActive_mono b es hu h
  have hFint : ∀ i j, IntegrableOn (fun u => mixedDeriv χ b es u i j) (Icc 0 t) := fun i j =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht0).1 (hftc i j le_rfl ht0 htl).1
  have hGint : ∀ i j, IntegrableOn ({u | i ∈ blockActive b es u}.indicator
      (fun u => mixedDeriv χ b es u i j)) (Icc 0 t) := fun i j =>
    (hFint i j).indicator (measurableSet_mem_blockActive b es i)
  have hpt : ∀ u, mixedDerivSum χ b es u = ∑ i, ∑ j ∈ mixedJ b,
      ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u := by
    intro u
    unfold mixedDerivSum
    rw [sum_mem_eq (blockActive b es u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (show u ∈ {u | i ∈ blockActive b es u} from h)]
    · refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [Set.indicator_of_notMem (show u ∉ {u | i ∈ blockActive b es u} from h)]
  have hfun : (fun u => mixedDerivSum χ b es u) = fun u => ∑ i, ∑ j ∈ mixedJ b,
      ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u := funext hpt
  have hsumInt : IntegrableOn (fun u => mixedDerivSum χ b es u) (Icc 0 t) := by
    rw [hfun]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hGint i j
  refine ⟨hsumInt, ?_⟩
  -- the integral, term by term
  have hint : ∫ u in Icc 0 t, mixedDerivSum χ b es u = ∑ i, ∑ j ∈ mixedJ b,
      ∫ u in Icc 0 t, ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u := by
    rw [hfun, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hGint i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hGint i j)]
  have hpos : ∀ i ∈ blockActive b es t, ∀ j,
      ∫ u in Icc 0 t, ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u =
        mixedTerm χ b es t i j - mixedTerm χ b es (enterMoment b es i) i j := by
    intro i hi j
    have hmem := mem_blockActive_iff_enterMoment b es hS.valid hlen0 i
    have hiff := hmem.2 t ht
    have he_le : enterMoment b es i ≤ t := (hiff.1 hi).2
    have he0 : 0 ≤ enterMoment b es i := hmem.1.1
    have hcongr : ∫ u in Icc 0 t, ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u =
        ∫ u in Icc 0 t, (Ici (enterMoment b es i)).indicator (fun u => mixedDeriv χ b es u i j) u := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hu' : u ∈ Icc 0 b.len := ⟨hu.1, le_trans hu.2 htl⟩
      have hiff' : i ∈ blockActive b es u ↔ enterMoment b es i ≤ u := by
        rw [hmem.2 u hu']
        exact ⟨fun h => h.2, fun h => ⟨(hiff.1 hi).1, h⟩⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici, hiff']
    rw [hcongr, ← ms23_sub_interval he0 he_le]
    exact (hftc i j he0 he_le htl).2.symm
  have hneg : ∀ i ∉ blockActive b es t, ∀ j,
      ∫ u in Icc 0 t, ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u = 0 := by
    intro i hi j
    have : ∀ u ∈ Icc 0 t, ({u | i ∈ blockActive b es u}.indicator (fun u => mixedDeriv χ b es u i j)) u = 0 :=
      fun u hu => Set.indicator_of_notMem (show u ∉ {u | i ∈ blockActive b es u} from
        fun h => hi (hmono i u hu.2 h)) _
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) (fun u hu => this u hu)]
    simp
  have hint2 : ∫ u in Icc 0 t, mixedDerivSum χ b es u = ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b,
      (mixedTerm χ b es t i j - mixedTerm χ b es (enterMoment b es i) i j) := by
    rw [hint, sum_mem_eq (blockActive b es t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact Finset.sum_congr rfl fun j _ => hpos i hi j
    · exact Finset.sum_eq_zero fun j _ => hneg i hi j
  have hRows' : ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b, mixedTerm χ b es (entryTime b es t i) i j =
      ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b, mixedTerm χ b es (enterMoment b es i) i j :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => by
      unfold entryTime; rw [if_pos hi]
  have hTest : mixedTest χ b es t = scatterS b.δ N ^ 2 * ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b,
      mixedTerm χ b es t i j := rfl
  have hRows : mixedRows χ b es t = scatterS b.δ N ^ 2 * ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b,
      mixedTerm χ b es (entryTime b es t i) i j := rfl
  rw [hTest, hRows, hRows', hint2]
  simp only [Finset.sum_sub_distrib]
  ring

/-- (MS23) EXCHANGE OF SUMS AND INTEGRAL: for `t ∈ [0,len]`: `mixedDerivSum` is integrable on `[0,t]` and
`mixedTest χ b es t = mixedRows χ b es t + s² ∫_{[0,t]} mixedDerivSum χ b es u du`.  [100 lines]
Route: for `i ∈ B t`, `j ∈ J`: MS9 on `[e_i, t]` (`e_i ∈ [0,t]`, MS15: `e_i ≤ t` as `i ∈ B t`): `Φ_ij(t) = Φ_ij(e_i) + ∫_{e_i}^t mixedDeriv`.  Sum over `i ∈ B t`, `j ∈ J`; `∫_{e_i}^t f_i = ∫_{[0,t]} 1[e_i ≤ u] f_i` (`intervalIntegral.integral_of_le`, `setIntegral_indicator`, `Icc` vs `Ioc` null set) and `1[e_i ≤ u] = 1[i ∈ B u]` for `u ∈ [0,t]` (MS15; `i ∈ B t` fixed;
for `i ∉ B t` also `i ∉ B u`, so the full sum over `i ∈ B u` equals the sum over `i ∈ B t` with the indicator); `integral_finset_sum` with the interval integrability from MS9; `mixedTest = s² ∑_{i ∈ B t} ∑_{j ∈ J} Φ_ij` is the definition (`mixedTerm`).
Edges: `B t = ∅` (both sides `0`), `e_i = t`, `t = 0`. -/
theorem mixedTest_exchange (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} {t Cocc : ℝ}
    (hS : MixedSetting b es t Cocc) :
    IntegrableOn (fun u => mixedDerivSum χ b es u) (Icc 0 t) ∧
      mixedTest χ b es t = mixedRows χ b es t + scatterS b.δ N ^ 2 * ∫ u in Icc 0 t, mixedDerivSum χ b es u := by
  have hSc := scalesOK b.δ hS.delta_pos hS.delta_le N hS.two_le
  exact mixedTest_exchange_of_ftc χ hχ hS
    (fun i j {a t'} ha hat ht' => mixedTerm_ftc χ hχ b es hS.good hSc.1 (lt_of_lt_of_le hSc.1 hSc.2.1)
      hSc.2.2.2.2.2.1 i j ha hat ht')

end RepulsiveChaos.MixedSplit
