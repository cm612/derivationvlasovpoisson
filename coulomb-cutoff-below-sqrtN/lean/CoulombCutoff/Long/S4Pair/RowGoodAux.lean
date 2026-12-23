module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.ActivePairAux
public import CoulombCutoff.Long.S4Pair.RAux
public import CoulombCutoff.Long.S2Law.Delete
public import CoulombCutoff.Long.S4Pair.Rowg

/-!
# rev3 §4.3: a row-good set with few omissions (pieces of `rowGood_exists_long`, node B.4.8)

Pieces of the proof of `rowGood_exists_long` (rev3 L1209-1216, L1263-1269, L1405-1424; rev4
analogue `goodSet_exists`, A.S4.12).  The row-good set is
`𝒢₀ = (omitGood V D_0 ∩ omitGood (H_D/b) D_0) \ {i : ∃ k ≠ i, Z^*_{ik} ≥ 1}`, with threshold
`D_0 = L^{κ/4} = N^{κ/168}` and `b = (|C| + 1) L^{σ/2} τ³ M` a deterministic upper bound of
`H_{g^τ}`.

* `hDg_bounds_long`: `H_{g^τ} ≼ τ³ M` pointwise (`hDg_sup_long`, proved from `active_pair_g`
  and `rowg_bound`) and `N ∫ H_{g^τ}(y, ·) dμ_t ≼ τ⁴` (`hDg_row_long`, sorried leaf, risk M:
  Tonelli needs the joint measurability of `g^τ`) (rev3 L1408-1410);
* symmetry of `V`, `Z^*`, `H_D` (`|R_s|` is symmetric), `0 ≤ V ≤ 2`;
* `rowgood_measurable_uncurry`: joint measurability in `(z, z')` from the measurability in
  `(t, Z̃)` of `rowg_measurable_Vvis`, `rowg_measurable_HDg` (`N ≥ 2`);
* `rowgood_real_row_le`: `N ∫ H(z, ·) dμ ≤ K` from the `ℝ≥0∞` row bound;
* `rowGood_of_delete`: the deterministic step (the four row conditions of `IsRowGoodLong` and the
  count of omitted labels) from the conclusions of `delete_lemma_symmetric` for `V` and `H_D/b`;
* scale identities `D0Long_eq_rpow` (`D_0 = N^{κ/168}`), `rowgood_rpow_le_pLong`
  (`N^{κ/168} ≤ p`), `lScale_rpow_mul_42` (`L^{42 s} = N^s`).
The assembly is `rowGood_exists_long` in `ActiveAux.lean`.

Differs from the paper: Lemma `delete` is applied to `V` itself (allowed since `V ≤ 2`, D8) with
threshold exactly `D_0` (`θ = κ/168`); the paper uses `V/2` with threshold `D_0/4` (no
difference in substance).

Main declarations: `hDg_sup_long`, `hDg_row_long`, `hDg_bounds_long`, `PairEnv.Vvis_comm`, `PairEnv.Zstar_comm`,
`PairEnv.HDg_comm`, `PairEnv.Vvis_mem`, `rowgood_measurable_uncurry`, `rowgood_real_row_le`,
`rowGood_of_delete`, `D0Long_eq_rpow`, `rowgood_rpow_le_pLong`, `lScale_rpow_mul_42`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Symmetry and range -/

/-- `|R_s|` is symmetric in the pair. -/
theorem PairEnv.relPos_norm_comm (e : PairEnv) (t s : ℝ) (z z' : Phase) :
    ‖e.ctx.relPos t s z z'‖ = ‖e.ctx.relPos t s z' z‖ := by
  unfold AvgCtx.relPos
  exact norm_sub_rev _ _

/-- `H` is symmetric (L1180: "the symmetric functions"). -/
theorem PairEnv.Hvis_comm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Hvis N t z z' = e.Hvis N t z' z := by
  unfold PairEnv.Hvis PairEnv.Iint
  simp_rw [e.relPos_norm_comm t _ z z']

/-- `Z^*` is symmetric (L1180). -/
theorem PairEnv.Zstar_comm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Zstar N t z z' = e.Zstar N t z' z := by
  unfold PairEnv.Zstar
  simp_rw [e.relPos_norm_comm t _ z z']

/-- `V` is symmetric (L1180). -/
theorem PairEnv.Vvis_comm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Vvis N t z z' = e.Vvis N t z' z := by
  unfold PairEnv.Vvis
  rw [e.Hvis_comm, e.Zstar_comm]

/-- `H_D` is symmetric (L1406). -/
theorem PairEnv.HDg_comm (e : PairEnv) (N : ℕ) (t : ℝ) (y y' : Phase) :
    e.HDg N t y y' = e.HDg N t y' y := by
  unfold PairEnv.HDg
  congr 1
  exact lintegral_congr fun z => mul_comm _ _

/-- `H ≤ 1` (`I ≥ 0`). -/
theorem PairEnv.Hvis_le_one (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    e.Hvis N t z z' ≤ 1 := by
  have hτ := tauLong_pos' e.β e.κ hN
  have hI : 0 ≤ e.Iint N t z z' := by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
    · have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
      nlinarith
    · positivity
  unfold PairEnv.Hvis
  rw [div_le_one (by linarith)]
  linarith

/-- `0 ≤ V ≤ 2` (`0 ≤ H < 1`, `0 ≤ min(1, Z^*) ≤ 1`). -/
theorem PairEnv.Vvis_mem (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Vvis N t z z' ∧ e.Vvis N t z z' ≤ 2 := by
  have hH1 := e.Hvis_le_one hN t z z'
  have hH0 := e.Hvis_nonneg hN t z z'
  have hZ0 := e.Zstar_nonneg hN t z z'
  unfold PairEnv.Vvis
  constructor
  · have : 0 ≤ min 1 (e.Zstar N t z z') := le_min zero_le_one hZ0
    linarith
  · have : min 1 (e.Zstar N t z z') ≤ 1 := min_le_left _ _
    linarith

/-! ### Bounds on `H_{g^τ}` -/

/-- `∫⁻ |f| ≤ ‖f‖_{L¹}` (equality for a.e.-strongly measurable `f`; otherwise `eLpNorm = ∞`). -/
theorem lintegral_enorm_le_eLpNorm_one {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) : ∫⁻ x, ‖f x‖ₑ ∂μ ≤ eLpNorm f 1 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_one_eq_lintegral_eNorm hf]
  · simp [eLpNorm, hf]

/-- **Supremum of `H_{g^τ}`** (rev3 L1408-1409: "the suprema are `≼ τ³ M`"):
`H_D(y, y') ≤ sup |g^τ(y, ·)| · N ∫ |g^τ(y', z)| dμ_t(z)`, with `|g^τ| ≼ τ M H + τ²/N ≲ τ M`
pointwise (`active_pair_g`, `H ≤ 1`, `τ ≤ 1 ≤ M`) and `N ‖g^τ‖_{row,1} ≼ τ²` (`rowg_bound`,
`l = τ`). -/
theorem hDg_sup_long : PairDet fun N σ C e t =>
    ∀ y y' : Phase, e.HDg N t y y' ≤
      ENNReal.ofReal (C * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cg1, Ng, hg⟩ := active_pair_g ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos (σ / 2)
    (by positivity)
  obtain ⟨Cr, Nr, hr⟩ := rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  refine ⟨2 * |Cg1| * Cr, max (max Ng Nr) 1, fun f φ N Kε ob hS hN t ht y y' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNg, hNr⟩, hN1⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτ
  set M := MLong β N with hM
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hτ1 : τ ≤ 1 := pg_tau_le_one hD.β_mem hD.κ_mem.1 hN1
  have hM1 : 1 ≤ M := pg_one_le_MLong hD.β_mem.1 hN1
  have hL0 : 0 < lScale N := lScale_pos' hN1
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set S : ℝ := 2 * |Cg1| * lScale N ^ (σ / 2) * (τ * M) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hgS : ∀ z, ‖e.gP N τ t y z‖ ≤ S := by
    intro z
    have h := hg f φ N Kε ob hS hNg t ht y z |Cg1| (le_abs_self _)
    have hH := e.Hvis_le_one hN1 t y z
    have hH0 := e.Hvis_nonneg hN1 t y z
    have h1 : τ * M * e.Hvis N t y z + τ ^ 2 / N ≤ 2 * (τ * M) := by
      have ha : τ * M * e.Hvis N t y z ≤ τ * M := by
        have : 0 ≤ τ * M := by positivity
        nlinarith
      have hb : τ ^ 2 / N ≤ τ * M := by
        rw [div_le_iff₀ (by linarith)]
        have e1 : τ ^ 2 ≤ τ := by nlinarith
        have e2 : τ ≤ τ * M := le_mul_of_one_le_right hτ0.le hM1
        have e3 : τ * M ≤ τ * M * N := le_mul_of_one_le_right (by positivity) hNr1
        linarith
      linarith
    have hL : 0 ≤ |Cg1| * lScale N ^ (σ / 2) := by positivity
    calc ‖e.gP N τ t y z‖ ≤ ‖e.gP N τ t y z‖ + ‖e.gP N τ t z y‖ :=
          le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ |Cg1| * lScale N ^ (σ / 2) * (τ * M * e.Hvis N t y z + τ ^ 2 / N) := h
      _ ≤ |Cg1| * lScale N ^ (σ / 2) * (2 * (τ * M)) := mul_le_mul_of_nonneg_left h1 hL
      _ = S := by rw [hSdef]; ring
  have hrow : ENNReal.ofReal N * ∫⁻ z, ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) ≤
      ENNReal.ofReal (Cr * lScale N ^ (σ / 2) * (τ * τ)) := by
    obtain ⟨h1, -, -⟩ := hr f φ N Kε ob hS hNr t ht τ (Or.inr rfl)
    refine le_trans ?_ h1
    gcongr
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_iSup (fun z => eLpNorm (fun z' => |e.primP N τ t z z'| +
      τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) 1 (e.mu t)) y')
    refine le_trans ?_ (lintegral_enorm_le_eLpNorm_one _ _)
    refine lintegral_mono fun z => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have : 0 ≤ |e.primP N τ t y' z| + τ * |e.primB N τ t y' z| := by positivity
    linarith
  have hL2 : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hL0]; ring_nf
  show (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) ≤ _
  calc (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ‖e.gP N τ t y' z‖ₑ ∂(e.mu t)
      ≤ (N : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal S * ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) := by
        gcongr with z
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hgS z)
    _ = ENNReal.ofReal S * (ENNReal.ofReal N * ∫⁻ z, ‖e.gP N τ t y' z‖ₑ ∂(e.mu t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal S * ENNReal.ofReal (Cr * lScale N ^ (σ / 2) * (τ * τ)) := by gcongr
    _ = ENNReal.ofReal (2 * |Cg1| * Cr * lScale N ^ σ * (τ ^ 3 * M)) := by
        rw [← ENNReal.ofReal_mul hS0, hSdef, ← hL2]
        ring_nf

/-- `μ_t` is s-finite (a density measure of Lebesgue measure). -/
theorem PairEnv.mu_sfinite (e : PairEnv) (t : ℝ) : SFinite (e.mu t) := by
  unfold PairEnv.mu vlasovMeasure
  infer_instance

/-- Tonelli swap for the row integral of a product `G(y, z) G(y', z)` (`G` jointly measurable). -/
theorem tonelli_row_aux (μ : Measure Phase) [SFinite μ] (G : Phase → Phase → ℝ≥0∞)
    (hG : Measurable fun p : Phase × Phase => G p.1 p.2) (y : Phase) :
    ∫⁻ y', (∫⁻ z, G y z * G y' z ∂μ) ∂μ = ∫⁻ z, G y z * ∫⁻ y', G y' z ∂μ ∂μ := by
  have hay : Measurable fun z => G y z := hG.comp (measurable_prodMk_left (x := y))
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun z => ?_
    exact lintegral_const_mul _ (hG.comp measurable_prodMk_right)
  · exact (((hay.comp measurable_snd).mul hG) : Measurable fun p : Phase × Phase =>
      G y p.2 * G p.1 p.2).aemeasurable

/-- **Joint measurability of `g^τ` at a fixed time** (sub-leaf, risk L; node B.4.8/B.4.10).
Proof: `PairEnv.gP_tau_measurable_clamp` (`RAux.lean`: by `PairEnv.measAux_continuous_primPB_clamp`
and `PairEnv.measAux_measurable_gP_hP` of `MeasPre.lean`) and `clampT T t = t` for `t ∈ [0, T]`. -/
theorem gP_tau_measurable_det : PairDet fun N _σ _C e t =>
    Measurable (fun p : Phase × Phase => e.gP N (tauLong e.β e.κ N) t p.1 p.2) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨0, 0, fun f φ N Kε ob hS _ t ht => ?_⟩
  have h := PairEnv.gP_tau_measurable_clamp hD hS
  have hc : Measurable fun p : Phase × Phase => ((t, p) : ℝ × Phase × Phase) :=
    measurable_const.prodMk measurable_id
  have h2 := h.comp hc
  have h3 : clampT T t = t := clampT_of_mem ht
  simp only [Function.comp_def, h3] at h2
  exact h2

/-- **Row integral of `H_{g^τ}`** (sub-leaf, risk M; rev3 L1408-1410: "the row integrals
multiplied by `N` are `≼ τ⁴`").  Informal proof: by Tonelli,
`N ∫ H_D(y, y') dμ_t(y') = ∫ N |g^τ(y, z)| (N ∫ |g^τ(y', z)| dμ_t(y')) dμ_t(z)`, and both factors
are bounded by `N ‖g^τ‖_{row,1} ≼ τ²` (`rowg_bound`, `l = τ`, the two orientations of the row
norm).  The Lean proof needs the joint measurability of `(y', z) ↦ |g^τ_t(y', z)|` for Tonelli
(`lintegral_lintegral_swap`), as in `rowg_measurable_HDg`. -/
theorem hDg_row_long : PairDet fun N σ C e t =>
    ∀ y : Phase, ENNReal.ofReal N * ∫⁻ y', e.HDg N t y y' ∂(e.mu t) ≤
      ENNReal.ofReal (C * lScale N ^ σ * tauLong e.β e.κ N ^ 4) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cr, Nr, hr⟩ := rowg_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) (by positivity)
  obtain ⟨Cm, Nm, hm⟩ := gP_tau_measurable_det ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨|Cr| * |Cr|, max (max Nr Nm) 1, fun f φ N Kε ob hS hN t ht y => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNr, hNm⟩, hN1⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set τ := tauLong β κ N with hτ
  have hL0 : 0 < lScale N := lScale_pos' hN1
  have hmeas : Measurable (fun p : Phase × Phase => e.gP N τ t p.1 p.2) :=
    hm f φ N Kε ob hS hNm t ht
  obtain ⟨h1, -, -⟩ := hr f φ N Kε ob hS hNr t ht τ (Or.inr rfl)
  set R : ℝ := |Cr| * lScale N ^ (σ / 2) * (τ * τ) with hR
  have h1 : (ENNReal.ofReal N * rowNormQ 1 (e.mu t) fun z z' =>
      |e.primP N τ t z z'| + τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) ≤ ENNReal.ofReal R :=
    le_trans h1 (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ lScale N ^ (σ / 2) * (τ * τ) := by
        have := (tauLong_pos' β κ hN1).le
        positivity
      nlinarith [le_abs_self Cr]))
  have hmax : ENNReal.ofReal N * (⨆ z, eLpNorm (fun z' => |e.primP N τ t z z'| +
      τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) 1 (e.mu t)) ≤ ENNReal.ofReal R :=
    le_trans (by unfold rowNormQ; gcongr; exact le_max_left _ _) h1
  have hmax' : ENNReal.ofReal N * (⨆ z', eLpNorm (fun z => |e.primP N τ t z z'| +
      τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) 1 (e.mu t)) ≤ ENNReal.ofReal R :=
    le_trans (by unfold rowNormQ; gcongr; exact le_max_right _ _) h1
  have hpt : ∀ z z' : Phase, ‖e.gP N τ t z z'‖ₑ ≤ ENNReal.ofReal
      (|e.primP N τ t z z'| + τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) := by
    intro z z'
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ |e.primP N τ t z z'| + τ * |e.primB N τ t z z'| := by
      have := (tauLong_pos' β κ hN1).le
      positivity
    linarith
  -- the two row bounds
  have hrow1 : ENNReal.ofReal N * ∫⁻ z, ‖e.gP N τ t y z‖ₑ ∂(e.mu t) ≤ ENNReal.ofReal R := by
    refine le_trans (mul_le_mul_right ?_ _) hmax
    refine le_trans ?_ (le_iSup (fun z => eLpNorm (fun z' => |e.primP N τ t z z'| +
      τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) 1 (e.mu t)) y)
    refine le_trans ?_ (lintegral_enorm_le_eLpNorm_one _ _)
    refine lintegral_mono fun z => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have : 0 ≤ |e.primP N τ t y z| + τ * |e.primB N τ t y z| := by
      have := (tauLong_pos' β κ hN1).le
      positivity
    linarith
  have hrow2 : ∀ z, ENNReal.ofReal N * ∫⁻ y', ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) ≤
      ENNReal.ofReal R := by
    intro z
    refine le_trans (mul_le_mul_right ?_ _) hmax'
    refine le_trans ?_ (le_iSup (fun z' => eLpNorm (fun z => |e.primP N τ t z z'| +
      τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖) 1 (e.mu t)) z)
    refine le_trans ?_ (lintegral_enorm_le_eLpNorm_one _ _)
    refine lintegral_mono fun y' => ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have : 0 ≤ |e.primP N τ t y' z| + τ * |e.primB N τ t y' z| := by
      have := (tauLong_pos' β κ hN1).le
      positivity
    linarith
  -- Tonelli
  have hG : Measurable (fun p : Phase × Phase => ‖e.gP N τ t p.1 p.2‖ₑ) := hmeas.eNorm
  have hsf : SFinite (e.mu t) := PairEnv.mu_sfinite e t
  have hswap := tonelli_row_aux (e.mu t) (fun a b => ‖e.gP N τ t a b‖ₑ) hG y
  have hNn : ENNReal.ofReal N = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N
  have hR0 : 0 ≤ R := by
    have := (tauLong_pos' β κ hN1).le
    rw [hR]; positivity
  show ENNReal.ofReal N * ∫⁻ y', (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ‖e.gP N τ t y' z‖ₑ
    ∂(e.mu t) ∂(e.mu t) ≤ _
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  rw [hswap]
  have h2 : (N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ∫⁻ y', ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) ∂(e.mu t) ≤
      ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ENNReal.ofReal R ∂(e.mu t) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
    refine lintegral_mono fun z => ?_
    calc (N : ℝ≥0∞) * (‖e.gP N τ t y z‖ₑ * ∫⁻ y', ‖e.gP N τ t y' z‖ₑ ∂(e.mu t))
        = ‖e.gP N τ t y z‖ₑ * ((N : ℝ≥0∞) * ∫⁻ y', ‖e.gP N τ t y' z‖ₑ ∂(e.mu t)) := by ring
      _ ≤ _ := by gcongr; rw [← hNn]; exact hrow2 z
  have h3 : ∫⁻ z, ‖e.gP N τ t y z‖ₑ * ENNReal.ofReal R ∂(e.mu t) =
      (∫⁻ z, ‖e.gP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R :=
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  calc ENNReal.ofReal N * ((N : ℝ≥0∞) * ∫⁻ z, ‖e.gP N τ t y z‖ₑ *
        ∫⁻ y', ‖e.gP N τ t y' z‖ₑ ∂(e.mu t) ∂(e.mu t))
      ≤ ENNReal.ofReal N * ((∫⁻ z, ‖e.gP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R) := by
        exact mul_le_mul_right (h2.trans_eq h3) _
    _ = (ENNReal.ofReal N * ∫⁻ z, ‖e.gP N τ t y z‖ₑ ∂(e.mu t)) * ENNReal.ofReal R := by ring
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal R := by gcongr
    _ = ENNReal.ofReal (|Cr| * |Cr| * lScale N ^ σ * τ ^ 4) := by
        rw [← ENNReal.ofReal_mul hR0]
        congr 1
        have hL2 : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
          rw [← Real.rpow_add hL0]; ring_nf
        rw [hR]
        calc _ = |Cr| * |Cr| * (lScale N ^ (σ / 2) * lScale N ^ (σ / 2)) * τ ^ 4 := by ring
          _ = _ := by rw [hL2]

/-- **`H_{g^τ}` bounds** (rev3 L1405-1410): the supremum of
`H_D(y, y') = N ∫ |g^τ(y, z)| |g^τ(y', z)| dμ_t(z)` is `≼ τ³ M` (`hDg_sup_long`) and its row
integral multiplied by `N` is `≼ τ⁴` (`hDg_row_long`). -/
theorem hDg_bounds_long : PairDet fun N σ C e t =>
    (∀ y y' : Phase, e.HDg N t y y' ≤
      ENNReal.ofReal (C * lScale N ^ σ * (tauLong e.β e.κ N ^ 3 * MLong e.β N))) ∧
    (∀ y : Phase, ENNReal.ofReal N * ∫⁻ y', e.HDg N t y y' ∂(e.mu t) ≤
      ENNReal.ofReal (C * lScale N ^ σ * tauLong e.β e.κ N ^ 4)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := hDg_sup_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := hDg_row_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨max C₁ C₂, max (max N₁ N₂) 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN1⟩ := hN
  have hL : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (lScale_pos' hN1).le _
  have hτ : 0 ≤ tauLong β κ N := (tauLong_pos' β κ hN1).le
  have hM : 0 ≤ MLong β N := (zero_le_one).trans (pg_one_le_MLong hD.β_mem.1 hN1)
  refine ⟨fun y y' => (h₁ f φ N Kε ob hS hN₁ t ht y y').trans (ENNReal.ofReal_le_ofReal ?_),
    fun y => (h₂ f φ N Kε ob hS hN₂ t ht y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hL)
      (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hL)
      (by positivity)

/-! ### Measurability and real row integrals -/

/-- Joint measurability in `(z, z')` of a pair function whose values at the pairs `(z_i, z_k)` of
a configuration are measurable in `(t, Z)` (`N ≥ 2`: put `z` at label `0` and `z'` elsewhere). -/
theorem rowgood_measurable_uncurry {γ : Type*} [MeasurableSpace γ] {N : ℕ} (hN : 2 ≤ N)
    (F : ℝ → Phase → Phase → γ)
    (hF : ∀ i k : Fin N, Measurable fun q : ℝ × Config N => F q.1 (q.2 i) (q.2 k)) (t : ℝ) :
    Measurable (Function.uncurry (F t)) := by
  set i₀ : Fin N := ⟨0, by omega⟩
  set i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  set ι : Phase × Phase → ℝ × Config N := fun p => (t, fun j => if j = i₀ then p.1 else p.2)
  have hι : Measurable ι := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j = i₀
    · simp only [hj, ite_true]; exact measurable_fst
    · simp only [hj, ite_false]; exact measurable_snd
  have : Function.uncurry (F t) = (fun q : ℝ × Config N => F q.1 (q.2 i₀) (q.2 i₁)) ∘ ι := by
    funext p
    rcases p with ⟨z, z'⟩
    simp [ι, hne]
  rw [this]
  exact (hF i₀ i₁).comp hι

/-- `N ∫ H(z, ·) dμ ≤ K` from `N ∫⁻ H(z, ·) dμ ≤ K` (`H ≥ 0` measurable, `K ≥ 0`). -/
theorem rowgood_real_row_le {μ : Measure Phase} {N : ℕ} {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H)) (hH0 : ∀ z z', 0 ≤ H z z') {K : ℝ} (hK : 0 ≤ K)
    (z : Phase) (h : ENNReal.ofReal N * ∫⁻ z', ENNReal.ofReal (H z z') ∂μ ≤ ENNReal.ofReal K) :
    (N : ℝ) * ∫ z', H z z' ∂μ ≤ K := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z' => hH0 z z')
    (hHm.comp measurable_prodMk_left).aestronglyMeasurable]
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg N),
    ENNReal.toReal_ofReal hK] at h1
  exact h1

/-! ### Scales -/

/-- `D_0 = L^{κ/4} = N^{κ/168}`. -/
theorem D0Long_eq_rpow (κ : ℝ) (N : ℕ) : D0Long κ N = (N : ℝ) ^ (κ / 168) := by
  unfold D0Long lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

/-- `L^{42 s} = N^s`. -/
theorem lScale_rpow_mul_42 (s : ℝ) (N : ℕ) : lScale N ^ (42 * s) = (N : ℝ) ^ s := by
  unfold lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

/-- `N^{κ/168} = D_0 ≤ p` (`a ≥ κ/4`). -/
theorem rowgood_rpow_le_pLong {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (κ / 168) ≤ pLong β κ N := by
  rw [← D0Long_eq_rpow]
  unfold D0Long pLong
  refine Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN) ?_
  have := (aZero_bounds hβ).1
  unfold aExp
  linarith

/-! ### The deterministic step -/

/-- **The row-good set from Lemma `delete`** (rev3 L1209-1216, L1420-1424): if `GV` satisfies
the conclusions of `delete_lemma_symmetric` for `V` with threshold `D_0` and `GH` those for
`H_D/b` (`H_D ≤ b`, `b D_0 ≤ D_0 L^σ τ³ M`), then
`𝒢₀ = (GV ∩ GH) \ {i : ∃ k ≠ i, Z^*_{ik} ≥ 1}` is row-good and its complement has at most
`#GVᶜ + #GHᶜ + #{i : ∃ k ≠ i, Z^*_{ik} ≥ 1}` elements. -/
theorem rowGood_of_delete (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Z : Config N) (σ : ℝ)
    (GV GH : Finset (Fin N)) {b : ℝ} (hb : 0 < b)
    (hV1 : ∀ i, ∑ j ∈ GV.erase i, e.Vvis N t (Z i) (Z j) ≤ D0Long e.κ N)
    (hV2 : ∀ i ∈ GV, ∑ j ∈ Finset.univ.erase i, e.Vvis N t (Z i) (Z j) ≤ D0Long e.κ N)
    (hHb : ∀ z z', e.HDg N t z z' ≤ ENNReal.ofReal b)
    (hH1 : ∀ i, ∑ j ∈ GH.erase i, (e.HDg N t (Z i) (Z j) / ENNReal.ofReal b).toReal ≤
      D0Long e.κ N)
    (hbD : b * D0Long e.κ N ≤
      D0Long e.κ N * (lScale N ^ σ * tauLong e.β e.κ N ^ 3 * MLong e.β N)) :
    IsRowGoodLong e N t Z σ ((GV ∩ GH) \ (Finset.univ.filter
        (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k)))) ∧
      ((GV ∩ GH) \ (Finset.univ.filter
        (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k))))ᶜ.card ≤
        GVᶜ.card + GHᶜ.card + (Finset.univ.filter
          (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k))).card := by
  set Bad := Finset.univ.filter (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k)) with hBad
  set G := (GV ∩ GH) \ Bad with hG
  have hV0 : ∀ z z', 0 ≤ e.Vvis N t z z' := fun z z' => (e.Vvis_mem hN t z z').1
  have hGV : G ⊆ GV := fun i hi => (Finset.mem_inter.1 (Finset.mem_sdiff.1 hi).1).1
  have hGH : G ⊆ GH := fun i hi => (Finset.mem_inter.1 (Finset.mem_sdiff.1 hi).1).2
  refine ⟨⟨fun i hi => hV2 i (hGV hi), fun k => ?_, fun i j hij hZ => ?_, fun i hi => ?_⟩, ?_⟩
  · -- (2) the retained sums at every centre, by symmetry of `V`
    calc ∑ i ∈ G.erase k, e.Vvis N t (Z i) (Z k) = ∑ i ∈ G.erase k, e.Vvis N t (Z k) (Z i) :=
          Finset.sum_congr rfl fun i _ => e.Vvis_comm N t _ _
      _ ≤ ∑ i ∈ GV.erase k, e.Vvis N t (Z k) (Z i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase k hGV)
            fun i _ _ => hV0 _ _
      _ ≤ _ := hV1 k
  · -- (3) both ends of a pair with `Z^* ≥ 1` are omitted
    have hi : i ∈ Bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hij.symm, hZ⟩
    have hj : j ∈ Bad := Finset.mem_filter.2
      ⟨Finset.mem_univ _, i, hij, by rw [e.Zstar_comm]; exact hZ⟩
    exact ⟨fun h => (Finset.mem_sdiff.1 h).2 hi, fun h => (Finset.mem_sdiff.1 h).2 hj⟩
  · -- (4) the `H_D` rows
    have hbne : ENNReal.ofReal b ≠ 0 := by simpa using hb
    have hfin : ∀ j, e.HDg N t (Z i) (Z j) / ENNReal.ofReal b ≠ ∞ := fun j =>
      ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hHb _ _)) hbne
    have hsplit : ∀ j, e.HDg N t (Z i) (Z j) = ENNReal.ofReal b *
        ENNReal.ofReal ((e.HDg N t (Z i) (Z j) / ENNReal.ofReal b).toReal) := fun j => by
      rw [ENNReal.ofReal_toReal (hfin j), ENNReal.mul_div_cancel hbne ENNReal.ofReal_ne_top]
    calc ∑ i' ∈ G.erase i, e.HDg N t (Z i) (Z i')
        ≤ ∑ i' ∈ GH.erase i, e.HDg N t (Z i) (Z i') :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset_erase i hGH)
      _ = ENNReal.ofReal b * ENNReal.ofReal (∑ j ∈ GH.erase i,
            (e.HDg N t (Z i) (Z j) / ENNReal.ofReal b).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => hsplit j
      _ ≤ ENNReal.ofReal b * ENNReal.ofReal (D0Long e.κ N) := by gcongr; exact hH1 i
      _ = ENNReal.ofReal (b * D0Long e.κ N) := (ENNReal.ofReal_mul hb.le).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbD
  · -- the count
    have hsub : Gᶜ ⊆ GVᶜ ∪ GHᶜ ∪ Bad := by
      intro i hi
      simp only [Finset.mem_compl, hG, Finset.mem_sdiff, Finset.mem_inter, not_and,
        not_not] at hi
      simp only [Finset.mem_union, Finset.mem_compl]
      by_cases h1 : i ∈ GV
      · by_cases h2 : i ∈ GH
        · exact Or.inr (hi ⟨h1, h2⟩)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))

end CoulombCutoff
