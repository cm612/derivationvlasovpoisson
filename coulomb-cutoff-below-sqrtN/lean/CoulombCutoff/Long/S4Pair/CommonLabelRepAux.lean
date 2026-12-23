module

public import CoulombCutoff.Long.S4Pair.Taylor
public import CoulombCutoff.Long.S3Shift.TransferAux
public import CoulombCutoff.Long.S3Shift.ExpLinearAux
public import CoulombCutoff.Long.S4Pair.PrimMajorantAux

/-!
# rev3 §4.5: the repeated-partner sums via Lemma `disjoint` (node B.4.12, helpers)

Helpers for `cl_pos_repeated`, `cl_vel_repeated` and `cl_vel_residual` of `CommonLabelSumAux`
(rev3 L1334-1362): a sum `∑_{i≠j} w_i w_j K(z_i, z_j)` with a nonnegative measurable pair kernel
`K` is `≪ p` with parameter `A` on the event where the incident sums are `≪ 1`, as soon as
`N² E K ≼ 1` (Lemma `disjoint`, `r = 2`, through `disjoint_corollary`).

* `clr_pair_disjoint`: `disjoint_corollary` for `r = 2`, a pair kernel and product weights.
* `clr_repeated_of_parts`: the `PairFixedTimeShift` form, from an expectation bound
  (`CLPairExpStatement`, `≾ 1` in the sense of D16), the measurability of the kernel
  (`CLPairMeasStatement`) and an incident bound (a `PairFixedTimeShift` event).
* Measurability: the weights `w_i` (`clr_weight_measurable`), `h^τ`, `g^τ`, `d`, `C`.
* Incident bounds from `eq:active`, `eq:rowsB` and `shift_domination`
  (`clr_pos_incident`, `clr_vel_incident`).
* The exponent arithmetic `cl_pos_numerics`, `cl_vel_numerics`, `cl_res_numerics`
  (rev3 L1324, L1339-1341).
* The residual: the deterministic restriction to `𝒢` (`clr_res_generic`) and the repeated
  partner `clr_res_pair` (through `clr_repeated_of_parts`).
* The expectations `cl_pos_expectation`, `cl_vel_expectation`, `cl_res_pair_expectation`: from
  the pointwise majorants of `g^τ`, `h^τ` (`PrimMajorantAux`: `prim_g_majorant`,
  `prim_h_majorant`) through `primExp_of_pointwise`, with the integral leaves
  `primMaj_pos_integral`, `primMaj_vel_integral`, `primMaj_res_integral` (`eq:two`).
* The triple sum `cl_res_triple`: Lemma `disjoint`, `r = 3` (`clr_triple_disjoint`), with the
  expectation `clr_res_triple_expectation` (`clr_lintegral_tuples_three_le₂`, `rowg_rows`,
  `bjR_row_one`, `clr_triple_numerics`) and the incident bound `clr_res_triple_incident`
  (`clr_incident_triple_generic`), in tuple form.

Differs from the paper: the expectation bounds are stated as separate leaves, in the `≾ 1`
form `N² E_{μ_t ⊗ μ_t} K ≤ C_σ L^σ` (D16), with `C_{ik}` written as a function of the two points
(`PairEnv.cPairLong`); the residual pair and triple sums carry the factor `D_0 A_*` (the bound
of `q_i + q_k` on `𝒢`) inside the kernel; in `clr_res_triple_expectation` the `≼` of the row
bounds (`eq:rowg`, `eq:bj`) is taken at `σ = κ` and the constants are absorbed by `L^κ` for
`N ≥ N₀`.

Main declarations: `clr_pair_disjoint`, `clr_repeated_of_parts`, `clr_pos_incident`,
`clr_vel_incident`, `clr_res_generic`, `clr_res_pair`, `cl_pos_expectation`,
`cl_vel_expectation`, `cl_res_pair_expectation`, `clr_triple_disjoint`,
`clr_res_triple_expectation`, `clr_res_triple_incident`, `cl_res_triple`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Lemma `disjoint` for a pair kernel -/

/-- **Lemma `disjoint`, `r = 2`, for a pair kernel and product weights** (rev3 L846-848; B.2.4).
For `w_{ij} = w_i w_j` and `K_{(i,j)}(z) = K(z_i, z_j)`, the hypothesis `N² E K ≤ L^{-c₁} p`
bounds the expectation of `∑_{i≠j} K(z_i, z_j)`, and the incident sum of a label `i` is
`∑_{j≠i} (w_i w_j K_{ij} + w_j w_i K_{ji})` (`sum_tuples_two`). -/
theorem clr_pair_disjoint {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (K : Phase → Phase → ℝ),
        Measurable (Function.uncurry K) → (∀ z z', 0 ≤ K z z') →
        ∀ (w : Fin N → Config N → ℝ), (∀ i, Measurable (w i)) →
        (∀ i Z, 0 ≤ w i Z ∧ w i Z ≤ 1) →
        (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (K z z') ∂μ ∂μ ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ i, ∑ j ∈ Finset.univ.erase i, w i Z * w j Z * K (Z i) (Z j) ∧
            ∀ i, ∑ j ∈ Finset.univ.erase i,
              (w i Z * w j Z * K (Z i) (Z j) + w j Z * w i Z * K (Z j) (Z i)) ≤
                lScale N ^ (-c₂)} := by
  obtain ⟨c₃, hc₃, H⟩ := disjoint_corollary hβ hκ (r := 2) (by norm_num) hc₁ hc₂
  refine ⟨c₃, hc₃, fun A hA => ?_⟩
  obtain ⟨N₀, H⟩ := H A hA
  refine ⟨N₀, fun N hN μ _ K hKm hK0 w hwm hw hE => ?_⟩
  classical
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set Kf : (Fin 2 → Fin N) → (Fin 2 → Phase) → ℝ := fun _ x => K (x 0) (x 1) with hKf
  set w' : (Fin 2 → Fin N) → Config N → ℝ := fun I Z => w (I 0) Z * w (I 1) Z with hw'
  have hKfm : ∀ I, Measurable (Kf I) := fun I =>
    (hKm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry K) ∘ fun x : Fin 2 → Phase => (x 0, x 1)))
  have hKf0 : ∀ I x, 0 ≤ Kf I x := fun I x => hK0 _ _
  have hw'm : ∀ I, Measurable (w' I) := fun I => (hwm _).mul (hwm _)
  have hw'01 : ∀ I Z, 0 ≤ w' I Z ∧ w' I Z ≤ 1 := fun I Z =>
    ⟨mul_nonneg (hw _ _).1 (hw _ _).1,
      (mul_le_mul (hw _ _).2 (hw _ _).2 (hw _ _).1 zero_le_one).trans (one_mul 1).le⟩
  -- the expectation
  have hKe : Measurable (Function.uncurry fun z z' : Phase => ENNReal.ofReal (K z z')) :=
    (ENNReal.measurable_ofReal.comp hKm : Measurable (ENNReal.ofReal ∘ Function.uncurry K))
  have hS : ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a))) ∂P ≤
      ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) := by
    refine le_trans ?_ hE
    have h1 : ∑ I ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a))) ∂P =
        ∑ a, ∑ b ∈ Finset.univ.erase a, ∫⁻ Z, ENNReal.ofReal (K (Z a) (Z b)) ∂P :=
      sum_tuples_two (fun a b => ∫⁻ Z, ENNReal.ofReal (K (Z a) (Z b)) ∂P)
    rw [h1]
    calc ∑ a, ∑ b ∈ Finset.univ.erase a, ∫⁻ Z, ENNReal.ofReal (K (Z a) (Z b)) ∂P
        = ∑ a, ∑ b ∈ Finset.univ.erase a, ∫⁻ z, ∫⁻ z', ENNReal.ofReal (K z z') ∂μ ∂μ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
            expLin_lintegral_pi_pair μ (Finset.ne_of_mem_erase hb).symm
              (fun z z' => ENNReal.ofReal (K z z')) hKe
      _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, ∫⁻ z, ∫⁻ z', ENNReal.ofReal (K z z') ∂μ ∂μ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (K z z') ∂μ ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have H' := H N hN μ Kf hKfm hKf0 w' hw'm hw'01 hS
  unfold ParamExceptionalAt at H' ⊢
  refine (measure_mono ?_).trans H'
  rintro Z ⟨hZ1, hZ2⟩
  refine ⟨?_, fun i => ?_⟩
  · have h2 : ∑ I ∈ tuples N 2, w' I Z * Kf I (fun a => Z (I a)) =
        ∑ i, ∑ j ∈ Finset.univ.erase i, w i Z * w j Z * K (Z i) (Z j) :=
      sum_tuples_two (fun a b => w a Z * w b Z * K (Z a) (Z b))
    exact hZ1.trans_eq h2.symm
  · set X : Fin N → Fin N → ℝ := fun a b => w a Z * w b Z * K (Z a) (Z b) with hX
    have hX0 : ∀ a b, 0 ≤ X a b := fun a b =>
      mul_nonneg (mul_nonneg (hw _ _).1 (hw _ _).1) (hK0 _ _)
    rw [Finset.sum_filter]
    have hT : ∀ T : Fin 2 → Fin N,
        (if ∃ a, T a = i then w' T Z * Kf T (fun a => Z (T a)) else 0) =
          (fun a b => if a = i ∨ b = i then X a b else 0) (T 0) (T 1) := by
      intro T
      simp only [Fin.exists_fin_two, hw', hKf, hX]
    rw [Finset.sum_congr rfl (fun T _ => hT T),
      sum_tuples_two (fun a b => if a = i ∨ b = i then X a b else 0)]
    calc ∑ a, ∑ b ∈ Finset.univ.erase a, (if a = i ∨ b = i then X a b else 0)
        ≤ ∑ a, ∑ b ∈ Finset.univ.erase a,
            ((if a = i then X a b else 0) + (if b = i then X a b else 0)) := by
          gcongr with a _ b _
          by_cases h1 : a = i <;> by_cases h2 : b = i <;> simp [h1, h2, hX0]
      _ = ∑ b ∈ Finset.univ.erase i, X i b + ∑ a ∈ Finset.univ.erase i, X a i := by
          rw [Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single i
              (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
              (fun h => absurd (Finset.mem_univ i) h)]
            exact Finset.sum_congr rfl fun b _ => by simp
          · rw [Finset.sum_congr rfl fun a _ => Finset.sum_ite_eq' (Finset.univ.erase a) i
              (fun b => X a b), ← Finset.sum_filter]
            congr 1
            ext a
            simp [Finset.mem_erase, eq_comm]
      _ = ∑ j ∈ Finset.univ.erase i, (X i j + X j i) := Finset.sum_add_distrib.symm
      _ ≤ lScale N ^ (-c₂) := hZ2 i

/-! ### Measurability -/

/-- A maximal row-good set exists (the empty set is row-good; `N ≥ 1`). -/
theorem clr_exists_maximalRowGood (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (Zn : Config N) (σ : ℝ) : ∃ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 := by
  classical
  have h0 : IsRowGoodLong e N t Zn σ ∅ := by
    refine ⟨fun i hi => absurd hi (Finset.notMem_empty _), fun k => ?_,
      fun i j _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩,
      fun i hi => absurd hi (Finset.notMem_empty _)⟩
    simp only [Finset.erase_empty, Finset.sum_empty]
    exact Real.rpow_nonneg (lScale_pos' hN).le _
  set S := (Finset.univ : Finset (Finset (Fin N))).filter (fun G => IsRowGoodLong e N t Zn σ G)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image S Finset.card hS
  refine ⟨G, (Finset.mem_filter.1 hG).2, fun G' hG' => hmax G' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG'⟩

/-- **The weights `w_i` are measurable in `Z̃`** (rev3 L1203; `N ≥ 2`, `χ` continuous):
`w_i = χ(D_0⁻¹ ∑_{k≠i} (H + Z^*)_{ik})`, with `H = V - min(1, Z^*)` and `V`, `Z^*` measurable
(`rowg_measurable_Vvis`, `rowg_measurable_Zstar`). -/
theorem clr_weight_measurable (e : PairEnv) {N : ℕ} (hN : 2 ≤ N)
    (hsol : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hχ : Continuous e.χ) (t : ℝ) (i : Fin N) :
    Measurable fun Z : Config N => e.weight N t Z i := by
  have hq : Measurable fun Z : Config N => ((t, Z) : ℝ × Config N) :=
    measurable_const.prodMk measurable_id
  have hS : Measurable fun Z : Config N => e.rowS N t Z i := by
    unfold PairEnv.rowS
    refine Finset.measurable_sum _ fun k _ => ?_
    have hV := (rowg_measurable_Vvis e N hN hsol hchar i k).comp hq
    have hZ := (rowg_measurable_Zstar e N hN hsol hchar i k).comp hq
    simp only [Function.comp_def] at hV hZ
    have hH : Measurable fun Z : Config N => e.Hvis N t (Z i) (Z k) := by
      have : (fun Z : Config N => e.Hvis N t (Z i) (Z k)) =
          fun Z => e.Vvis N t (Z i) (Z k) - min 1 (e.Zstar N t (Z i) (Z k)) := by
        funext Z
        unfold PairEnv.Vvis
        ring
      rw [this]
      exact hV.sub (measurable_const.min hZ)
    exact hH.add hZ
  unfold PairEnv.weight
  exact hχ.measurable.comp (hS.const_mul _)

/-- `a_{ik}` is measurable in the pair of points (as `s3Transfer_measurable_dPair_pair`). -/
theorem clr_measurable_aPair_pair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hχ : Continuous c.χ) {Kε : Pos → Pos} (hK : Continuous Kε) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.aPair Kε N m t q.1 q.2 := by
  unfold AvgCtx.aPair
  refine Measurable.const_smul (s3Transfer_param_integral_sm (F := fun u : ℝ × (Phase × Phase) =>
    c.shiftK Kε m (c.relPos t (-u.1) u.2.1 u.2.2)) ?_ hm).measurable (((N : ℝ) * m)⁻¹)
  have hR := s3Transfer_relPos_joint_continuous c hφ t
  unfold AvgCtx.shiftK
  exact ((hχ.comp (hR.norm.div_const m)).smul (hK.comp hR)).stronglyMeasurable

/-- `J_{ik}` is measurable in the pair of points (jointly continuous relative paths). -/
theorem clr_measurable_jPair_pair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t Cb ε : ℝ) (N : ℕ) {m : ℝ}
    (hm : 0 ≤ m) : Measurable fun q : Phase × Phase => c.jPair Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.jPair
  refine Measurable.const_mul ?_ _
  have hR := s3Transfer_relPos_joint_continuous c hφ t
  simp_rw [intervalIntegral.integral_of_le hm]
  have hRc : Continuous fun u : (Phase × Phase) × ℝ => c.relPos t (-u.2) u.1.1 u.1.2 :=
    hR.comp (by fun_prop : Continuous fun u : (Phase × Phase) × ℝ => (u.2, u.1.1, u.1.2))
  have hm' : Measurable fun u : (Phase × Phase) × ℝ =>
      (if ‖c.relPos t (-u.2) u.1.1 u.1.2‖ ≤ 4 * m then
        (ε + ‖c.relPos t (-u.2) u.1.1 u.1.2‖) ^ (-(3 : ℝ)) else 0) :=
    Measurable.ite (measurableSet_le hRc.measurable.norm measurable_const)
      ((measurable_const.add hRc.measurable.norm).pow_const _) measurable_const
  exact (hm'.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc 0 m))).measurable

/-- `C_{ik} = Y_{ik} + A_{ik}` as a function of the two points `z_i, z_k` (`PairEnv.Cik`). -/
noncomputable def PairEnv.cPairLong (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) : Pos :=
  (N : ℝ)⁻¹ • (e.Kε (z.1 - z'.1) - e.Kmid N (z.1 - z'.1)) -
    ((N : ℝ) - 1)⁻¹ • selfField e.ω e.f t z.1 + e.Aik N t z z'

/-- `C_{ik} = cPairLong(z_i, z_k)`. -/
theorem PairEnv.Cik_eq_cPairLong (e : PairEnv) (N : ℕ) (t : ℝ) (Zn : Config N) (i k : Fin N) :
    e.Cik N t Zn i k = e.cPairLong N t (Zn i) (Zn k) := rfl

section datum

variable {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
  {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}

/-- `0 ≤ τ < 1` for `N ≥ 2`. -/
theorem clr_tau_mem (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (hN : 2 ≤ N) :
    0 ≤ tauLong β κ N ∧ tauLong β κ N < 1 := by
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 < κ := hD.κ_mem.1
  have hN1' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
  exact ⟨(Real.rpow_pos_of_pos (by linarith) _).le,
    Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ hκ])⟩

/-- `clampT T t = t` on `[0, T]`. -/
theorem clr_clampT_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : clampT T t = t := by
  unfold clampT
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- `(z, z') ↦ h^τ_t(z, z')` is measurable, `t ∈ [0, T]`. -/
theorem clr_hP_measurable (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable fun q : Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).hP N
        (tauLong β κ N) t q.1 q.2 := by
  obtain ⟨hτ0, hτ1⟩ := clr_tau_mem hD hS.two_le
  have h := (PairEnv.measAux_measurable_gP_hP _
    (PairEnv.measAux_continuous_primPB_clamp hD hS _ rfl hτ0 hτ1).1).2
  have h2 := h.comp (measurable_const.prodMk measurable_id :
    Measurable fun q : Phase × Phase => ((t, q) : ℝ × Phase × Phase))
  convert h2 using 1
  funext q
  simp only [Function.comp_apply, clr_clampT_eq ht]

/-- `(z, z') ↦ g^τ_t(z, z')` is measurable, `t ∈ [0, T]`. -/
theorem clr_gP_measurable (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable fun q : Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).gP N
        (tauLong β κ N) t q.1 q.2 := by
  have h := PairEnv.gP_tau_measurable_clamp hD hS
  have h2 := h.comp (measurable_const.prodMk measurable_id :
    Measurable fun q : Phase × Phase => ((t, q) : ℝ × Phase × Phase))
  convert h2 using 1
  funext q
  simp only [Function.comp_apply, clr_clampT_eq ht]

/-- `(z, z') ↦ d_t(z, z')` is measurable. -/
theorem clr_dik_measurable (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (t : ℝ) :
    Measurable fun q : Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).dik N t q.1 q.2 :=
  s3Transfer_measurable_dPair_pair _ (IsVlasovCharacteristic.continuous_aux hS.sol hS.char) t
    (mLong_pos' β κ (show 1 ≤ N by have := hS.two_le; omega)).le
    hD.profile.contDiff.continuous hS.kernel.continuous N

/-- `(z, z') ↦ C_t(z, z')` is measurable. -/
theorem clr_cPair_measurable (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (t : ℝ) :
    Measurable fun q : Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).cPairLong N t
        q.1 q.2 := by
  have hKc : Continuous Kε := hS.kernel.continuous
  have hχ : Continuous χ := hD.profile.contDiff.continuous
  have hcut : Continuous (kernelCut χ Kε (mLong β κ N)) := by
    unfold kernelCut
    exact (hχ.comp (continuous_norm.div_const _)).smul hKc
  have hE : Continuous (selfField ω f t) :=
    (hS.sol.field_continuous.comp (continuous_const.prodMk continuous_id) :
      Continuous ((fun p : ℝ × Pos => selfField ω f p.1 p.2) ∘ fun x : Pos => (t, x)))
  have hx : Continuous fun q : Phase × Phase => q.1.1 - q.2.1 :=
    (continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)
  have hY : Continuous fun q : Phase × Phase =>
      (N : ℝ)⁻¹ • (Kε (q.1.1 - q.2.1) - kernelCut χ Kε (mLong β κ N) (q.1.1 - q.2.1)) -
        ((N : ℝ) - 1)⁻¹ • selfField ω f t q.1.1 :=
    by fun_prop
  have hA := clr_measurable_aPair_pair
    (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ)
    (IsVlasovCharacteristic.continuous_aux hS.sol hS.char) t
    (mLong_pos' β κ (show 1 ≤ N by have := hS.two_le; omega)).le hχ hKc N
  exact hY.measurable.add hA

/-- `(z, z') ↦ J_t(z, z')` is measurable. -/
theorem clr_Jik_measurable (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (Cb t : ℝ) :
    Measurable fun q : Phase × Phase =>
      (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Jik Cb N t
        q.1 q.2 :=
  clr_measurable_jPair_pair _ (IsVlasovCharacteristic.continuous_aux hS.sol hS.char) t Cb _ N
    (mLong_pos' β κ (show 1 ≤ N by have := hS.two_le; omega)).le

end datum

/-! ### The generic reduction -/

/-- The expectation hypothesis `N² E_{μ_t ⊗ μ_t} K ≾ 1` (D16: `≤ C_σ L^σ` for every `σ > 0`)
for a family of pair kernels `K = Kf C_b e N t` (`C_b` the constant of `B`, `J`), uniformly in
`t ∈ [0, T]`. -/
def CLPairExpStatement (Kf : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb →
      ∀ σ : ℝ, 0 < σ → ∃ (Cσ : ℝ) (N₀ : ℕ),
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
          (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal
              (Kf Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t z z')
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t ≤
            ENNReal.ofReal (Cσ * lScale N ^ σ)

/-- The measurability of the pair kernels `K = Kf C_b e N t`, `t ∈ [0, T]`. -/
def CLPairMeasStatement (Kf : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ) : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb →
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → ∀ t ∈ Set.Icc (0 : ℝ) T,
          Measurable (Function.uncurry
            (Kf Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t))

/-- `a - 2κ > 0` (`a = a_0 + 10κ`, `a_0 ≥ a_* > 0`). -/
theorem clr_aExp_sub_pos {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) : 0 < aExp β κ - 2 * κ := by
  unfold aExp aZero aStar yExp
  have h1 : (42 + 4 * (42 * β - 21)) / 11 ≤ max ((42 + 4 * (42 * β - 21)) / 11)
      ((29 * (42 * β - 21) - 21) / 10) := le_max_left _ _
  linarith

/-- **Repeated partner via Lemma `disjoint`** (rev3 L1352-1360; B.4.12): for a nonnegative
measurable pair kernel with `N² E K ≾ 1` and incident sums `≪ 1` with parameter `A`,
`∑_{i≠j} w_i w_j K(z_i, z_j) ≪ p` with parameter `A` (`clr_pair_disjoint` at `c₁ = κ`,
`c₂ = c_I/2`; the incident event is joined by `each_paramExc_union`). -/
theorem clr_repeated_of_parts (Kf : ℝ → PairEnv → ℕ → ℝ → Phase → Phase → ℝ)
    (hK0 : ∀ Cb e N t z z', 0 < Cb → 1 ≤ N → 0 ≤ Kf Cb e N t z z')
    (hmeas : CLPairMeasStatement Kf) (hexp : CLPairExpStatement Kf)
    (hinc : PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
      ∀ i, ∑ j ∈ Finset.univ.erase i,
        (e.weight N t Zn i * e.weight N t Zn j * Kf Cb e N t (Zn i) (Zn j) +
          e.weight N t Zn j * e.weight N t Zn i * Kf Cb e N t (Zn j) (Zn i)) ≤
        CA * lScale N ^ (-c₁)) :
    PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
      ∑ i, ∑ j ∈ Finset.univ.erase i,
          e.weight N t Zn i * e.weight N t Zn j * Kf Cb e N t (Zn i) (Zn j) ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cI, hcI, HI⟩ := hinc ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₃, hc₃, HD⟩ := clr_pair_disjoint hβ hκ (c₁ := κ) (c₂ := cI / 2) hκ (by linarith)
  refine ⟨c₃, hc₃, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨Cσ, Ne, HE⟩ := hexp ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb κ hκ
  obtain ⟨_, HI⟩ := HI Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAi, Ni, HI⟩ := HI (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨Nd, HD⟩ := HD (A + 1) (by linarith)
  obtain ⟨N1, h1⟩ := eventually_le_lScale_rpow (|CAi|) (half_pos hcI)
  obtain ⟨N2, h2⟩ := eventually_le_lScale_rpow (|Cσ|) (clr_aExp_sub_pos hβ.1 hκ)
  refine ⟨1, max (max Ni Nd) (max Ne (max N1 (max N2 2))), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNi, hNd⟩, hNe, hN1', hN2', hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have := referenceDensity_isProbability hLD hLS hS.two_le ht
  set L := lScale N with hLd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  -- the expectation: `C_σ L^κ ≤ L^{-κ} p`
  have hE := HE f φ N Kε ob hS hNe t ht
  have hE' := hE.trans (ENNReal.ofReal_le_ofReal (show Cσ * L ^ κ ≤
      L ^ (-κ) * pLong β κ N by
    have h2' : |Cσ| ≤ L ^ (aExp β κ - 2 * κ) := h2 N hN2'
    have e1 : L ^ (-κ) * pLong β κ N = L ^ κ * L ^ (aExp β κ - 2 * κ) := by
      unfold pLong
      rw [← hLd, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    rw [e1, mul_comm Cσ]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2')
      (Real.rpow_nonneg hL0.le _)))
  have hDis := HD N hNd (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
    (Kf Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t)
    (hmeas ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb f φ N Kε ob hS t ht)
    (fun z z' => hK0 Cb _ N t z z' hCb hN1)
    (fun i Z => (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).weight
      N t Z i)
    (fun i => clr_weight_measurable _ hS.two_le hS.sol hS.char
      hD.profile.contDiff.continuous t i)
    (fun i Z => hD.profile.mem_Icc_fixedCore _) hE'
  unfold ParamExceptionalAt at hDis
  refine each_paramExc_union hβ hκ hN1 ?_ hDis (HI f φ N Kε ob hS hNi t ht)
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_cases hI : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (e.weight N t Z i * e.weight N t Z j * Kf Cb e N t (Z i) (Z j) +
        e.weight N t Z j * e.weight N t Z i * Kf Cb e N t (Z j) (Z i)) ≤ CAi * L ^ (-cI)
  · refine Or.inl ⟨?_, fun i => (hI i).trans ?_⟩
    · have := not_le.1 hZ
      rw [one_mul] at this
      exact this.le
    · have e2 : L ^ (cI / 2) * L ^ (-cI) = L ^ (-(cI / 2)) := by
        rw [← Real.rpow_add hL0]
        ring_nf
      rw [← e2]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h1 N hN1'))
        (Real.rpow_nonneg hL0.le _)
  · exact Or.inr ⟨hO, hI⟩

/-! ### Exponent arithmetic -/

/-- `2y - e + max(a_*, 2y) ≤ -12κ` (rev3 L1324: `D_0 M m M_1 ≪ 1`). -/
theorem cl_exp_pos {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    2 * yExp β - eExp β κ + max (aStar β) (2 * yExp β) ≤ -(12 * κ) := by
  obtain ⟨h1, h2⟩ := hβ
  have he : eExp β κ = max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2) + 12 * κ := rfl
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have h3 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  rcases max_choice (aStar β) (2 * yExp β) with h | h <;> rw [h] <;> linarith

/-- `-γ + 2y + max(0, 9y/10 - 21/10) + 7κ ≤ -2κ`, i.e. `τ M A_* ≤ L^{-2κ}` (rev3 L1341). -/
theorem cl_exp_vel {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    -gammaExp β κ + 2 * yExp β + (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) ≤ -(2 * κ) := by
  obtain ⟨h1, h2⟩ := hβ
  have hg : gammaExp β κ = max (aStar β) ((29 * yExp β - 21) / 10) + 9 * κ := rfl
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have h3 := le_max_left (aStar β) ((29 * yExp β - 21) / 10)
  have h4 := le_max_right (aStar β) ((29 * yExp β - 21) / 10)
  rcases max_choice 0 (9 * yExp β / 10 - 21 / 10) with h | h <;> rw [h] at * <;>
  · have h5 := le_max_left 0 (9 * yExp β / 10 - 21 / 10)
    have h6 := le_max_right 0 (9 * yExp β / 10 - 21 / 10)
    rw [h] at h5 h6
    rw [hg]; linarith

/-- **Cost of the omitted labels, position terms** (rev3 L1324): for `σ ≤ κ/8`,
`L^{3σ} D_0 M m M_1 ≤ L^{-κ/8}`. -/
theorem cl_pos_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≤ κ / 8) :
    lScale N ^ σ * lScale N ^ σ * lScale N ^ σ *
      (D0Long κ N * MLong β N * (mLong β κ N * M1Long β N)) ≤ lScale N ^ (-(κ / 8)) := by
  obtain ⟨hx, hx1, -, -, -, hlM, -, -, hlm, hlM1, -⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hMp : 0 < MLong β N := by unfold MLong cutoffScale; positivity
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hM1p : 0 < M1Long β N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hσp : 0 < lScale N ^ σ := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ σ) = σ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-(κ / 8))) = -(κ / 8) * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).1 ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    hlσ, hlD, hlM, hlm, hlM1, hlc]
  have h1 := mul_le_mul_of_nonneg_right (cl_exp_pos (κ := κ) hβ) hℓ0
  have h2 := mul_le_mul_of_nonneg_right hσ hℓ0
  nlinarith

/-- **Cost of the omitted labels, velocity terms** (rev3 L1336-1341): for `σ ≤ κ/8`,
`L^{3σ} (D_0 τ M)(D_0 A_*) ≤ L^{-κ/8}`. -/
theorem cl_vel_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≤ κ / 8) :
    lScale N ^ σ * lScale N ^ σ * lScale N ^ σ *
      ((D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N)) ≤
        lScale N ^ (-(κ / 8)) := by
  obtain ⟨hx, hx1, -, -, -, hlM, -, hlτ, -, -, hlA⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hMp : 0 < MLong β N := by unfold MLong cutoffScale; positivity
  have hτp : 0 < tauLong β κ N := Real.rpow_pos_of_pos hx _
  have hAp : 0 < AStarLong β κ N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hσp : 0 < lScale N ^ σ := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ σ) = σ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-(κ / 8))) = -(κ / 8) * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).1 ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), hlσ, hlD, hlM, hlτ, hlA, hlc]
  have h1 := mul_le_mul_of_nonneg_right (cl_exp_vel (κ := κ) hβ) hℓ0
  have h2 := mul_le_mul_of_nonneg_right hσ hℓ0
  nlinarith

/-- `-2e + 42β + max(a_*, 2y) ≤ -24κ`, i.e. `m² M_1/ε ≤ L^{-24κ}` (rev3 L1339-1341). -/
theorem cl_exp_res {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    -(2 * eExp β κ) + 42 * β + max (aStar β) (2 * yExp β) ≤ -(24 * κ) := by
  obtain ⟨h1, h2⟩ := hβ
  have he : eExp β κ = max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2) + 12 * κ := rfl
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have h3 := le_max_left (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have h4 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have h5 := le_max_left (aStar β) (2 * yExp β)
  have h6 := le_max_right (aStar β) (2 * yExp β)
  rcases max_choice (aStar β) (2 * yExp β) with h | h <;> rw [h] at h5 h6 ⊢ <;> linarith

/-- The comparisons of scales used for the residual: `A_* ≤ M_1`, `1 ≤ M_1`, `1 ≤ D_0` and
`D_0 A_* m ≤ 1` (`κ < 10^{-5}`). -/
theorem cl_res_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    AStarLong β κ N ≤ M1Long β N ∧ 1 ≤ M1Long β N ∧ 1 ≤ D0Long κ N ∧
      D0Long κ N * AStarLong β κ N * mLong β κ N ≤ 1 := by
  have hx1 : 1 ≤ lScale N := lScale_one_le hN
  have hx : 0 < lScale N := by linarith
  have ha : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have hy : yExp β = 42 * β - 21 := rfl
  have he : eExp β κ = max (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2) + 12 * κ := rfl
  have h4 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have h5 := le_max_left (aStar β) (2 * yExp β)
  have h7 : max 0 (9 * yExp β / 10 - 21 / 10) ≤ 1 :=
    max_le (by norm_num) (by rw [hy]; linarith [hβ.2])
  have h8 : 0 ≤ max 0 (9 * yExp β / 10 - 21 / 10) := le_max_left _ _
  have haS : 42 / 11 ≤ aStar β := by rw [ha, hy]; linarith [hβ.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AStarLong M1Long
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hκ.2])
  · exact Real.one_le_rpow hx1 (by linarith)
  · exact Real.one_le_rpow hx1 (by linarith [hκ.1])
  · unfold D0Long AStarLong mLong
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    refine Real.rpow_le_one_of_one_le_of_nonpos hx1 ?_
    have hy0 : 0 ≤ yExp β := by rw [hy]; linarith [hβ.1]
    linarith [hκ.1]

/-- **Cost of the omitted labels, residual** (rev3 L1336-1341): for `σ ≤ κ/8`,
`L^{4σ} (D_0 τ M)(D_0 A_* m²/ε)(D_0 M_1) ≤ L^{-κ/8}`
(`τ M A_* ≤ L^{-2κ}`, `m² M_1/ε ≤ L^{-24κ}`). -/
theorem cl_res_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : σ ≤ κ / 8) :
    lScale N ^ σ * lScale N ^ σ * lScale N ^ σ * lScale N ^ σ *
      ((D0Long κ N * tauLong β κ N * MLong β N) *
        (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) *
        (D0Long κ N * M1Long β N)) ≤ lScale N ^ (-(κ / 8)) := by
  obtain ⟨hx, hx1, -, hlε, -, hlM, -, hlτ, hlm, hlM1, hlA⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hMp : 0 < MLong β N := by unfold MLong cutoffScale; positivity
  have hτp : 0 < tauLong β κ N := Real.rpow_pos_of_pos hx _
  have hAp : 0 < AStarLong β κ N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hM1p : 0 < M1Long β N := Real.rpow_pos_of_pos hx _
  have hεp : 0 < cutoffScale β N := cutoffScale_pos' β hN
  have hσp : 0 < lScale N ^ σ := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ σ) = σ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-(κ / 8))) = -(κ / 8) * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hx _)).1 ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow, hlσ, hlD, hlM,
    hlτ, hlA, hlc, hlm, hlε, hlM1, Nat.cast_ofNat]
  have h1 := mul_le_mul_of_nonneg_right (cl_exp_vel (κ := κ) hβ) hℓ0
  have h2 := mul_le_mul_of_nonneg_right (cl_exp_res (κ := κ) hβ) hℓ0
  have h3 := mul_le_mul_of_nonneg_right hσ hℓ0
  nlinarith

/-! ### Incident bounds -/

/-- Deterministic incident bound: if the row-and-column sums of `F ≥ 0` at a label `i` with
`w_i > 0` are `≤ R` and the partner factor `D ≥ 0` is `≤ Q` at the pairs with positive weights,
then `∑_{j≠i} (w_i w_j F_{ij} D_{ij} + w_j w_i F_{ji} D_{ji}) ≤ R Q` (`0 ≤ w ≤ 1`). -/
theorem clr_incident_generic {N : ℕ} (w : Fin N → ℝ) (F D : Fin N → Fin N → ℝ) {R Q : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hF0 : ∀ a b, 0 ≤ F a b)
    (hD0 : ∀ a b, 0 ≤ D a b) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (i : Fin N)
    (hrow : 0 < w i → ∑ j ∈ Finset.univ.erase i, (F i j + F j i) ≤ R)
    (hDij : 0 < w i → ∀ j, j ≠ i → D i j ≤ Q)
    (hDji : 0 < w i → ∀ j, j ≠ i → 0 < w j → D j i ≤ Q) :
    ∑ j ∈ Finset.univ.erase i, (w i * w j * (F i j * D i j) + w j * w i * (F j i * D j i)) ≤
      R * Q := by
  rcases (hw0 i).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, mul_zero, zero_add, Finset.sum_const_zero]
    exact mul_nonneg hR hQ
  have hww : ∀ a b, w a * w b ≤ 1 := fun a b =>
    (mul_le_mul (hw1 a) (hw1 b) (hw0 b) zero_le_one).trans (one_mul 1).le
  calc ∑ j ∈ Finset.univ.erase i, (w i * w j * (F i j * D i j) + w j * w i * (F j i * D j i))
      ≤ ∑ j ∈ Finset.univ.erase i, (F i j + F j i) * Q := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have h1 : w i * w j * (F i j * D i j) ≤ F i j * Q :=
          calc w i * w j * (F i j * D i j) ≤ 1 * (F i j * Q) :=
                mul_le_mul (hww i j) (mul_le_mul_of_nonneg_left (hDij hpos j hji) (hF0 i j))
                  (mul_nonneg (hF0 i j) (hD0 i j)) zero_le_one
            _ = F i j * Q := one_mul _
        have h2 : w j * w i * (F j i * D j i) ≤ F j i * Q := by
          rcases (hw0 j).eq_or_lt with hj0 | hjpos
          · rw [← hj0, zero_mul, zero_mul]
            exact mul_nonneg (hF0 j i) hQ
          · calc w j * w i * (F j i * D j i) ≤ 1 * (F j i * Q) :=
                  mul_le_mul (hww j i)
                    (mul_le_mul_of_nonneg_left (hDji hpos j hji hjpos) (hF0 j i))
                    (mul_nonneg (hF0 j i) (hD0 j i)) zero_le_one
              _ = F j i * Q := one_mul _
        linarith
    _ = (∑ j ∈ Finset.univ.erase i, (F i j + F j i)) * Q := (Finset.sum_mul _ _ _).symm
    _ ≤ R * Q := mul_le_mul_of_nonneg_right (hrow hpos) hQ

/-- **Incident bound, position terms** (rev3 L1358-1360; B.4.12): with parameter `A`, on `eq:occ`,
`∑_{j≠i} (w_i w_j |h^τ_{ij}| |d_{ij}| + w_j w_i |h^τ_{ji}| |d_{ji}|) ≤ C_A L^{-κ/8}`.  Proof: at
`σ₀ = κ/16`, for `w_i > 0` the row-and-column sum of `|h^τ|` is `≤ C_A L^{σ₀} D_0 M`
(`eq:active`, for a maximal row-good set, which exists), and `|d_{ij}|, |d_{ji}| ≤ K B_{ij} ≤ K B_i
≤ K C_σ L^{σ₀} m M_1` (`shift_domination`, `B` symmetric, `eq:rowsB`); then
`L^{2σ₀} D_0 M m M_1 ≤ L^{-κ/8}` (`cl_pos_numerics`). -/
theorem clr_pos_incident : PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∀ i, ∑ j ∈ Finset.univ.erase i,
      (e.weight N t Zn i * e.weight N t Zn j *
          (‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.dik N t (Zn i) (Zn j)‖) +
        e.weight N t Zn j * e.weight N t Zn i *
          (‖e.hP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖ * ‖e.dik N t (Zn j) (Zn i)‖)) ≤
      CA * lScale N ^ (-c₁) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  have hσ₀ : (0 : ℝ) < κ / 16 := by positivity
  refine ⟨κ / 8, by positivity, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb (κ / 16) hσ₀
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, -, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨Cσ, NR, HR⟩ := HR (κ / 16) hσ₀ (A + 1) (by linarith)
  set K : ℝ := |Cd| / Cb with hK
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hCb.le
  refine ⟨|CAa| * (K * |Cσ|), max (max Na NR) (max Nd 1), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNa, hNR⟩, hNd, hN1⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hRB := HR f φ hLS N hNR t ht
  unfold ParamExceptionalAt at hRB
  refine each_paramExc_union hβ hκ hN1 ?_ hRB (HA f φ N Kε ob hS hNa t ht)
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcon
  obtain ⟨hR', hA'⟩ := hcon
  have hRB' := not_not.1 fun h => hR' ⟨hO, h⟩
  have hAct := not_not.1 fun h => hA' ⟨hO, h⟩
  refine hZ fun i => ?_
  obtain ⟨𝒢, h𝒢⟩ := clr_exists_maximalRowGood e hN1 t Z (κ / 16)
  obtain ⟨-, -, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- scales
  set L := lScale N with hLd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm : 0 < m := mLong_pos' β κ hN1
  have hLσ : 0 ≤ L ^ (κ / 16) := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  -- the domination `|d_{ik}| ≤ K B_{ik}`
  have hBik0 : ∀ z z', 0 ≤ e.Bik Cb N t z z' := fun z z' =>
    PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have hdom : ∀ z z' : Phase, ‖e.dik N t z z'‖ ≤ K * e.Bik Cb N t z z' := by
    intro z z'
    have h1 : ‖e.dik N t z z'‖ + m * ‖e.Aik N t z z'‖ ≤
        e.sctx.bPair Cd (cutoffScale β N) N (mLong β κ N) t z z' :=
      (Hd f φ hLS N hNd Kε hS.kernel t ht z z').1
    rw [e.each_bPair_rescale hCb.ne' Cd N t z z'] at h1
    have h2 : Cd / Cb * e.Bik Cb N t z z' ≤ K * e.Bik Cb N t z z' :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hCb.le)
        (hBik0 z z')
    have h3 : 0 ≤ m * ‖e.Aik N t z z'‖ := by positivity
    linarith
  set Q : ℝ := K * (|Cσ| * L ^ (κ / 16) * (m * M1Long β N)) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hdQ : ∀ a b, a ≠ b → ‖e.dik N t (Z a) (Z b)‖ ≤ Q := by
    intro a b hab
    have hB : e.Bik Cb N t (Z a) (Z b) ≤ e.Bi Cb N t Z a := by
      show e.Bik Cb N t (Z a) (Z b) ≤ ∑ k ∈ Finset.univ.erase a, e.Bik Cb N t (Z a) (Z k)
      exact Finset.single_le_sum (f := fun k => e.Bik Cb N t (Z a) (Z k))
        (fun k _ => hBik0 _ _) (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
    have hBi : e.Bi Cb N t Z a ≤ |Cσ| * L ^ (κ / 16) * (m * M1Long β N) :=
      (hRB'.1 a).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity))
    exact (hdom _ _).trans (mul_le_mul_of_nonneg_left (hB.trans hBi) hK0)
  set R : ℝ := |CAa| * L ^ (κ / 16) * (D0Long κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hgen := clr_incident_generic (fun a => e.weight N t Z a)
    (fun a b => ‖e.hP N (tauLong β κ N) t (Z a) (Z b)‖) (fun a b => ‖e.dik N t (Z a) (Z b)‖)
    (fun a => (hw a).1) (fun a => (hw a).2) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) hR0 hQ0 i
    (fun hpos => ((hrowA i hpos).2.1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)))
    (fun _ j hji => hdQ i j hji.symm) (fun _ j hji _ => hdQ j i hji)
  refine hgen.trans ?_
  -- numerics
  have hσ8 : κ / 16 ≤ κ / 8 := by linarith
  have hnum := cl_pos_numerics hβ hκ hN1 hσ8
  have hLσ1 : 1 ≤ L ^ (κ / 16) := Real.one_le_rpow hL1 hσ₀.le
  set X : ℝ := D0Long κ N * MLong β N * (m * M1Long β N) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : R * Q = |CAa| * (K * |Cσ|) * (L ^ (κ / 16) * L ^ (κ / 16) * X) := by
    rw [hRd, hQd, hX]; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc L ^ (κ / 16) * L ^ (κ / 16) * X ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * X := by
        have : L ^ (κ / 16) * L ^ (κ / 16) ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        exact mul_le_mul_of_nonneg_right this hX0
    _ ≤ L ^ (-(κ / 8)) := hnum

/-- **Incident bound, velocity terms** (rev3 L1352-1354; B.4.12): with parameter `A`, on `eq:occ`,
`∑_{j≠i} (w_i w_j |g^τ_{ij}| |C_{ij}| + w_j w_i |g^τ_{ji}| |C_{ji}|) ≤ C_A L^{-κ/8}`.  Proof: at
`σ₀ = κ/16`, for `w_i > 0` the row-and-column sum of `|g^τ|` is `≤ C_A L^{σ₀} D_0 τ M`, and for
`w_a > 0`, `|C_{ab}| ≤ ∑_k |C_{ak}| ≤ C_A L^{σ₀} D_0 A_*` (`eq:active`); then
`L^{2σ₀} D_0² τ M A_* ≤ L^{-κ/8}` (`cl_vel_numerics`). -/
theorem clr_vel_incident : PairFixedTimeShift fun N _ c₁ _ _ _ CA e t Zn =>
    ∀ i, ∑ j ∈ Finset.univ.erase i,
      (e.weight N t Zn i * e.weight N t Zn j *
          (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖e.Cik N t Zn i j‖) +
        e.weight N t Zn j * e.weight N t Zn i *
          (‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖ * ‖e.Cik N t Zn j i‖)) ≤
      CA * lScale N ^ (-c₁) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hσ₀ : (0 : ℝ) < κ / 16 := by positivity
  refine ⟨κ / 8, by positivity, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb (κ / 16) hσ₀
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA A hA C₁ C₂ hC₁
  refine ⟨|CAa| * |CAa|, max Na 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hN1⟩ := hN
  refine le_trans (measure_mono ?_) (HA f φ N Kε ob hS hNa t ht)
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  refine ⟨hO, fun hAct => hZ fun i => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := clr_exists_maximalRowGood e hN1 t Z (κ / 16)
  obtain ⟨-, -, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- scales
  set L := lScale N with hLd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm : 0 < mLong β κ N := mLong_pos' β κ hN1
  have hLσ : 0 ≤ L ^ (κ / 16) := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hτ : 0 ≤ tauLong β κ N := Real.rpow_nonneg hL0.le _
  have hAs : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  set Q : ℝ := |CAa| * L ^ (κ / 16) * (D0Long κ N * AStarLong β κ N) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hCQ : ∀ a b, a ≠ b → 0 < e.weight N t Z a → ‖e.Cik N t Z a b‖ ≤ Q := by
    intro a b hab hpos
    have hq : 0 ≤ e.qLab Cb N t Z a := by
      have hB : 0 ≤ e.Bi Cb N t Z a := by
        show 0 ≤ ∑ k ∈ Finset.univ.erase a, e.Bik Cb N t (Z a) (Z k)
        exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
      show 0 ≤ 1 + e.Bi Cb N t Z a / mLong β κ N
      positivity
    have h1 : ‖e.Cik N t Z a b‖ ≤ ∑ k ∈ Finset.univ.erase a, ‖e.Cik N t Z a k‖ :=
      Finset.single_le_sum (f := fun k => ‖e.Cik N t Z a k‖) (fun k _ => norm_nonneg _)
        (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
    have h2 := (hrowA a hpos).2.2.1
    calc ‖e.Cik N t Z a b‖ ≤ ∑ k ∈ Finset.univ.erase a, ‖e.Cik N t Z a k‖ := h1
      _ ≤ CAa * L ^ (κ / 16) * (D0Long κ N * AStarLong β κ N) := by linarith
      _ ≤ Q := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)
  set R : ℝ := |CAa| * L ^ (κ / 16) * (D0Long κ N * tauLong β κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hgen := clr_incident_generic (fun a => e.weight N t Z a)
    (fun a b => ‖e.gP N (tauLong β κ N) t (Z a) (Z b)‖) (fun a b => ‖e.Cik N t Z a b‖)
    (fun a => (hw a).1) (fun a => (hw a).2) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) hR0 hQ0 i
    (fun hpos => ((hrowA i hpos).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)))
    (fun hpos j hji => hCQ i j hji.symm hpos) (fun _ j hji hj => hCQ j i hji hj)
  refine hgen.trans ?_
  -- numerics
  have hσ8 : κ / 16 ≤ κ / 8 := by linarith
  have hnum := cl_vel_numerics hβ hκ hN1 hσ8
  have hLσ1 : 1 ≤ L ^ (κ / 16) := Real.one_le_rpow hL1 hσ₀.le
  set X : ℝ := (D0Long κ N * tauLong β κ N * MLong β N) * (D0Long κ N * AStarLong β κ N)
    with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : R * Q = |CAa| * |CAa| * (L ^ (κ / 16) * L ^ (κ / 16) * X) := by
    rw [hRd, hQd, hX]; ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc L ^ (κ / 16) * L ^ (κ / 16) * X ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * X := by
        have : L ^ (κ / 16) * L ^ (κ / 16) ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        exact mul_le_mul_of_nonneg_right this hX0
    _ ≤ L ^ (-(κ / 8)) := hnum

/-! ### Measurability of the kernels -/

/-- The position kernel `|h^τ| |d|` is measurable. -/
theorem clr_pos_meas : CLPairMeasStatement fun _ e N t z z' =>
    ‖e.hP N (tauLong e.β e.κ N) t z z'‖ * ‖e.dik N t z z'‖ := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb _ f φ N Kε ob hS t ht
  exact (clr_hP_measurable hD hS ht).norm.mul (clr_dik_measurable hD hS t).norm

/-- The velocity kernel `|g^τ| |C|` is measurable. -/
theorem clr_vel_meas : CLPairMeasStatement fun _ e N t z z' =>
    ‖e.gP N (tauLong e.β e.κ N) t z z'‖ * ‖e.cPairLong N t z z'‖ := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb _ f φ N Kε ob hS t ht
  exact (clr_gP_measurable hD hS ht).norm.mul (clr_cPair_measurable hD hS t).norm

/-- The residual kernel `|g^τ| D_0 A_* J` is measurable. -/
theorem clr_res_pair_meas : CLPairMeasStatement fun Cb e N t z z' =>
    ‖e.gP N (tauLong e.β e.κ N) t z z'‖ *
      (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb _ f φ N Kε ob hS t ht
  exact (clr_gP_measurable hD hS ht).norm.mul ((clr_Jik_measurable hS Cb t).const_mul _)

/-! ### The expectation leaves -/

/-- **The expectation of the position kernel** (rev3 L1355-1358; B.4.12):
`N² E_{μ_t ⊗ μ_t} |h^τ(z, z')| |d(z, z')| ≾ 1`.  Informal proof: `|d| ≤ (C/N) ∫_0^m k_2(-s) ds`
(`shift_domination`, `bPair`) and `|h^τ| ≲ N⁻¹ ∫_0^τ (k_2(t) + k_3(t)) dt` up to one-body terms
(`h^τ = ∇_x P^τ`, `eq:prim`, `|∇^j K^τ| ≲ k_{2+j}` along the characteristics, `τ ≤ 1`); by
`eq:two` (`two_time_integral_long`, `|s|, |t| ≤ 2τ log² N`) `E k_2(-s) k_j(t) ≾ (ε + s + t)^{1-j}`,
and `∫_0^m ∫_0^τ ((ε+s+t)^{-1} + (ε+s+t)^{-2}) dt ds ≲ log N ≾ 1` (rev3: "the same integral
without `t` in the numerator of the second term, integrated also over `[0, m]`"); the one-body
terms by spatial integration (bounded density, `‖h^τ‖_{row,1}` of `eq:rowg`).
Lean proof: `primExp_of_pointwise` with the pointwise bound `primMaj_pos_pointwise`
(`prim_h_majorant`, `shift_domination`) and the integral leaf `primMaj_pos_integral`. -/
theorem cl_pos_expectation : CLPairExpStatement fun _ e N t z z' =>
    ‖e.hP N (tauLong e.β e.κ N) t z z'‖ * ‖e.dik N t z z'‖ := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨Cσ, N₀, H⟩ := primExp_of_pointwise primMaj_pos_pointwise
    primMaj_pos_integral ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  exact ⟨Cσ, N₀, fun f φ N Kε ob hS hN t ht =>
    le_of_le_of_eq (H f φ N Kε ob hS hN t ht) (by rw [mul_one])⟩

/-- **The expectation of the velocity kernel** (rev3 L1352-1354; B.4.12):
`N² E_{μ_t ⊗ μ_t} |g^τ(z, z')| |C(z, z')| ≾ 1`, `C = Y + A`.  Informal proof: rev3 "for a force
at time `-s` use `∫_0^τ ((ε+s+t)^{-1} + t (ε+s+t)^{-2}) dt ≼ 1`, at `s = 0` for `Y` and averaged
over `[0, m]` for `A`": `|g^τ| ≲ N⁻¹ ∫_0^τ (k_2(t) + t k_3(t)) dt` up to one-body terms
(`g^τ = ∇_v P^τ`, the `v`-derivative of the path at time `t` is `O(t)`),
`|Y| ≲ N⁻¹ k_2(0) + N⁻¹ |E_t|`, `|A| ≲ (N m)⁻¹ ∫_0^m k_2(-s) ds`, and `eq:two`
(`two_time_integral_long`); the one-body term `E_t(x_i)/(N - 1)` by `N ‖g^τ‖_{row,1} ≼ τ²`
(`eq:rowg`, `rowg_bound`).
Lean proof: `primExp_of_pointwise` with `primMaj_vel_pointwise` (`prim_g_majorant`) and the
integral leaf `primMaj_vel_integral`. -/
theorem cl_vel_expectation : CLPairExpStatement fun _ e N t z z' =>
    ‖e.gP N (tauLong e.β e.κ N) t z z'‖ * ‖e.cPairLong N t z z'‖ := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨Cσ, N₀, H⟩ := primExp_of_pointwise primMaj_vel_pointwise
    primMaj_vel_integral ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  exact ⟨Cσ, N₀, fun f φ N Kε ob hS hN t ht =>
    le_of_le_of_eq (H f φ N Kε ob hS hN t ht) (by rw [mul_one])⟩

/-- The expectation of the residual kernel with a repeated partner: `N² E |g^τ| J ≾ m`. -/
def CLResPairExpStatement : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb →
      ∀ σ : ℝ, 0 < σ → ∃ (Cσ : ℝ) (N₀ : ℕ),
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
          (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal
              (‖(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).gP N
                  (tauLong β κ N) t z z'‖ *
                (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Jik Cb N t
                  z z')
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t
              ∂vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t ≤
            ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N)

/-- **The residual with a repeated partner, expectation** (rev3 L1346-1350; B.4.12):
`N² E_{μ_t ⊗ μ_t} |g^τ(z, z')| J(z, z') ≾ m`.  Informal proof: `J ≤ (C m/N) ∫_0^m k_3(-s) ds`
(`jPair`) and `|g^τ| ≲ N⁻¹ ∫_0^τ (k_2(t) + t k_3(t)) dt` up to one-body terms; `eq:two` gives
`m ∫_0^m ∫_0^τ ((ε+s+t)^{-2} + t (ε+s+t)^{-3}) dt ds ≲ m log N ≾ m` (rev3's display); the
one-body terms by `N ‖g^τ‖_{row,1} ≼ τ²` (`eq:rowg`) and `‖J‖_{row,1} ≼ m²/N` (`eq:bj`).
Lean proof: `primExp_of_pointwise` with `primMaj_res_pointwise` (`prim_g_majorant`) and the
integral leaf `primMaj_res_integral`. -/
theorem cl_res_pair_expectation : CLResPairExpStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  exact primExp_of_pointwise (F := fun β κ N => mLong β κ N) primMaj_res_pointwise primMaj_res_integral ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ

/-- `N² E |g^τ| D_0 A_* J ≾ 1` from `cl_res_pair_expectation` and `D_0 A_* m ≤ 1`. -/
theorem clr_res_pair_exp (h : CLResPairExpStatement) : CLPairExpStatement fun Cb e N t z z' =>
    ‖e.gP N (tauLong e.β e.κ N) t z z'‖ *
      (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨Cσ, N₀, H⟩ := h ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  refine ⟨|Cσ|, max N₀ 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have H' := H f φ N Kε ob hS hN0 t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  have hL0 : 0 < lScale N := lScale_pos' hN1
  set a : ℝ := D0Long κ N * AStarLong β κ N with had
  have ha : 0 ≤ a := by
    have := (Real.rpow_pos_of_pos hL0 (κ / 4)).le
    have := (Real.rpow_pos_of_pos hL0 (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ)).le
    unfold D0Long AStarLong at had
    rw [had]; positivity
  have ham : a * mLong β κ N ≤ 1 := (cl_res_scales hD.β_mem hD.κ_mem hN1).2.2.2
  have hm0 : 0 ≤ mLong β κ N := (mLong_pos' β κ hN1).le
  have hrw : ∀ z z' : Phase, ENNReal.ofReal (‖e.gP N (tauLong β κ N) t z z'‖ *
      (a * e.Jik Cb N t z z')) =
      ENNReal.ofReal a * ENNReal.ofReal (‖e.gP N (tauLong β κ N) t z z'‖ * e.Jik Cb N t z z') :=
    fun z z' => by rw [← ENNReal.ofReal_mul ha]; congr 1; ring
  calc (N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal (‖e.gP N (tauLong β κ N) t z z'‖ *
        (a * e.Jik Cb N t z z')) ∂μ ∂μ
      = ENNReal.ofReal a * ((N : ℝ≥0∞) ^ 2 * ∫⁻ z, ∫⁻ z', ENNReal.ofReal
          (‖e.gP N (tauLong β κ N) t z z'‖ * e.Jik Cb N t z z') ∂μ ∂μ) := by
        simp_rw [hrw, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N) := by gcongr
    _ = ENNReal.ofReal (a * (Cσ * lScale N ^ σ * mLong β κ N)) := (ENNReal.ofReal_mul ha).symm
    _ ≤ ENNReal.ofReal (|Cσ| * lScale N ^ σ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hLσ : 0 ≤ lScale N ^ σ := (Real.rpow_pos_of_pos hL0 _).le
        calc a * (Cσ * lScale N ^ σ * mLong β κ N) ≤ a * (|Cσ| * lScale N ^ σ * mLong β κ N) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) hm0) ha
          _ = |Cσ| * lScale N ^ σ * (a * mLong β κ N) := by ring
          _ ≤ |Cσ| * lScale N ^ σ * 1 :=
              mul_le_mul_of_nonneg_left ham (mul_nonneg (abs_nonneg _) hLσ)
          _ = |Cσ| * lScale N ^ σ := mul_one _

/-! ### The residual: the repeated partner and the triple sum -/

/-- **Incident bound, residual with a repeated partner** (rev3 L1336-1350; B.4.12): with
parameter `A`, on `eq:occ`,
`∑_{j≠i} (w_i w_j |g^τ_{ij}| D_0 A_* J_{ij} + w_j w_i |g^τ_{ji}| D_0 A_* J_{ji}) ≤ C_A L^{-κ/8}`.
Proof: at `σ₀ = κ/16`, for `w_i > 0` the row-and-column sum of `|g^τ|` is `≤ C_A L^{σ₀} D_0 τ M`
and `J_{ij} = J_{ji} ≤ J_i ≤ C_A L^{σ₀} D_0 A_* m²/ε` (`eq:active`, `J` symmetric); then
`L^{2σ₀} (D_0 τ M)(D_0 A_*)(D_0 A_* m²/ε) ≤ L^{-κ/8}` (`A_* ≤ M_1`, `cl_res_numerics`). -/
theorem clr_res_pair_incident : PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∀ i, ∑ j ∈ Finset.univ.erase i,
      (e.weight N t Zn i * e.weight N t Zn j *
          (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ *
            (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t (Zn i) (Zn j))) +
        e.weight N t Zn j * e.weight N t Zn i *
          (‖e.gP N (tauLong e.β e.κ N) t (Zn j) (Zn i)‖ *
            (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t (Zn j) (Zn i)))) ≤
      CA * lScale N ^ (-c₁) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hσ₀ : (0 : ℝ) < κ / 16 := by positivity
  refine ⟨κ / 8, by positivity, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb (κ / 16) hσ₀
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA A hA C₁ C₂ hC₁
  refine ⟨|CAa| * |CAa|, max Na 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hN1⟩ := hN
  refine le_trans (measure_mono ?_) (HA f φ N Kε ob hS hNa t ht)
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  refine ⟨hO, fun hAct => hZ fun i => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := clr_exists_maximalRowGood e hN1 t Z (κ / 16)
  obtain ⟨-, -, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- scales
  set L := lScale N with hLd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm : 0 < mLong β κ N := mLong_pos' β κ hN1
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hLσ : 0 ≤ L ^ (κ / 16) := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hτ : 0 ≤ tauLong β κ N := Real.rpow_nonneg hL0.le _
  have hAs : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  obtain ⟨hAM, -, -, -⟩ := cl_res_scales hβ hD.κ_mem hN1
  have hJ0 : ∀ z z', 0 ≤ e.Jik Cb N t z z' := fun z z' =>
    AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'
  set Jb : ℝ := |CAa| * L ^ (κ / 16) *
    (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) with hJbd
  set Q : ℝ := D0Long κ N * AStarLong β κ N * Jb with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hJQ : ∀ a b, a ≠ b → 0 < e.weight N t Z a →
      D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z a) (Z b) ≤ Q := by
    intro a b hab hpos
    have h1 : e.Jik Cb N t (Z a) (Z b) ≤ ∑ k ∈ Finset.univ.erase a, e.Jik Cb N t (Z a) (Z k) :=
      Finset.single_le_sum (f := fun k => e.Jik Cb N t (Z a) (Z k)) (fun k _ => hJ0 _ _)
        (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
    have h2 : e.Ji Cb N t Z a ≤ _ := (hrowA a hpos).2.2.2
    have h3 : ∑ k ∈ Finset.univ.erase a, e.Jik Cb N t (Z a) (Z k) ≤ Jb :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ)
        (by positivity))
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
  set R : ℝ := |CAa| * L ^ (κ / 16) * (D0Long κ N * tauLong β κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hgen := clr_incident_generic (fun a => e.weight N t Z a)
    (fun a b => ‖e.gP N (tauLong β κ N) t (Z a) (Z b)‖)
    (fun a b => D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z a) (Z b))
    (fun a => (hw a).1) (fun a => (hw a).2) (fun _ _ => norm_nonneg _)
    (fun _ _ => mul_nonneg (by positivity) (hJ0 _ _)) hR0 hQ0 i
    (fun hpos => ((hrowA i hpos).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)))
    (fun hpos j hji => hJQ i j hji.symm hpos)
    (fun hpos j hji _ => by
      show D0Long κ N * AStarLong β κ N * e.sctx.jPair Cb (cutoffScale β N) N (mLong β κ N) t
        (Z j) (Z i) ≤ Q
      rw [AvgCtx.jPair_symm]
      exact hJQ i j hji.symm hpos)
  refine hgen.trans ?_
  -- numerics
  have hσ8 : κ / 16 ≤ κ / 8 := by linarith
  have hnum := cl_res_numerics hβ hκ hN1 hσ8
  have hLσ1 : 1 ≤ L ^ (κ / 16) := Real.one_le_rpow hL1 hσ₀.le
  set X : ℝ := (D0Long κ N * tauLong β κ N * MLong β N) *
    (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) *
    (D0Long κ N * M1Long β N) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : R * Q ≤ |CAa| * |CAa| * (L ^ (κ / 16) * L ^ (κ / 16) * X) := by
    have : R * Q = |CAa| * |CAa| * (L ^ (κ / 16) * L ^ (κ / 16) *
        ((D0Long κ N * tauLong β κ N * MLong β N) *
          (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) *
          (D0Long κ N * AStarLong β κ N))) := by
      rw [hRd, hQd, hJbd]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAM hD0) (by positivity)
  refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc L ^ (κ / 16) * L ^ (κ / 16) * X ≤
      L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * X := by
        have h1 : L ^ (κ / 16) * L ^ (κ / 16) ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        have h2 : L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) ≤
            L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        exact mul_le_mul_of_nonneg_right (h1.trans h2) hX0
    _ ≤ L ^ (-(κ / 8)) := hnum

/-- The residual with a repeated partner `k = j`, weighted by `D_0 A_*` (the bound of
`q_i + q_k` on `𝒢`): `D_0 A_* ∑_{i≠j} w_i w_j |g^τ_{ij}| J_{ij} ≪ p` with parameter `A`. -/
def CLResPairStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, e.weight N t Zn i * e.weight N t Zn j *
        (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ *
          (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t (Zn i) (Zn j))) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- rev3 L1346-1350, L1360-1361 (B.4.12): Lemma `disjoint` (`clr_repeated_of_parts`) with the
expectation leaf `cl_res_pair_expectation` and the incident bound `clr_res_pair_incident`. -/
theorem clr_res_pair : CLResPairStatement :=
  clr_repeated_of_parts _
    (fun _ e N t z z' hCb hN => mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (lScale_pos' hN).le _) (Real.rpow_nonneg (lScale_pos' hN).le _))
      (AvgCtx.jPair_nonneg _ hCb.le (cutoffScale_pos' e.β hN).le N
        (mLong_pos' e.β e.κ hN).le t z z')))
    clr_res_pair_meas (clr_res_pair_exp cl_res_pair_expectation) clr_res_pair_incident

/-- The residual over three distinct labels, weighted by `D_0 A_*`:
`D_0 A_* ∑_{i,j,k distinct} w_i w_j w_k |g^τ_{ij}| J_{ik} ≪ p` with parameter `A`. -/
def CLResTripleStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        e.weight N t Zn i * e.weight N t Zn j * e.weight N t Zn k *
          (‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖ *
            (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t (Zn i) (Zn k))) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- **Lemma `disjoint`, `r = 3`, for a product kernel and product weights** (rev3 L846-848;
B.2.4): for `K(z_1, z_2, z_3) = F(z_1, z_2) G(z_1, z_3)` and `w_{ijk} = w_i w_j w_k`, the hypothesis
`∑_{(i,j,k) distinct} E K ≤ L^{-c₁} p` bounds the triple sum over distinct labels
(`sum_tuples_three`) with parameter `A` on the event where the incident sums (in tuple form) are
`≤ L^{-c₂}` (`disjoint_corollary`). -/
theorem clr_triple_disjoint {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (F G : Phase → Phase → ℝ),
        Measurable (Function.uncurry F) → Measurable (Function.uncurry G) →
        (∀ z z', 0 ≤ F z z') → (∀ z z', 0 ≤ G z z') →
        ∀ (w : Fin N → Config N → ℝ), (∀ i, Measurable (w i)) →
        (∀ i Z, 0 ≤ w i Z ∧ w i Z ≤ 1) →
        ∑ I ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (F (Z (I 0)) (Z (I 1)) * G (Z (I 0)) (Z (I 2)))
            ∂Measure.pi (fun _ : Fin N => μ) ≤
          ENNReal.ofReal (lScale N ^ (-c₁) * pLong β κ N) →
        ParamExceptionalAt A (pLong β κ N) N μ
          {Z | lScale N ^ (-c₃) * pLong β κ N ≤
              ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
                w i Z * w j Z * w k Z * (F (Z i) (Z j) * G (Z i) (Z k)) ∧
            ∀ a : Fin N, ∑ I ∈ (tuples N 3).filter (fun I => ∃ b, I b = a),
              w (I 0) Z * w (I 1) Z * w (I 2) Z *
                (F (Z (I 0)) (Z (I 1)) * G (Z (I 0)) (Z (I 2))) ≤ lScale N ^ (-c₂)} := by
  obtain ⟨c₃, hc₃, H⟩ := disjoint_corollary hβ hκ (r := 3) (by norm_num) hc₁ hc₂
  refine ⟨c₃, hc₃, fun A hA => ?_⟩
  obtain ⟨N₀, H⟩ := H A hA
  refine ⟨N₀, fun N hN μ _ F G hFm hGm hF0 hG0 w hwm hw hE => ?_⟩
  classical
  have hm01 : Measurable fun x : Fin 3 → Phase => F (x 0) (x 1) :=
    (hFm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry F) ∘ fun x : Fin 3 → Phase => (x 0, x 1)))
  have hm02 : Measurable fun x : Fin 3 → Phase => G (x 0) (x 2) :=
    (hGm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)) :
      Measurable ((Function.uncurry G) ∘ fun x : Fin 3 → Phase => (x 0, x 2)))
  have H' := H N hN μ (fun (_ : Fin 3 → Fin N) (x : Fin 3 → Phase) => F (x 0) (x 1) * G (x 0) (x 2))
    (fun _ => hm01.mul hm02) (fun _ x => mul_nonneg (hF0 _ _) (hG0 _ _))
    (fun I Z => w (I 0) Z * w (I 1) Z * w (I 2) Z)
    (fun I => ((hwm _).mul (hwm _)).mul (hwm _))
    (fun I Z => ⟨mul_nonneg (mul_nonneg (hw _ _).1 (hw _ _).1) (hw _ _).1,
      (mul_le_mul ((mul_le_mul (hw _ _).2 (hw _ _).2 (hw _ _).1 zero_le_one).trans
        (one_mul 1).le) (hw _ _).2 (hw _ _).1 zero_le_one).trans (one_mul 1).le⟩) hE
  unfold ParamExceptionalAt at H' ⊢
  refine (measure_mono ?_).trans H'
  rintro Z ⟨hZ1, hZ2⟩
  refine ⟨hZ1.trans_eq (sum_tuples_three (fun a b c => w a Z * w b Z * w c Z *
    (F (Z a) (Z b) * G (Z a) (Z c)))).symm, hZ2⟩

/-- The expectation of the residual triple kernel, in tuple form:
`∑_{(i,j,k) distinct} E D_0 A_* |g^τ_{ij}| J_{ik} ≤ L^{-κ} p` for `N ≥ N₀`. -/
def CLResTripleExpStatement : Prop :=
  ∀ (ω T β c C₀ κ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ) (n : ℝ) (fin ϕ : Phase → ℝ) (Cg : ℝ),
    PairDatum ω T β c C₀ κ χ W n fin ϕ Cg → ∀ Cb : ℝ, 0 < Cb → ∃ N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
        PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
          ∑ I ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal
              (‖(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).gP N
                  (tauLong β κ N) t (Z (I 0)) (Z (I 1))‖ *
                (D0Long κ N * AStarLong β κ N *
                  (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Jik Cb N t
                    (Z (I 0)) (Z (I 2))))
              ∂Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
            ENNReal.ofReal (lScale N ^ (-κ) * pLong β κ N)

/-- **Expectation over triples with two kernels** (rev3 L1343-1345): for nonnegative jointly
measurable kernels `F, G` with `∫ F(z, ·) dμ ≤ a` and `∫ G(z, ·) dμ ≤ b` for every `z`,
`∑_{(i,j,k) distinct} E F(z_i, z_j) G(z_i, z_k) ≤ N³ a b` (condition on `z_i`; the two partners are
independent; as `qr_lintegral_tuples_three_le`). -/
theorem clr_lintegral_tuples_three_le₂ {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (F G : α → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hG : Measurable (Function.uncurry G)) (hF0 : ∀ z z', 0 ≤ F z z') {a b : ℝ≥0∞}
    (ha : ∀ z, ∫⁻ w, ENNReal.ofReal (F z w) ∂μ ≤ a)
    (hb : ∀ z, ∫⁻ w, ENNReal.ofReal (G z w) ∂μ ≤ b) :
    ∑ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (F (Z (T 0)) (Z (T 1)) * G (Z (T 0)) (Z (T 2)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤ (N : ℝ≥0∞) ^ 3 * (a * b) := by
  classical
  have hFz : ∀ z, Measurable (F z) := fun z => hF.comp measurable_prodMk_left
  have hGz : ∀ z, Measurable (G z) := fun z => hG.comp measurable_prodMk_left
  have hpt : ∀ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (F (Z (T 0)) (Z (T 1)) * G (Z (T 0)) (Z (T 2)))
      ∂Measure.pi (fun _ : Fin N => μ) ≤ a * b := by
    intro T hT
    have hinj : Function.Injective T := (Finset.mem_filter.1 hT).2
    have h10 : T 1 ≠ T 0 := hinj.ne (by decide)
    have h20 : T 2 ≠ T 0 := hinj.ne (by decide)
    have h12 : T 1 ≠ T 2 := hinj.ne (by decide)
    set g : α → (Fin N → α) → ℝ≥0∞ := fun z Z =>
      ENNReal.ofReal (F z (Z (T 1))) * ENNReal.ofReal (G z (Z (T 2))) with hg
    have hgm : Measurable (Function.uncurry g) := by
      have h1 : Measurable fun q : α × (Fin N → α) => F q.1 (q.2 (T 1)) :=
        hF.comp (measurable_fst.prodMk ((measurable_pi_apply (T 1)).comp measurable_snd))
      have h2 : Measurable fun q : α × (Fin N → α) => G q.1 (q.2 (T 2)) :=
        hG.comp (measurable_fst.prodMk ((measurable_pi_apply (T 2)).comp measurable_snd))
      exact h1.ennreal_ofReal.mul h2.ennreal_ofReal
    have e1 : ∫⁻ Z, ENNReal.ofReal (F (Z (T 0)) (Z (T 1)) * G (Z (T 0)) (Z (T 2)))
        ∂Measure.pi (fun _ : Fin N => μ) = ∫⁻ Z, g (Z (T 0)) Z ∂Measure.pi (fun _ : Fin N => μ) :=
      lintegral_congr fun Z => ENNReal.ofReal_mul (hF0 _ _)
    rw [e1, lintegral_pi_centre μ (T 0) g hgm]
    calc ∫⁻ z, ∫⁻ Z, g z (Function.update Z (T 0) z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
        ≤ ∫⁻ _z, a * b ∂μ := by
          refine lintegral_mono fun z => ?_
          have e : ∀ Z : Fin N → α, g z (Function.update Z (T 0) z) =
              ENNReal.ofReal (F z (Z (T 1))) * ENNReal.ofReal (G z (Z (T 2))) := by
            intro Z
            simp only [hg, Function.update_of_ne h10, Function.update_of_ne h20]
          simp_rw [e]
          have hFm : Measurable fun w : α => ENNReal.ofReal (F z w) := (hFz z).ennreal_ofReal
          have hGm : Measurable fun w : α => ENNReal.ofReal (G z w) := (hGz z).ennreal_ofReal
          have hind := ((ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
            (X := fun _ => fun w : α => (ENNReal.ofReal (F z w), ENNReal.ofReal (G z w)))
            (fun _ => (hFm.prodMk hGm).aemeasurable)).indepFun h12).comp measurable_fst
              measurable_snd
          have hprod := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
            ((hFm.comp (measurable_pi_apply (T 1))).aemeasurable)
            ((hGm.comp (measurable_pi_apply (T 2))).aemeasurable) hind
          refine (le_of_eq hprod).trans ?_
          have e1 := lintegral_pi_eval μ (T 1) _ hFm
          have e2 := lintegral_pi_eval μ (T 2) _ hGm
          refine le_trans (le_of_eq (congrArg₂ (· * ·) e1 e2)) ?_
          exact mul_le_mul' (ha z) (hb z)
      _ = a * b := by simp
  have hcard : (tuples N 3).card ≤ N ^ 3 := by
    unfold tuples
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_univ]
  calc _ ≤ ∑ T ∈ tuples N 3, a * b := Finset.sum_le_sum hpt
    _ = ((tuples N 3).card : ℝ≥0∞) * (a * b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞) ^ 3 * (a * b) := by
        gcongr
        exact_mod_cast hcard

/-- `42 + 3κ - 2γ + κ/4 + (max(0, 9y/10 - 21/10) + 7κ) - 2e ≤ -κ + a`, i.e.
`N L^{3κ} τ² D_0 A_* m² ≤ L^{-κ} p` (rev3 L1343-1345: `42 - 3a_0 - 2e_0 + max(0, 9y/10 - 21/10) ≤ 0`
by `e_0 ≥ 21 - 3a_*/2`, `a_0 ≥ a_*` if `y ≤ 7/3`, and `e_0 ≥ (21 + 3y)/2`, `a_0 ≥ (29y - 21)/10`
if `y ≥ 7/3`). -/
theorem clr_exp_triple {β κ : ℝ} (hκ : 0 ≤ κ) :
    42 + 3 * κ - 2 * gammaExp β κ + κ / 4 + (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ) -
      2 * eExp β κ ≤ -κ + aExp β κ := by
  have hg : gammaExp β κ = aZero β + 9 * κ := rfl
  have ha : aExp β κ = aZero β + 10 * κ := rfl
  have he : eExp β κ = eZero β + 12 * κ := rfl
  have h2 : aStar β ≤ aZero β := le_max_left _ _
  have h3 : (29 * yExp β - 21) / 10 ≤ aZero β := le_max_right _ _
  have h4 : 21 - 3 * aStar β / 2 ≤ eZero β := le_max_left _ _
  have h5 : (21 + 3 * yExp β) / 2 ≤ eZero β := le_max_right _ _
  rw [hg, ha, he]
  rcases le_total (9 * yExp β / 10 - 21 / 10) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith

/-- **Numerics of the residual triple** (rev3 L1343-1345): `N L^{3κ} τ² D_0 A_* m² ≤ L^{-κ} p`
(`clr_exp_triple`, logarithms base `L`). -/
theorem clr_triple_numerics {β κ : ℝ} (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * (lScale N ^ κ * lScale N ^ κ * lScale N ^ κ) * (tauLong β κ N * tauLong β κ N) *
      (D0Long κ N * AStarLong β κ N) * mLong β κ N ^ 2 ≤ lScale N ^ (-κ) * pLong β κ N := by
  obtain ⟨hx, hx1, hlN, -, -, -, hlp, hlτ, hlm, -, hlA⟩ := largecost_logs β κ hN
  set ℓ := Real.log (lScale N) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hx1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hτp : 0 < tauLong β κ N := Real.rpow_pos_of_pos hx _
  have hAp : 0 < AStarLong β κ N := Real.rpow_pos_of_pos hx _
  have hDp : 0 < D0Long κ N := Real.rpow_pos_of_pos hx _
  have hmp : 0 < mLong β κ N := Real.rpow_pos_of_pos hx _
  have hpp : 0 < pLong β κ N := Real.rpow_pos_of_pos hx _
  have hσp : 0 < lScale N ^ κ := Real.rpow_pos_of_pos hx _
  have hcp : 0 < lScale N ^ (-κ) := Real.rpow_pos_of_pos hx _
  have hlD : Real.log (D0Long κ N) = κ / 4 * ℓ := by unfold D0Long; rw [Real.log_rpow hx]
  have hlσ : Real.log (lScale N ^ κ) = κ * ℓ := Real.log_rpow hx _
  have hlc : Real.log (lScale N ^ (-κ)) = -κ * ℓ := Real.log_rpow hx _
  refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, hlσ, hlD, hlN, hlτ, hlA, hlc,
    hlm, hlp, Nat.cast_ofNat]
  have h1 := mul_le_mul_of_nonneg_right (clr_exp_triple (β := β) hκ) hℓ0
  nlinarith

/-- **The expectation of the residual triple kernel** (rev3 L1343-1345; B.4.12).
Informal proof: for distinct `i, j, k` the three points are independent; integrating `z_k`, then
`z_j` (Tonelli, as `qr_lintegral_tuples_three_le` with two kernels),
`E |g^τ(z_1, z_2)| J(z_1, z_3) ≤ ‖g^τ‖_{row,1} ‖J‖_{row,1}`, so the sum is
`≤ D_0 A_* N³ ‖g^τ‖_{row,1} ‖J‖_{row,1} ≼ D_0 A_* N τ² m²` (`eq:rowg`, `rowg_bound`:
`N ‖g^τ‖_{row,1} ≼ τ²`; `eq:bj`: `N ‖J‖_{row,1} ≼ m²`).  Exponents: `log_L (D_0 A_* N τ² m²/p) =
42 - 3a_0 - 2e_0 + max(0, 9y/10 - 21/10) - 44.75 κ ≤ -44.75 κ` (`e_0 ≥ 21 - 3a_*/2`, `a_0 ≥ a_*` for
`y ≤ 7/3`; `e_0 ≥ (21 + 3y)/2`, `a_0 ≥ (29y - 21)/10` for `y > 7/3`), so with `σ = κ` the bound is
`≤ L^{-κ} p` for `N ≥ N₀`.
Lean proof: `clr_lintegral_tuples_three_le₂` with the row bounds `rowg_rows` (`l = τ`, `σ = κ`;
`|g^τ| ≤ |P^τ| + τ|B^τ| + |g^τ|`) and `bjR_row_one` (`a = 4`, `σ = κ`; `J ≤ B + J`), the constants
absorbed by `|C| ≤ L^κ` (`eventually_le_lScale_rpow`) and `clr_triple_numerics`. -/
theorem clr_res_triple_expectation : CLResTripleExpStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨K, -, hset⟩ := bjR_setting ω T β c κ W n fin ϕ Cg hLD χ
  obtain ⟨Cr, Nr, Hr⟩ := rowg_rows ω T β c C₀ κ χ W n fin ϕ Cg hD κ hκ
  obtain ⟨Cj, Nj, Hj⟩ := bjR_row_one 4 (by norm_num) ω T β c κ W n fin ϕ Cg hLD χ hD.profile
    Cb hCb κ hκ
  obtain ⟨Nc, hNc⟩ := eventually_le_lScale_rpow (|Cr| * |Cj|) hκ
  refine ⟨max (max (max Nr Nj) Nc) 3, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNr, hNj⟩, hNc'⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hprob, -, -⟩ := hset f φ hLS N hS.two_le t ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set L := lScale N with hL
  set τ := tauLong β κ N with hτ
  set m := mLong β κ N with hm
  set a0 : ℝ := D0Long κ N * AStarLong β κ N with ha0
  have hL0 : 0 < L := lScale_pos' hN1
  have hτ0 : 0 ≤ τ := (clr_tau_mem hD hS.two_le).1
  have hm0 : 0 < m := mLong_pos' β κ hN1
  have hε0 : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have ha00 : 0 ≤ a0 := mul_nonneg (Real.rpow_pos_of_pos hL0 _).le (Real.rpow_pos_of_pos hL0 _).le
  have hLκ : 0 < L ^ κ := Real.rpow_pos_of_pos hL0 κ
  have hJ0 : ∀ z z', 0 ≤ e.Jik Cb N t z z' := fun z z' =>
    AvgCtx.jPair_nonneg _ hCb.le hε0.le N hm0.le t z z'
  have hB0 : ∀ z z', 0 ≤ e.Bik Cb N t z z' := fun z z' =>
    AvgCtx.bPair_nonneg _ hCb.le hε0.le N hm0.le t z z'
  -- the row bound of `|g^τ|`
  set H : Phase → Phase → ℝ := fun z z' =>
    |e.primP N τ t z z'| + τ * |e.primB N τ t z z'| + ‖e.gP N τ t z z'‖ with hH
  have hrow : ENNReal.ofReal (N : ℝ) * rowNormQ 1 μ H ≤
      ENNReal.ofReal (Cr * L ^ κ * (τ * τ)) := (Hr f φ N Kε ob hS hNr t ht τ (Or.inr rfl)).1
  have hFa : ∀ z, ∫⁻ w, ENNReal.ofReal ‖e.gP N τ t z w‖ ∂μ ≤ rowNormQ 1 μ H := by
    intro z
    calc ∫⁻ w, ENNReal.ofReal ‖e.gP N τ t z w‖ ∂μ ≤ ∫⁻ w, ‖H z w‖ₑ ∂μ := by
          refine lintegral_mono fun w => ?_
          have h1 : 0 ≤ |e.primP N τ t z w| + τ * |e.primB N τ t z w| := by positivity
          have h0 : 0 ≤ H z w := by
            show 0 ≤ |e.primP N τ t z w| + τ * |e.primB N τ t z w| + ‖e.gP N τ t z w‖
            positivity
          rw [Real.eNorm_of_nonneg h0]
          refine ENNReal.ofReal_le_ofReal ?_
          show ‖e.gP N τ t z w‖ ≤ |e.primP N τ t z w| + τ * |e.primB N τ t z w| + ‖e.gP N τ t z w‖
          linarith
      _ ≤ eLpNorm (fun w => H z w) 1 μ := by
          by_cases hmeas : AEStronglyMeasurable (fun w => H z w) μ
          · exact (eLpNorm_one_eq_lintegral_eNorm hmeas).ge
          · rw [eLpNorm_of_not_aestronglyMeasurable hmeas]
            exact le_top
      _ ≤ ⨆ z, eLpNorm (fun w => H z w) 1 μ := le_iSup (fun z => eLpNorm (fun w => H z w) 1 μ) z
      _ ≤ rowNormQ 1 μ H := le_max_left _ _
  have hNa : (N : ℝ≥0∞) * rowNormQ 1 μ H ≤ ENNReal.ofReal (|Cr| * L ^ κ * (τ * τ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact hrow.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLκ.le) (mul_nonneg hτ0 hτ0)))
  -- the row bound of `D_0 A_* J`
  have hGb : ∀ z, (N : ℝ≥0∞) * ∫⁻ w, ENNReal.ofReal (a0 * e.Jik Cb N t z w) ∂μ ≤
      ENNReal.ofReal a0 * ENNReal.ofReal (|Cj| * L ^ κ * m ^ 2) := by
    intro z
    have h1 : (N : ℝ≥0∞) * ∫⁻ w, ‖e.Bik Cb N t z w + e.Jik Cb N t z w‖ₑ ∂μ ≤
        ENNReal.ofReal (Cj * L ^ κ * m ^ 2) := Hj f φ hLS N hNj t ht z
    have e2 : ∫⁻ w, ENNReal.ofReal (a0 * e.Jik Cb N t z w) ∂μ =
        ENNReal.ofReal a0 * ∫⁻ w, ENNReal.ofReal (e.Jik Cb N t z w) ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun w => ENNReal.ofReal_mul ha00
    have h3 : ∫⁻ w, ENNReal.ofReal (e.Jik Cb N t z w) ∂μ ≤
        ∫⁻ w, ‖e.Bik Cb N t z w + e.Jik Cb N t z w‖ₑ ∂μ := by
      refine lintegral_mono fun w => ?_
      rw [Real.eNorm_of_nonneg (add_nonneg (hB0 z w) (hJ0 z w))]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (hB0 z w))
    rw [e2, mul_left_comm]
    gcongr
    refine (mul_le_mul' le_rfl h3).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLκ.le)
      (sq_nonneg _)
  set b : ℝ≥0∞ := ⨆ z, ∫⁻ w, ENNReal.ofReal (a0 * e.Jik Cb N t z w) ∂μ with hb
  have hNb : (N : ℝ≥0∞) * b ≤ ENNReal.ofReal a0 * ENNReal.ofReal (|Cj| * L ^ κ * m ^ 2) := by
    rw [hb, ENNReal.mul_iSup]
    exact iSup_le hGb
  have hFm : Measurable (Function.uncurry fun z z' : Phase => ‖e.gP N τ t z z'‖) :=
    (clr_gP_measurable hD hS ht).norm
  have hGm : Measurable (Function.uncurry fun z z' : Phase => a0 * e.Jik Cb N t z z') :=
    (clr_Jik_measurable hS Cb t).const_mul a0
  have hmain := clr_lintegral_tuples_three_le₂ (N := N) μ (fun z z' => ‖e.gP N τ t z z'‖)
    (fun z z' => a0 * e.Jik Cb N t z z') hFm hGm (fun _ _ => norm_nonneg _) hFa
    (fun z => le_iSup (fun z => ∫⁻ w, ENNReal.ofReal (a0 * e.Jik Cb N t z w) ∂μ) z)
  refine hmain.trans ?_
  have hreal : (N : ℝ) * ((|Cr| * L ^ κ * (τ * τ)) * (a0 * (|Cj| * L ^ κ * m ^ 2))) ≤
      L ^ (-κ) * pLong β κ N := by
    calc (N : ℝ) * ((|Cr| * L ^ κ * (τ * τ)) * (a0 * (|Cj| * L ^ κ * m ^ 2)))
        = (|Cr| * |Cj|) * ((N : ℝ) * L ^ κ * L ^ κ * (τ * τ) * a0 * m ^ 2) := by ring
      _ ≤ L ^ κ * ((N : ℝ) * L ^ κ * L ^ κ * (τ * τ) * a0 * m ^ 2) :=
          mul_le_mul_of_nonneg_right (hNc N hNc') (by positivity)
      _ = (N : ℝ) * (L ^ κ * L ^ κ * L ^ κ) * (τ * τ) * a0 * m ^ 2 := by ring
      _ ≤ L ^ (-κ) * pLong β κ N := clr_triple_numerics hκ.le hN1
  calc (N : ℝ≥0∞) ^ 3 * (rowNormQ 1 μ H * b)
      = (N : ℝ≥0∞) * (((N : ℝ≥0∞) * rowNormQ 1 μ H) * ((N : ℝ≥0∞) * b)) := by ring
    _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal (|Cr| * L ^ κ * (τ * τ)) *
        (ENNReal.ofReal a0 * ENNReal.ofReal (|Cj| * L ^ κ * m ^ 2))) := by gcongr
    _ = ENNReal.ofReal ((N : ℝ) * ((|Cr| * L ^ κ * (τ * τ)) * (a0 * (|Cj| * L ^ κ * m ^ 2)))) := by
        have hX : 0 ≤ |Cr| * L ^ κ * (τ * τ) := by positivity
        rw [← ENNReal.ofReal_mul ha00, ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (L ^ (-κ) * pLong β κ N) := ENNReal.ofReal_le_ofReal hreal

/-- The incident sums of the residual triple kernel, in tuple form (all ordered triples of
distinct labels containing `a`). -/
def CLResTripleIncStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∀ a : Fin N, ∑ I ∈ (tuples N 3).filter (fun I => ∃ b, I b = a),
      e.weight N t Zn (I 0) * e.weight N t Zn (I 1) * e.weight N t Zn (I 2) *
        (‖e.gP N (tauLong e.β e.κ N) t (Zn (I 0)) (Zn (I 1))‖ *
          (D0Long e.κ N * AStarLong e.β e.κ N * e.Jik Cb N t (Zn (I 0)) (Zn (I 2)))) ≤
      CA * lScale N ^ (-c₁)

/-- Deterministic incident bound for the triple kernel `w_a w_b w_c F_{ab} D_{ac}`: if the
row-and-column sums of `F ≥ 0` and the row sums of the symmetric `D ≥ 0` at labels with `w > 0` are
`≤ R`, `≤ Q`, the sum over the ordered triples of distinct labels containing `i` is `≤ 3 R Q`
(`i` in the first, second or third place; sum the free partner first; `0 ≤ w ≤ 1`). -/
theorem clr_incident_triple_generic {N : ℕ} (w : Fin N → ℝ) (F D : Fin N → Fin N → ℝ)
    {R Q : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hF0 : ∀ a b, 0 ≤ F a b)
    (hD0 : ∀ a b, 0 ≤ D a b) (hDs : ∀ a b, D a b = D b a) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hrow : ∀ a, 0 < w a → ∑ b ∈ Finset.univ.erase a, (F a b + F b a) ≤ R)
    (hDrow : ∀ a, 0 < w a → ∑ b ∈ Finset.univ.erase a, D a b ≤ Q) (i : Fin N) :
    ∑ T ∈ (tuples N 3).filter (fun I => ∃ b, I b = i),
      w (T 0) * w (T 1) * w (T 2) * (F (T 0) (T 1) * D (T 0) (T 2)) ≤ 3 * (R * Q) := by
  classical
  set f : Fin N → Fin N → ℝ := fun a b => if a = b then 0 else F a b with hf
  set d : Fin N → Fin N → ℝ := fun a b => if a = b then 0 else D a b with hd
  have hf0 : ∀ a b, 0 ≤ f a b := fun a b => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · exact hF0 a b
  have hd0 : ∀ a b, 0 ≤ d a b := fun a b => by
    simp only [hd]; split_ifs
    · exact le_rfl
    · exact hD0 a b
  have hsplit : ∀ (g : Fin N → ℝ) (a : Fin N), g a = 0 →
      ∑ b, g b = ∑ b ∈ Finset.univ.erase a, g b := fun g a h => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h, zero_add]
  have hfrow : ∀ a, 0 < w a → ∑ b, f a b ≤ R := by
    intro a hpos
    rw [hsplit (f a) a (by simp [hf])]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_) (hrow a hpos)
    have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    simp only [hf, hba, ↓reduceIte]
    linarith [hF0 b a]
  have hfcol : ∀ a, 0 < w a → ∑ b, f b a ≤ R := by
    intro a hpos
    rw [hsplit (fun b => f b a) a (by simp [hf])]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_) (hrow a hpos)
    have hba : b ≠ a := Finset.ne_of_mem_erase hb
    simp only [hf, hba, ↓reduceIte]
    linarith [hF0 a b]
  have hdrow : ∀ a, 0 < w a → ∑ b, d a b ≤ Q := by
    intro a hpos
    rw [hsplit (d a) a (by simp [hd])]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_)) (hDrow a hpos)
    have hba : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    simp only [hd, hba, ↓reduceIte]
  have hds : ∀ a b, d a b = d b a := fun a b => by
    simp only [hd]
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h, hDs a b]
  have hww : ∀ a b c, w a * w b * w c ≤ 1 := fun a b c =>
    (mul_le_mul ((mul_le_mul (hw1 a) (hw1 b) (hw0 b) zero_le_one).trans (one_mul 1).le) (hw1 c)
      (hw0 c) zero_le_one).trans (one_mul 1).le
  set κ3 : Fin N → Fin N → Fin N → ℝ := fun a b c => w a * w b * w c * (f a b * d a c) with hκ3
  have hκ0 : ∀ a b c, 0 ≤ κ3 a b c := fun a b c =>
    mul_nonneg (mul_nonneg (mul_nonneg (hw0 a) (hw0 b)) (hw0 c)) (mul_nonneg (hf0 a b) (hd0 a c))
  have hκle : ∀ a b c, κ3 a b c ≤ f a b * d a c := fun a b c =>
    mul_le_of_le_one_left (mul_nonneg (hf0 a b) (hd0 a c)) (hww a b c)
  have hκw : ∀ a b c, w a = 0 ∨ w b = 0 ∨ w c = 0 → κ3 a b c = 0 := by
    intro a b c h
    simp only [hκ3]
    rcases h with h | h | h <;> rw [h] <;> ring
  -- the tuple form
  rw [Finset.sum_filter]
  have e0 : ∀ T ∈ tuples N 3, (if ∃ b, T b = i then
      w (T 0) * w (T 1) * w (T 2) * (F (T 0) (T 1) * D (T 0) (T 2)) else 0) =
      (fun a b c => if a = i ∨ b = i ∨ c = i then κ3 a b c else 0) (T 0) (T 1) (T 2) := by
    intro T hT
    have hinj : Function.Injective T := (Finset.mem_filter.1 hT).2
    have h01 : T 0 ≠ T 1 := hinj.ne (by decide)
    have h02 : T 0 ≠ T 2 := hinj.ne (by decide)
    simp only [exists_fin_three_iff, hκ3, hf, hd, h01, h02, ↓reduceIte]
  rw [Finset.sum_congr rfl e0,
    sum_tuples_three (fun a b c => if a = i ∨ b = i ∨ c = i then κ3 a b c else 0)]
  have hg : ∀ a b c, 0 ≤ (if a = i ∨ b = i ∨ c = i then κ3 a b c else 0) := by
    intro a b c
    split_ifs
    · exact hκ0 a b c
    · exact le_rfl
  have hpt : ∀ a b c, (if a = i ∨ b = i ∨ c = i then κ3 a b c else 0) ≤
      (if a = i then κ3 a b c else 0) + (if b = i then κ3 a b c else 0) +
        (if c = i then κ3 a b c else 0) := by
    intro a b c
    have := hκ0 a b c
    split_ifs <;> first | linarith | (exfalso; tauto)
  have e1 : ∑ a, ∑ b, ∑ c, (if a = i then κ3 a b c else 0) = ∑ b, ∑ c, κ3 i b c := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have e2 : ∑ a, ∑ b, ∑ c, (if b = i then κ3 a b c else 0) = ∑ a, ∑ c, κ3 a i c := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have e3 : ∑ a, ∑ b, ∑ c, (if c = i then κ3 a b c else 0) = ∑ a, ∑ b, κ3 a b i := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i (fun c _ hc => by simp [hc])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  -- the three positions
  have b1 : ∑ b, ∑ c, κ3 i b c ≤ R * Q := by
    rcases (hw0 i).eq_or_lt with h0 | hpos
    · rw [Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
        hκw i b c (Or.inl h0.symm)]
      exact mul_nonneg hR hQ
    · calc ∑ b, ∑ c, κ3 i b c ≤ ∑ b, ∑ c, f i b * d i c :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hκle i b c
        _ = (∑ b, f i b) * ∑ c, d i c := by rw [Finset.sum_mul_sum]
        _ ≤ R * Q := mul_le_mul (hfrow i hpos) (hdrow i hpos)
            (Finset.sum_nonneg fun c _ => hd0 i c) hR
  have b2 : ∑ a, ∑ c, κ3 a i c ≤ R * Q := by
    rcases (hw0 i).eq_or_lt with h0 | hpos
    · rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ =>
        hκw a i c (Or.inr (Or.inl h0.symm))]
      exact mul_nonneg hR hQ
    · have ha : ∀ a, ∑ c, κ3 a i c ≤ f a i * Q := by
        intro a
        rcases (hw0 a).eq_or_lt with ha0 | hapos
        · rw [Finset.sum_eq_zero fun c _ => hκw a i c (Or.inl ha0.symm)]
          exact mul_nonneg (hf0 a i) hQ
        · calc ∑ c, κ3 a i c ≤ ∑ c, f a i * d a c := Finset.sum_le_sum fun c _ => hκle a i c
            _ = f a i * ∑ c, d a c := by rw [Finset.mul_sum]
            _ ≤ f a i * Q := mul_le_mul_of_nonneg_left (hdrow a hapos) (hf0 a i)
      calc ∑ a, ∑ c, κ3 a i c ≤ ∑ a, f a i * Q := Finset.sum_le_sum fun a _ => ha a
        _ = (∑ a, f a i) * Q := by rw [Finset.sum_mul]
        _ ≤ R * Q := mul_le_mul_of_nonneg_right (hfcol i hpos) hQ
  have b3 : ∑ a, ∑ b, κ3 a b i ≤ R * Q := by
    rcases (hw0 i).eq_or_lt with h0 | hpos
    · rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        hκw a b i (Or.inr (Or.inr h0.symm))]
      exact mul_nonneg hR hQ
    · have ha : ∀ a, ∑ b, κ3 a b i ≤ R * d a i := by
        intro a
        rcases (hw0 a).eq_or_lt with ha0 | hapos
        · rw [Finset.sum_eq_zero fun b _ => hκw a b i (Or.inl ha0.symm)]
          exact mul_nonneg hR (hd0 a i)
        · calc ∑ b, κ3 a b i ≤ ∑ b, f a b * d a i := Finset.sum_le_sum fun b _ => hκle a b i
            _ = (∑ b, f a b) * d a i := by rw [Finset.sum_mul]
            _ ≤ R * d a i := mul_le_mul_of_nonneg_right (hfrow a hapos) (hd0 a i)
      calc ∑ a, ∑ b, κ3 a b i ≤ ∑ a, R * d a i := Finset.sum_le_sum fun a _ => ha a
        _ = R * ∑ a, d i a := by rw [← Finset.mul_sum]; simp only [hds _ i]
        _ ≤ R * Q := mul_le_mul_of_nonneg_left (hdrow i hpos) hR
  calc ∑ a, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
        (if a = i ∨ b = i ∨ c = i then κ3 a b c else 0)
      ≤ ∑ a, ∑ b, ∑ c, (if a = i ∨ b = i ∨ c = i then κ3 a b c else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        calc _ ≤ ∑ b ∈ Finset.univ.erase a, ∑ c,
              (if a = i ∨ b = i ∨ c = i then κ3 a b c else 0) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset_of_nonneg
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun c _ _ => hg a b c)
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun b _ _ => Finset.sum_nonneg fun c _ => hg a b c)
    _ ≤ ∑ a, ∑ b, ∑ c, ((if a = i then κ3 a b c else 0) + (if b = i then κ3 a b c else 0) +
        (if c = i then κ3 a b c else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          hpt a b c
    _ = ∑ b, ∑ c, κ3 i b c + ∑ a, ∑ c, κ3 a i c + ∑ a, ∑ b, κ3 a b i := by
        simp only [Finset.sum_add_distrib, e1, e2, e3]
    _ ≤ R * Q + R * Q + R * Q := add_le_add (add_le_add b1 b2) b3
    _ = 3 * (R * Q) := by ring

/-- **The incident sums of the residual triple kernel** (rev3 L1343-1345, L1360-1361;
B.4.12).  Informal proof: as `clr_res_pair_incident` (`active_and_omission_long` at `σ₀ = κ/16`,
a maximal row-good set): a triple containing `a` has `a` as `i`, `j` or `k`; with
`R = C_A L^{σ₀} D_0 τ M` (row and column sums of `|g^τ|` at labels with `w > 0`) and
`J_b = C_A L^{σ₀} D_0 A_* m²/ε` (row sums of `J`, `J` symmetric) each of the three partial sums is
`≤ D_0 A_* R J_b` (sum the free partner first), so the incident sum is
`≤ 3 D_0 A_* R J_b ≤ 3 C_A² L^{-κ/8}` by `cl_res_numerics` (`A_* ≤ M_1`).
Lean proof: the deterministic bound `clr_incident_triple_generic` with the inputs of
`clr_res_pair_incident`. -/
theorem clr_res_triple_incident : CLResTripleIncStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cA, -, HA⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hσ₀ : (0 : ℝ) < κ / 16 := by positivity
  refine ⟨κ / 8, by positivity, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨_, HA⟩ := HA Cb hCb (κ / 16) hσ₀
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAa, Na, HA⟩ := HA A hA C₁ C₂ hC₁
  refine ⟨3 * (|CAa| * |CAa|), max Na 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hNa, hN1⟩ := hN
  refine le_trans (measure_mono ?_) (HA f φ N Kε ob hS hNa t ht)
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  refine ⟨hO, fun hAct => hZ fun i => ?_⟩
  obtain ⟨𝒢, h𝒢⟩ := clr_exists_maximalRowGood e hN1 t Z (κ / 16)
  obtain ⟨-, -, hrowA, -⟩ := hAct 𝒢 h𝒢
  -- scales
  set L := lScale N with hLd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm : 0 < mLong β κ N := mLong_pos' β κ hN1
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hLσ : 0 ≤ L ^ (κ / 16) := Real.rpow_nonneg hL0.le _
  have hD0 : 0 ≤ D0Long κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong β N := by unfold MLong cutoffScale; positivity
  have hτ : 0 ≤ tauLong β κ N := Real.rpow_nonneg hL0.le _
  have hAs : 0 ≤ AStarLong β κ N := Real.rpow_nonneg hL0.le _
  have hM1 : 0 ≤ M1Long β N := Real.rpow_nonneg hL0.le _
  obtain ⟨hAM, -, -, -⟩ := cl_res_scales hβ hD.κ_mem hN1
  have hJ0 : ∀ z z', 0 ≤ e.Jik Cb N t z z' := fun z z' =>
    AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'
  set Jb : ℝ := |CAa| * L ^ (κ / 16) *
    (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) with hJbd
  set Q : ℝ := D0Long κ N * AStarLong β κ N * Jb with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hJQ : ∀ a b, a ≠ b → 0 < e.weight N t Z a →
      D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z a) (Z b) ≤ Q := by
    intro a b hab hpos
    have h1 : e.Jik Cb N t (Z a) (Z b) ≤ ∑ k ∈ Finset.univ.erase a, e.Jik Cb N t (Z a) (Z k) :=
      Finset.single_le_sum (f := fun k => e.Jik Cb N t (Z a) (Z k)) (fun k _ => hJ0 _ _)
        (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩)
    have h2 : e.Ji Cb N t Z a ≤ _ := (hrowA a hpos).2.2.2
    have h3 : ∑ k ∈ Finset.univ.erase a, e.Jik Cb N t (Z a) (Z k) ≤ Jb :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ)
        (by positivity))
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
  set R : ℝ := |CAa| * L ^ (κ / 16) * (D0Long κ N * tauLong β κ N * MLong β N) with hRd
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, 0 ≤ e.weight N t Z i ∧ e.weight N t Z i ≤ 1 := fun i =>
    hD.profile.mem_Icc_fixedCore _
  have hDrow : ∀ a, 0 < e.weight N t Z a → ∑ b ∈ Finset.univ.erase a,
      D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z a) (Z b) ≤ Q := by
    intro a hpos
    rw [← Finset.mul_sum]
    have h2 : e.Ji Cb N t Z a ≤ _ := (hrowA a hpos).2.2.2
    have h3 : ∑ k ∈ Finset.univ.erase a, e.Jik Cb N t (Z a) (Z k) ≤ Jb :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ)
        (by positivity))
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hgen := clr_incident_triple_generic (fun a => e.weight N t Z a)
    (fun a b => ‖e.gP N (tauLong β κ N) t (Z a) (Z b)‖)
    (fun a b => D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z a) (Z b))
    (fun a => (hw a).1) (fun a => (hw a).2) (fun _ _ => norm_nonneg _)
    (fun _ _ => mul_nonneg (by positivity) (hJ0 _ _))
    (fun a b => by
      show D0Long κ N * AStarLong β κ N * e.sctx.jPair Cb (cutoffScale β N) N (mLong β κ N) t
        (Z a) (Z b) = D0Long κ N * AStarLong β κ N * e.sctx.jPair Cb (cutoffScale β N) N
          (mLong β κ N) t (Z b) (Z a)
      rw [AvgCtx.jPair_symm])
    hR0 hQ0
    (fun a hpos => ((hrowA a hpos).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) (by positivity)))
    hDrow i
  refine hgen.trans ?_
  suffices hRQ : R * Q ≤ |CAa| * |CAa| * L ^ (-(κ / 8)) by linarith
  -- numerics
  have hσ8 : κ / 16 ≤ κ / 8 := by linarith
  have hnum := cl_res_numerics hβ hκ hN1 hσ8
  have hLσ1 : 1 ≤ L ^ (κ / 16) := Real.one_le_rpow hL1 hσ₀.le
  set X : ℝ := (D0Long κ N * tauLong β κ N * MLong β N) *
    (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) *
    (D0Long κ N * M1Long β N) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : R * Q ≤ |CAa| * |CAa| * (L ^ (κ / 16) * L ^ (κ / 16) * X) := by
    have : R * Q = |CAa| * |CAa| * (L ^ (κ / 16) * L ^ (κ / 16) *
        ((D0Long κ N * tauLong β κ N * MLong β N) *
          (D0Long κ N * AStarLong β κ N * mLong β κ N ^ 2 / cutoffScale β N) *
          (D0Long κ N * AStarLong β κ N))) := by
      rw [hRd, hQd, hJbd]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAM hD0) (by positivity)
  refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc L ^ (κ / 16) * L ^ (κ / 16) * X ≤
      L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * X := by
        have h1 : L ^ (κ / 16) * L ^ (κ / 16) ≤ L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        have h2 : L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) ≤
            L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) * L ^ (κ / 16) :=
          le_mul_of_one_le_right (by positivity) hLσ1
        exact mul_le_mul_of_nonneg_right (h1.trans h2) hX0
    _ ≤ L ^ (-(κ / 8)) := hnum

/-- rev3 L1343-1345, L1360-1361 (B.4.12): Lemma `disjoint`, `r = 3` (`clr_triple_disjoint` at
`c₁ = κ`, `c₂ = c_I/2`) with the expectation bound `clr_res_triple_expectation` and the incident
bound `clr_res_triple_incident` (joined by `each_paramExc_union`, as `clr_repeated_of_parts`). -/
theorem cl_res_triple : CLResTripleStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem.1
  obtain ⟨cI, hcI, HI⟩ := clr_res_triple_incident ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₃, hc₃, HD⟩ := clr_triple_disjoint hβ hκ (c₁ := κ) (c₂ := cI / 2) hκ (by linarith)
  refine ⟨c₃, hc₃, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨Ne, HE⟩ := clr_res_triple_expectation ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  obtain ⟨_, HI⟩ := HI Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAi, Ni, HI⟩ := HI (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨Nd, HD⟩ := HD (A + 1) (by linarith)
  obtain ⟨N1, h1⟩ := eventually_le_lScale_rpow (|CAi|) (half_pos hcI)
  refine ⟨1, max (max Ni Nd) (max Ne (max N1 2)), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNi, hNd⟩, hNe, hN1', hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have := referenceDensity_isProbability hLD hLS hS.two_le ht
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set L := lScale N with hLd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hm : 0 < mLong β κ N := mLong_pos' β κ hN1
  have hDA : 0 ≤ D0Long κ N * AStarLong β κ N :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
  have hDis := HD N hNd (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
    (fun z z' => ‖e.gP N (tauLong β κ N) t z z'‖)
    (fun z z' => D0Long κ N * AStarLong β κ N * e.Jik Cb N t z z')
    (clr_gP_measurable hD hS ht).norm ((clr_Jik_measurable hS Cb t).const_mul _)
    (fun _ _ => norm_nonneg _)
    (fun z z' => mul_nonneg hDA (AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'))
    (fun i Z => e.weight N t Z i)
    (fun i => clr_weight_measurable _ hS.two_le hS.sol hS.char
      hD.profile.contDiff.continuous t i)
    (fun i Z => hD.profile.mem_Icc_fixedCore _) (HE f φ N Kε ob hS hNe t ht)
  unfold ParamExceptionalAt at hDis
  refine each_paramExc_union hβ hκ hN1 ?_ hDis (HI f φ N Kε ob hS hNi t ht)
  rintro Z ⟨hO, hZ⟩
  by_cases hI : ∀ a : Fin N, ∑ I ∈ (tuples N 3).filter (fun I => ∃ b, I b = a),
      e.weight N t Z (I 0) * e.weight N t Z (I 1) * e.weight N t Z (I 2) *
        (‖e.gP N (tauLong β κ N) t (Z (I 0)) (Z (I 1))‖ *
          (D0Long κ N * AStarLong β κ N * e.Jik Cb N t (Z (I 0)) (Z (I 2)))) ≤ CAi * L ^ (-cI)
  · refine Or.inl ⟨?_, fun a => (hI a).trans ?_⟩
    · have := not_le.1 hZ
      rw [one_mul] at this
      exact this.le
    · have e2 : L ^ (cI / 2) * L ^ (-cI) = L ^ (-(cI / 2)) := by
        rw [← Real.rpow_add hL0]
        ring_nf
      rw [← e2]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h1 N hN1'))
        (Real.rpow_nonneg hL0.le _)
  · exact Or.inr ⟨hO, hI⟩

/-! ### The residual: the deterministic restriction to `𝒢` -/

/-- Pairs of distinct labels of `𝒢` are among all pairs of distinct labels (`w = 1` on `𝒢`,
nonnegative terms). -/
theorem clr_sum_pair_G_le {N : ℕ} (G : Finset (Fin N)) (w : Fin N → ℝ) (F : Fin N → Fin N → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hwG : ∀ i ∈ G, w i = 1) (hF0 : ∀ a b, 0 ≤ F a b) :
    ∑ i ∈ G, ∑ j ∈ G.erase i, F i j ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * F i j := by
  have hnn : ∀ i j, 0 ≤ w i * w j * F i j := fun i j =>
    mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (hF0 i j)
  calc ∑ i ∈ G, ∑ j ∈ G.erase i, F i j = ∑ i ∈ G, ∑ j ∈ G.erase i, w i * w j * F i j :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
          rw [hwG i hi, hwG j (Finset.mem_of_mem_erase hj), one_mul, one_mul]
    _ ≤ ∑ i ∈ G, ∑ j ∈ Finset.univ.erase i, w i * w j * F i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j _ _ => hnn i j
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * F i j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => hnn i j

/-- Triples of distinct labels of `𝒢` are among all triples of distinct labels. -/
theorem clr_sum_triple_G_le {N : ℕ} (G : Finset (Fin N)) (w : Fin N → ℝ)
    (F : Fin N → Fin N → Fin N → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hwG : ∀ i ∈ G, w i = 1)
    (hF0 : ∀ a b c, 0 ≤ F a b c) :
    ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (G.erase i).erase j, F i j k ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        w i * w j * w k * F i j k := by
  have hnn : ∀ i j k, 0 ≤ w i * w j * w k * F i j k := fun i j k =>
    mul_nonneg (mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (hw0 k)) (hF0 i j k)
  calc ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (G.erase i).erase j, F i j k =
      ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (G.erase i).erase j, w i * w j * w k * F i j k :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
          Finset.sum_congr rfl fun k hk => by
            rw [hwG i hi, hwG j (Finset.mem_of_mem_erase hj),
              hwG k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))]
            ring
    _ ≤ ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          w i * w j * w k * F i j k :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _
            (Finset.erase_subset_erase _ (Finset.subset_univ _))) fun k _ _ => hnn i j k
    _ ≤ ∑ i ∈ G, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          w i * w j * w k * F i j k :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun j _ _ =>
            Finset.sum_nonneg fun k _ => hnn i j k
    _ ≤ _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hnn i j k

/-- For `i ∈ 𝒢`, the labels `≠ i` split into those of `𝒢` and those outside `𝒢`. -/
theorem clr_sum_erase_split {N : ℕ} (G : Finset (Fin N)) {i : Fin N} (hi : i ∈ G)
    (F : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, F j = ∑ j ∈ G.erase i, F j + ∑ j ∈ Gᶜ, F j := by
  classical
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_compl]
    constructor
    · intro hj
      by_cases hjG : j ∈ G
      · exact Or.inl ⟨hj, hjG⟩
      · exact Or.inr hjG
    · rintro (⟨hj, _⟩ | hj)
      · exact hj
      · rintro rfl
        exact hj hi
  · rw [Finset.disjoint_left]
    intro j hj hj'
    exact (Finset.mem_compl.1 hj') (Finset.mem_of_mem_erase hj)

/-- **The deterministic restriction of the residual sum to `𝒢`** (rev3 L1336-1345; B.4.12).
For weights `0 ≤ w ≤ 1` equal to one on `𝒢` and nonnegative `g, J, q`: with the row bounds `R`
(of `g` in both orientations), `J_b` (of `J`), `q ≤ q_b` at labels with `w > 0`, `q ≤ Q_m`
everywhere, and the column bound `J_c` of `J` over `𝒢` towards omitted labels,
`∑_{i≠j} w_i w_j g_{ij} ∑_{k≠i} J_{ik}(q_i + q_k) ≤ |𝒢ᶜ| (2 R J_b (q_b + Q_m) + R (q_b + Q_m) J_c)
+ 2 q_b (∑_{i≠j} w_i w_j g_{ij} J_{ij} + ∑_{i,j,k distinct} w_i w_j w_k g_{ij} J_{ik})`: an
omitted `i` (resp. `j`) costs `R J_b (q_b + Q_m)` (rows of `i`, resp. the column of `g` at `j`);
for `i, j ∈ 𝒢` an omitted `k` costs `R (q_b + Q_m) J_c` (sum first in `j`, then over `i ∈ 𝒢`
towards `k`); on `𝒢`, `q_i + q_k ≤ 2 q_b`. -/
theorem clr_res_generic {N : ℕ} (G : Finset (Fin N)) (w : Fin N → ℝ) (g J : Fin N → Fin N → ℝ)
    (q : Fin N → ℝ) {R Jb qb Qm Jc : ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hwG : ∀ i ∈ G, w i = 1)
    (hg0 : ∀ a b, 0 ≤ g a b) (hJ0 : ∀ a b, 0 ≤ J a b) (hq0 : ∀ a, 0 ≤ q a)
    (hR : 0 ≤ R) (hJb : 0 ≤ Jb) (hqb : 0 ≤ qb) (hQm : 0 ≤ Qm)
    (hrow : ∀ i, 0 < w i → ∑ j ∈ Finset.univ.erase i, (g i j + g j i) ≤ R)
    (hJrow : ∀ i, 0 < w i → ∑ k ∈ Finset.univ.erase i, J i k ≤ Jb)
    (hqw : ∀ i, 0 < w i → q i ≤ qb) (hqall : ∀ k, q k ≤ Qm)
    (hJcol : ∀ k, k ∉ G → ∑ i ∈ G, J i k ≤ Jc) :
    ∑ i, ∑ j ∈ Finset.univ.erase i,
        w i * w j * (g i j * ∑ k ∈ Finset.univ.erase i, J i k * (q i + q k)) ≤
      (Gᶜ.card : ℝ) * (2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc)) +
      2 * qb * (∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * (g i j * J i j) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          w i * w j * w k * (g i j * J i k)) := by
  classical
  set Y : Fin N → ℝ := fun i => ∑ k ∈ Finset.univ.erase i, J i k * (q i + q k) with hYd
  have hY0 : ∀ i, 0 ≤ Y i := fun i => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hJ0 _ _) (add_nonneg (hq0 _) (hq0 _))
  have hS0 : 0 ≤ qb + Qm := add_nonneg hqb hQm
  have hY : ∀ i, 0 < w i → Y i ≤ Jb * (qb + Qm) := by
    intro i hi
    calc Y i ≤ ∑ k ∈ Finset.univ.erase i, J i k * (qb + Qm) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (add_le_add (hqw i hi) (hqall k)) (hJ0 _ _)
      _ = (∑ k ∈ Finset.univ.erase i, J i k) * (qb + Qm) := (Finset.sum_mul _ _ _).symm
      _ ≤ Jb * (qb + Qm) := mul_le_mul_of_nonneg_right (hJrow i hi) hS0
  have hgrow : ∀ i, 0 < w i → ∑ j ∈ Finset.univ.erase i, g i j ≤ R := fun i hi =>
    (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hg0 j i)).trans (hrow i hi)
  have hgcol : ∀ j, 0 < w j → ∑ i ∈ Finset.univ.erase j, g i j ≤ R := fun j hj =>
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hg0 j i)).trans (hrow j hj)
  have hwG' : ∀ i ∈ G, 0 < w i := fun i hi => by rw [hwG i hi]; norm_num
  set X : Fin N → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, w i * w j * (g i j * Y i) with hXd
  change ∑ i, X i ≤ _
  rw [← Finset.sum_add_sum_compl G X]
  set c : ℝ := (Gᶜ.card : ℝ) with hcd
  -- (A) an omitted first label
  have hA : ∑ i ∈ Gᶜ, X i ≤ c * (R * (Jb * (qb + Qm))) := by
    have hXi : ∀ i ∈ Gᶜ, X i ≤ R * (Jb * (qb + Qm)) := by
      intro i _
      rcases (hw0 i).eq_or_lt with h0 | hpos
      · have : X i = 0 := Finset.sum_eq_zero fun j _ => by rw [← h0]; ring
        rw [this]
        positivity
      · calc X i ≤ ∑ j ∈ Finset.univ.erase i, g i j * (Jb * (qb + Qm)) :=
              Finset.sum_le_sum fun j _ => by
                have hww : w i * w j ≤ 1 :=
                  (mul_le_mul (hw1 i) (hw1 j) (hw0 j) zero_le_one).trans (one_mul 1).le
                calc w i * w j * (g i j * Y i) ≤ 1 * (g i j * (Jb * (qb + Qm))) :=
                      mul_le_mul hww (mul_le_mul_of_nonneg_left (hY i hpos) (hg0 i j))
                        (mul_nonneg (hg0 i j) (hY0 i)) zero_le_one
                  _ = g i j * (Jb * (qb + Qm)) := one_mul _
          _ = (∑ j ∈ Finset.univ.erase i, g i j) * (Jb * (qb + Qm)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ R * (Jb * (qb + Qm)) :=
              mul_le_mul_of_nonneg_right (hgrow i hpos) (mul_nonneg hJb hS0)
    calc ∑ i ∈ Gᶜ, X i ≤ ∑ _i ∈ Gᶜ, R * (Jb * (qb + Qm)) := Finset.sum_le_sum hXi
      _ = c * (R * (Jb * (qb + Qm))) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- (B) a first label in `𝒢`: split the second label
  have hXG : ∀ i ∈ G, X i = ∑ j ∈ G.erase i, g i j * Y i + ∑ j ∈ Gᶜ, w j * (g i j * Y i) := by
    intro i hi
    change ∑ j ∈ Finset.univ.erase i, w i * w j * (g i j * Y i) = _
    rw [clr_sum_erase_split G hi]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        rw [hwG i hi, hwG j (Finset.mem_of_mem_erase hj)]; ring
    · exact Finset.sum_congr rfl fun j _ => by rw [hwG i hi]; ring
  rw [Finset.sum_congr rfl hXG, Finset.sum_add_distrib]
  -- (B1) an omitted second label
  have hB1 : ∑ i ∈ G, ∑ j ∈ Gᶜ, w j * (g i j * Y i) ≤ c * (R * (Jb * (qb + Qm))) := by
    rw [Finset.sum_comm]
    have hj' : ∀ j ∈ Gᶜ, ∑ i ∈ G, w j * (g i j * Y i) ≤ R * (Jb * (qb + Qm)) := by
      intro j hj
      rcases (hw0 j).eq_or_lt with h0 | hpos
      · rw [Finset.sum_eq_zero fun i _ => by rw [← h0]; ring]
        positivity
      · have hsub : G ⊆ Finset.univ.erase j := fun i hi =>
          Finset.mem_erase.2 ⟨fun h => (Finset.mem_compl.1 hj) (h ▸ hi), Finset.mem_univ _⟩
        calc ∑ i ∈ G, w j * (g i j * Y i) ≤ ∑ i ∈ G, g i j * (Jb * (qb + Qm)) :=
              Finset.sum_le_sum fun i hi => by
                calc w j * (g i j * Y i) ≤ 1 * (g i j * (Jb * (qb + Qm))) :=
                      mul_le_mul (hw1 j) (mul_le_mul_of_nonneg_left (hY i (hwG' i hi)) (hg0 i j))
                        (mul_nonneg (hg0 i j) (hY0 i)) zero_le_one
                  _ = g i j * (Jb * (qb + Qm)) := one_mul _
          _ = (∑ i ∈ G, g i j) * (Jb * (qb + Qm)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ i ∈ Finset.univ.erase j, g i j) * (Jb * (qb + Qm)) :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub
                fun i _ _ => hg0 i j) (mul_nonneg hJb hS0)
          _ ≤ R * (Jb * (qb + Qm)) :=
              mul_le_mul_of_nonneg_right (hgcol j hpos) (mul_nonneg hJb hS0)
    calc ∑ j ∈ Gᶜ, ∑ i ∈ G, w j * (g i j * Y i) ≤ ∑ _j ∈ Gᶜ, R * (Jb * (qb + Qm)) :=
          Finset.sum_le_sum hj'
      _ = c * (R * (Jb * (qb + Qm))) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- (B2) both first labels in `𝒢`
  set P : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, w i * w j * (g i j * J i j) with hPd
  set Tr : ℝ := ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    w i * w j * w k * (g i j * J i k) with hTd
  have hB2i : ∀ i ∈ G, ∑ j ∈ G.erase i, g i j * Y i ≤
      R * ((qb + Qm) * ∑ k ∈ Gᶜ, J i k) +
        2 * qb * ∑ j ∈ G.erase i, (g i j * J i j +
          ∑ k ∈ (G.erase i).erase j, g i j * J i k) := by
    intro i hi
    have hwi := hwG' i hi
    have hYi : Y i = ∑ k ∈ G.erase i, J i k * (q i + q k) + ∑ k ∈ Gᶜ, J i k * (q i + q k) :=
      clr_sum_erase_split G hi _
    have hgG : ∑ j ∈ G.erase i, g i j ≤ R :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_univ _))
        fun j _ _ => hg0 i j).trans (hgrow i hwi)
    have hc1 : ∑ k ∈ Gᶜ, J i k * (q i + q k) ≤ (qb + Qm) * ∑ k ∈ Gᶜ, J i k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        rw [mul_comm (qb + Qm)]
        exact mul_le_mul_of_nonneg_left (add_le_add (hqw i hwi) (hqall k)) (hJ0 i k)
    have hc2 : ∑ k ∈ G.erase i, J i k * (q i + q k) ≤ 2 * qb * ∑ k ∈ G.erase i, J i k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by
        have hwk := hwG' k (Finset.mem_of_mem_erase hk)
        have hqq : q i + q k ≤ 2 * qb := by linarith [hqw i hwi, hqw k hwk]
        rw [mul_comm (2 * qb)]
        exact mul_le_mul_of_nonneg_left hqq (hJ0 i k)
    have hcol0 : 0 ≤ ∑ k ∈ Gᶜ, J i k := Finset.sum_nonneg fun k _ => hJ0 i k
    calc ∑ j ∈ G.erase i, g i j * Y i
        = ∑ j ∈ G.erase i, g i j * ∑ k ∈ G.erase i, J i k * (q i + q k) +
            (∑ j ∈ G.erase i, g i j) * ∑ k ∈ Gᶜ, J i k * (q i + q k) := by
          rw [hYi, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
      _ ≤ ∑ j ∈ G.erase i, g i j * (2 * qb * ∑ k ∈ G.erase i, J i k) +
            R * ((qb + Qm) * ∑ k ∈ Gᶜ, J i k) := by
          refine add_le_add (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left hc2 (hg0 i j)) ?_
          calc (∑ j ∈ G.erase i, g i j) * ∑ k ∈ Gᶜ, J i k * (q i + q k) ≤
              R * ∑ k ∈ Gᶜ, J i k * (q i + q k) :=
                mul_le_mul_of_nonneg_right hgG (Finset.sum_nonneg fun k _ =>
                  mul_nonneg (hJ0 _ _) (add_nonneg (hq0 _) (hq0 _)))
            _ ≤ R * ((qb + Qm) * ∑ k ∈ Gᶜ, J i k) := mul_le_mul_of_nonneg_left hc1 hR
      _ = R * ((qb + Qm) * ∑ k ∈ Gᶜ, J i k) +
            2 * qb * ∑ j ∈ G.erase i, (g i j * J i j +
              ∑ k ∈ (G.erase i).erase j, g i j * J i k) := by
          have hsum : ∑ j ∈ G.erase i, g i j * (2 * qb * ∑ k ∈ G.erase i, J i k) =
              2 * qb * ∑ j ∈ G.erase i, (g i j * J i j +
                ∑ k ∈ (G.erase i).erase j, g i j * J i k) := by
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have h1 := Finset.add_sum_erase (G.erase i) (J i) hj
            rw [← h1, ← Finset.mul_sum]
            ring
          rw [hsum, add_comm]
  have hB2 : ∑ i ∈ G, ∑ j ∈ G.erase i, g i j * Y i ≤
      R * ((qb + Qm) * (c * Jc)) + 2 * qb * (P + Tr) := by
    refine (Finset.sum_le_sum hB2i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hS0) hR
      rw [Finset.sum_comm]
      calc ∑ k ∈ Gᶜ, ∑ i ∈ G, J i k ≤ ∑ _k ∈ Gᶜ, Jc :=
            Finset.sum_le_sum fun k hk => hJcol k (Finset.mem_compl.1 hk)
        _ = c * Jc := by rw [Finset.sum_const, nsmul_eq_mul]
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e1 : ∑ i ∈ G, ∑ j ∈ G.erase i, (g i j * J i j +
          ∑ k ∈ (G.erase i).erase j, g i j * J i k) =
          ∑ i ∈ G, ∑ j ∈ G.erase i, g i j * J i j +
            ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (G.erase i).erase j, g i j * J i k := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
      rw [e1]
      exact add_le_add
        (clr_sum_pair_G_le G w (fun i j => g i j * J i j) hw0 hwG
          fun a b => mul_nonneg (hg0 a b) (hJ0 a b))
        (clr_sum_triple_G_le G w (fun i j k => g i j * J i k) hw0 hwG
          fun a b c => mul_nonneg (hg0 a b) (hJ0 a c))
  calc ∑ i ∈ G, ∑ j ∈ G.erase i, g i j * Y i + ∑ i ∈ G, ∑ j ∈ Gᶜ, w j * (g i j * Y i) +
        ∑ i ∈ Gᶜ, X i ≤
      (R * ((qb + Qm) * (c * Jc)) + 2 * qb * (P + Tr)) + c * (R * (Jb * (qb + Qm))) +
        c * (R * (Jb * (qb + Qm))) := add_le_add (add_le_add hB2 hB1) hA
    _ = c * (2 * (R * (Jb * (qb + Qm))) + R * ((qb + Qm) * Jc)) + 2 * qb * (P + Tr) := by ring

end CoulombCutoff
