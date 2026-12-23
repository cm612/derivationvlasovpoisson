module

public import CoulombCutoff.Long.S4Pair.ShortAverageFinalDefs
public import CoulombCutoff.Long.S4Pair.ShortAverageShiftGeometry
public import CoulombCutoff.Long.S4Pair.ShortAverageVerySlow
public import CoulombCutoff.Long.S4Pair.ShortAverageFar
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodScales
public import CoulombCutoff.Long.S4Pair.ShortAverageTransfer
public import CoulombCutoff.Long.S4Pair.ShortAverageTestUnion
public import CoulombCutoff.Long.S4Pair.ShortAverageShiftedRows
public import CoulombCutoff.Long.S4Pair.ShortAverageGoodInputs
public import CoulombCutoff.Long.S4Pair.RowgAux
public import CoulombCutoff.Long.S4Pair.ShortAverageBadTimes
public import CoulombCutoff.Long.S4Pair.ShortAverageSetupTests
public import CoulombCutoff.Long.S4Pair.ShortAverageSetupRegular
public import CoulombCutoff.Long.S4Pair.ShortAverageRowBudget
public import CoulombCutoff.Long.S4Pair.ShortAverageEventAssembly
public import CoulombCutoff.Long.S4Pair.ShortAverageDelete
public import CoulombCutoff.Long.S4Pair.ShortAverageTube
public import CoulombCutoff.Long.S4Pair.CapAux
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow
public import CoulombCutoff.Long.S4Pair.ShortAverageSliceBudget
public import CoulombCutoff.Long.S3Shift.TwoAux

/-!
# rev3 §4.7, the good events: proof of `ShortAvgEventsStatement` (node B.4.14)

Plumbing of the proved ingredients: the tests budget (`shortAvg_setup_basic_test_budget_capped`),
the a.e. regularity (`shortAvg_setup_ae_regular`), the stopped occupation
(`shortAvg_stopped_occupation`), the clipped far rows (`shortAvg_stopped_clipped_rows_of_datum`),
the union of budgets (`shortAvg_stopped_test_union`) and the block mesh transfer
(`shortAvgVp_block_mesh_transfer`). Deviations from the paper argument, all recorded where they
occur: (i) the basic test lemma is applied with `σcap' = min σcap (c_gs/2)`, so that the scale
relation `m M ≤ L^{-5}` of `shortAvg_good_scales` holds for the output `σ'`; (ii) the two
shift-row estimates (visit comparison and very slow neighbours) are copied for the shifted context
`e.sctx`, which carries the solution `f` and hence the hypotheses `ShiftHyp`, and
`visitTimeR e.ctx = visitTimeR e.sctx` (both use only `φ`); (iii) the far set is empty when
`Λ = 0` (the clipped-row lemma needs `0 < Bcap`); (iv) the level `α = 2 log N` in the far lemma
(so that `K ≤ exp α`, from `shellCountLong_add_one_le`), and `Co ≥ B + 6` absorbs `A p + 3 log N`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- The shifted context and the original context have the same visit times, since visit times
only use the characteristics `φ`. -/
theorem visitTimeR_sctx_eq (e : PairEnv) : visitTimeR e.sctx = visitTimeR e.ctx := by
  rfl

set_option maxHeartbeats 600000 in
/-- Visits of shifted marks at radius `3r` are bounded by visits of original marks at `4r`,
stated for the shifted context `e.sctx` (copy of `shortAvg_shiftMap_visit_le`). -/
theorem shortAvg_visit_le_sctx {N : ℕ} (e : PairEnv)
    {Cb cc c₁ T t r m L : ℝ} {tl : ℝ → Config N → Config N}
    (htl : e.IsShiftMap Cb cc c₁ T N tl) (ht : t ∈ Icc (0 : ℝ) T)
    (hchar : IsVlasovCharacteristic e.sctx.ω e.sctx.f e.sctx.φ)
    (hL : 0 ≤ L) (hm : 0 ≤ m) (hLm : L*m^2 ≤ 1/4)
    (hLip : ∀ s ∈ Icc (-m) m, ∀ x y : Pos,
      ‖selfField e.sctx.ω e.sctx.f (t+s) x - selfField e.sctx.ω e.sctx.f (t+s) y‖ ≤ L*‖x-y‖)
    (hr : 4*m*etaScale e.β N ≤ r) (Z : Config N)
    (hnear : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) (i j : Fin N) :
    visitTimeR e.sctx (3*r) m t (tl t Z i) (tl t Z j) ≤
      visitTimeR e.sctx (4*r) m t (Z i) (Z j) := by
  have hs := (htl t ht Z).2
  have hn (k : Fin N) : ‖(tl t Z k).2-(Z k).2‖ ≤ etaScale e.β N :=
    (norm_snd_le (tl t Z k-Z k)).trans (hnear k)
  have hc := shortAvg_visitTime_compare e.sctx (ρ := 3*r) (l := m) (t := t)
    (d := 4*m*etaScale e.β N) (tl t Z i) (tl t Z j) (Z i) (Z j) (by
      intro s h
      exact shortAvg_relPos_of_vel_shift hchar hL hm hLm hLip
        (hs i).1 (hs j).1 (hn i) (hn j) ⟨by linarith [h.1], h.2⟩)
  refine hc.trans ?_
  unfold visitTimeR
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  · apply measure_mono
    rintro s ⟨hs₁,hs₂⟩
    exact ⟨hs₁.trans (by linarith : 3*r+4*m*etaScale e.β N ≤ 4*r),hs₂⟩

set_option maxHeartbeats 600000 in
/-- Very slow neighbours of shifted marks, counted with the shifted context `e.sctx` (copy of
`shortAvg_shiftMap_verySlow_count`). -/
theorem shortAvg_verySlow_sctx {N : ℕ} (e : PairEnv)
    {Cb cc c₁ T t r L C₁ C₂ : ℝ} {tl : ℝ → Config N → Config N}
    (htl : e.IsShiftMap Cb cc c₁ T N tl) (ht : t ∈ Icc (0 : ℝ) T)
    (hchar : IsVlasovCharacteristic e.sctx.ω e.sctx.f e.sctx.φ)
    (hN : 1 ≤ N) (hβ : e.β ∈ Icc (1/2 : ℝ) (14/25)) (hκ : 0 ≤ e.κ)
    (hC₁ : 48*(L+1) < C₁) (hC₂ : 0 ≤ C₂) (hL : 0 ≤ L)
    (hk : (L+1)*3*mLong e.β e.κ N ≤ 1/32)
    (hLip : ∀ s ∈ Icc (0 : ℝ) (mLong e.β e.κ N), ∀ x y : Pos,
      ‖selfField e.sctx.ω e.sctx.f (t+s) x - selfField e.sctx.ω e.sctx.f (t+s) y‖ ≤ L*‖x-y‖)
    (hr : 0 < r) (hr20 : r ≤ lScale N ^ (-20 : ℝ))
    (Z : Config N) (hocc : OccupationCondition e.β C₁ C₂ Z)
    (hnear : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N) (i : Fin N) :
    (((Finset.univ.erase i).filter (fun j =>
      ‖(tl t Z i).2-(tl t Z j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
      0 < visitTimeR e.sctx (3*r) (mLong e.β e.κ N) t (tl t Z i) (tl t Z j))).card : ℝ)
      ≤ (729*C₂)*(Real.log N+8) := by
  classical
  have hshift := shortAvg_shifted_occupation e hβ.2 hN htl ht Z hocc hnear
  refine le_trans ?_ (shortAvg_verySlow_count hchar hN hβ hκ hC₁ (by positivity)
    hL hk hLip hr hr20 (tl t Z) hshift i)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun j hj => by
    obtain ⟨hj', hvel, hv⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj', hvel, shortAvg_positive_visitTime hv⟩)

/-- Occupation conditions are monotone in the constant `C₂`. -/
theorem occupation_mono_C₂ {β C₁ C₂ C₂' : ℝ} {N : ℕ} {Z : Config N} (hN : 1 ≤ N)
    (h : OccupationCondition β C₁ C₂ Z) (hle : C₂ ≤ C₂') :
    OccupationCondition β C₁ C₂' Z := by
  intro x v r hr1 hr2
  refine (h x v r hr1 hr2).trans ?_
  apply mul_le_mul_of_nonneg_right hle
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hLs : 0 ≤ lScale N ^ (-5 : ℝ) := Real.rpow_nonneg (by unfold lScale; positivity) _
  have hr0 : 0 ≤ r := le_trans hLs hr1
  have hη : 0 ≤ etaScale β N := Real.rpow_nonneg (by unfold cutoffScale; positivity) _
  have : 0 ≤ (N:ℝ) * etaScale β N ^ 3 * r ^ 3 := by
    have := pow_nonneg hη 3
    have := pow_nonneg hr0 3
    positivity
  linarith

/-- Two bad-time tests add their thresholds and their probability bounds. -/
theorem shortAvg_two_test_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ)
    (Stop : Ω → ℝ → Prop) (E₁ E₂ : Set (ℝ × Ω)) (a₁ a₂ q₁ q₂ : ℝ≥0∞)
    (h₁ : μ (shortAvgTimeBudgetBad T Stop E₁ a₁) ≤ q₁)
    (h₂ : μ (shortAvgTimeBudgetBad T Stop E₂ a₂) ≤ q₂) :
    μ (shortAvgTimeBudgetBad T Stop (E₁ ∪ E₂) (a₁ + a₂)) ≤ q₁ + q₂ := by
  have h := shortAvg_stopped_test_union μ T Stop (Finset.univ : Finset (Fin 2))
    ![E₁, E₂] ![a₁, a₂] ![q₁, q₂] (by
      intro i _
      fin_cases i
      · exact h₁
      · exact h₂)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), ![E₁, E₂] i) = E₁ ∪ E₂ := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h' | h')
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
  have hS : (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![a₁, a₂] i) = a₁ + a₂ := by
    rw [Fin.sum_univ_two]; rfl
  have hQ : (∑ i ∈ (Finset.univ : Finset (Fin 2)), ![q₁, q₂] i) = q₁ + q₂ := by
    rw [Fin.sum_univ_two]; rfl
  rw [hU, hS, hQ] at h
  exact h

/-- The mass `M_1` is absorbed by a negative power: `K m ≤ 1` for large `N`. -/
theorem shortAvg_eventual_mLong_le {β κ : ℝ} (hβ : 1/2 ≤ β) (hκ : 0 ≤ κ) (K : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, K * mLong β κ N ≤ 1 := by
  have hy : 0 < (21 + 3 * yExp β) / 2 := by unfold yExp; linarith
  have he : 0 < eExp β κ := by
    unfold eExp eZero
    have := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
    linarith
  exact shortAvg_absorb_small_power he K

/-- `log N ≤ p` for large `N`, from the polynomial-exponential estimate. -/
theorem shortAvg_eventual_log_le_pLong {β κ : ℝ} (hβ : 1/2 ≤ β) (hκ : 0 ≤ κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Real.log N ≤ pLong β κ N := by
  obtain ⟨N₀, H⟩ := shortAvg_block_union_negligible hβ hκ 0 1 1 zero_le_one
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h := H N ((le_max_left _ _).trans hN) 1 (by simp)
  simp only [Nat.cast_one, one_mul] at h
  have h2 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_rpow hN0] at h2
  linarith

/-- The shell count plus one is below `exp(2 log N)` for large `N`. -/
theorem shortAvg_eventual_shell_le {β κ : ℝ} (hβ : β ∈ Icc (1/2 : ℝ) (14/25)) (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in Filter.atTop, (shellCountLong β κ N : ℝ) + 1 ≤ Real.exp (2 * Real.log N) := by
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have h1 := shellCountLong_add_one_le hβ hκ (N := N) (by omega)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hl := Real.log_le_sub_one_of_pos hN0
  have hexp : Real.exp (2 * Real.log N) = (N : ℝ) ^ 2 := by
    rw [show 2 * Real.log N = Real.log N + Real.log N by ring, Real.exp_add, Real.exp_log hN0]
    ring
  rw [hexp]
  nlinarith

/-- The shifted-path event set of the far (clipped rows) estimate, for the context `c`. -/
def ShortAvgFarSet (β κ : ℝ) (N : ℕ) (Cm A α Λ M : ℝ) (c : AvgCtx) : Set (ℝ × Config N) :=
  {q | ∃ k ∈ Finset.range (shellCountLong β κ N + 1), ∃ i : Fin N,
    2 * (2 * Λ * Cm * (shellScaleLong β N k + mLong β κ N ^ 2 * M) +
        (A * pLong β κ N + α + Real.log N) * shortAvgFarCap β κ N Λ) ≤
      ∑ j ∈ Finset.univ.erase i,
        min (shortAvgClipCoeff N (mLong β κ N) (shellScaleLong β N k) M Λ *
          visitTimeR c (4 * shellScaleLong β N k) (mLong β κ N) q.1 (q.2 i) (q.2 j))
          (shortAvgFarCap β κ N Λ)}

/-- With an empty exceptional set the bad-time set is empty (the volume is `0`, the threshold is
positive or not, the strict inequality fails). -/
theorem shortAvgTimeBudgetBad_empty {Ω : Type*} (T : ℝ) (Stop : Ω → ℝ → Prop) (a : ℝ≥0∞) :
    shortAvgTimeBudgetBad T Stop (∅ : Set (ℝ × Ω)) a = ∅ := by
  ext Z
  simp [shortAvgTimeBudgetBad]

set_option maxHeartbeats 1000000 in
/-- **Main theorem** (rev3 L1450-1459, L1488): the good events. -/
theorem shortAvg_events : ShortAvgEventsStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb σcap hcap
  obtain ⟨L, K₀, hL, -, Cs0, Henv⟩ := capEnv_facts hP
  obtain ⟨cG, hcG, HG⟩ := shortAvg_good_scales hP.β_mem hP.κ_mem
  obtain ⟨c₁a, θa, hc₁a, hθa, HA⟩ :=
    shortAvg_setup_basic_test_budget_capped (σcap := min σcap (cG / 2)) hP hCb
      (lt_min hcap (half_pos hcG))
  obtain ⟨c₁b, θb, hc₁b, hθb, HB⟩ := shortAvg_setup_ae_regular hP hCb
  refine ⟨min c₁a c₁b, min θa θb, lt_min hc₁a hc₁b, lt_min hθa hθb, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ
  have hc₁a' : c₁ ≤ c₁a := hc₁le.trans (min_le_left _ _)
  have hc₁b' : c₁ ≤ c₁b := hc₁le.trans (min_le_right _ _)
  have hcca : cc ≤ θa * c₁ := hccle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₁.le)
  have hccb : cc ≤ θb * c₁ := hccle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₁.le)
  obtain ⟨σ', hσ'0, hσ'σ, hσ'cap, HA'⟩ := HA c₁ hc₁ hc₁a' cc hcc hcca σ hσ
  obtain ⟨k, N₁, HB'⟩ := HB c₁ hc₁ hc₁b' cc hcc hccb
  have hσ'G : σ' ≤ cG / 2 := hσ'cap.trans (min_le_right _ _)
  refine ⟨σ', hσ'0, hσ'cap.trans (min_le_left _ _), ?_⟩
  intro B Cs D CΛ Cd Cr hB hCs hD hCΛ hCd hCr
  -- the constants, in the order of the note
  obtain ⟨Cm, hCm, HM⟩ := shortAvg_stopped_clipped_rows_of_datum (R := 4) hP (by norm_num)
  set C₁ : ℝ := 48 * (L + 1) + 1 with hC₁def
  have hC₁ : 0 < C₁ := by rw [hC₁def]; linarith [(by positivity : (0:ℝ) ≤ L + 1)]
  have hC₁L : 48 * (L + 1) < C₁ := by rw [hC₁def]; linarith
  obtain ⟨C₂, CD, NO, HO⟩ := shortAvg_stopped_occupation hP hC₁ hCs hD
  set A : ℝ := B + 2 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith
  obtain ⟨CA0, NT, HT⟩ := HA' A hA1 C₁ C₂ hC₁
  obtain ⟨Ca, hCa, NM, HMesh⟩ := shortAvgVp_block_mesh_transfer hP hCr hCd B D
  set CA : ℝ := max CA0 0 with hCAdef
  have hCA : 0 ≤ CA := le_max_right _ _
  set C₂' : ℝ := max C₂ 0 with hC₂'def
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hC₂le : C₂ ≤ C₂' := le_max_left _ _
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hfac : 0 ≤ 1 + 8 / Real.log 3 := by
    have := div_nonneg (by norm_num : (0:ℝ) ≤ 8) hlog3.le
    linarith
  set Co : ℝ := 729 * C₂' * (1 + 8 / Real.log 3) + (B + 6) with hCodef
  have hCo : 0 ≤ Co := by
    rw [hCodef]
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 729) hC₂') hfac
    linarith
  set CP : ℝ := |CD| + (T + 1) + 2 * T with hCPdef
  -- eventual facts
  obtain ⟨Nm, HNm⟩ := Filter.eventually_atTop.1
    (shortAvg_eventual_mLong_le hP.β_mem.1 hP.κ_mem.1.le (96 * (L + 1)))
  obtain ⟨Nsc, HNsc⟩ := Filter.eventually_atTop.1 (HG hσ'G hCA (by norm_num : (0:ℝ) ≤ 4))
  obtain ⟨Nsh, HNsh⟩ := Filter.eventually_atTop.1
    (shortAvg_eventual_shell_le hP.β_mem hP.κ_mem.1)
  obtain ⟨Nlp, HNlp⟩ := shortAvg_eventual_log_le_pLong hP.β_mem.1 hP.κ_mem.1.le
  obtain ⟨Nng, HNng⟩ := shortAvg_block_union_negligible hP.β_mem.1 hP.κ_mem.1.le 0 D 2
    (by norm_num)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = max (max (max NO NT) (max NM N₁))
      (max (max (max Nm Nsc) (max Nsh Nlp)) (max Nng 4)) := ⟨_, rfl⟩
  refine ⟨CA, Cm, Ca, Co, CP, k, hCA, hCm, hCa, hCo, N₀, ?_⟩
  intro N hN q p M Λ h
  have hNO : NO ≤ N := by omega
  have hNT : NT ≤ N := by omega
  have hNM : NM ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hNm : Nm ≤ N := by omega
  have hNsc : Nsc ≤ N := by omega
  have hNsh : Nsh ≤ N := by omega
  have hNlp : Nlp ≤ N := by omega
  have hNng : Nng ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hN1' : 1 ≤ N := by omega
  -- positivity and size facts at this `N`
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1')
  have hlS : 0 < lScale N := Real.rpow_pos_of_pos hN0 _
  have hLs1 : 1 ≤ lScale N := Real.one_le_rpow (by exact_mod_cast hN1') (by norm_num)
  have hε : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN1'
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos hlS _
  have hpL : 0 ≤ pLong β κ N := by unfold pLong; exact Real.rpow_nonneg hlS.le _
  have hM1 : 0 ≤ M1Long β N := by unfold M1Long; exact Real.rpow_nonneg hlS.le _
  have hT : 0 < T := hP.T_pos
  have hNeg0 : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hN0.le _
  have hΛnn : 0 ≤ Λ := mul_nonneg hCΛ (Real.rpow_nonneg hlS.le _)
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hCA (Real.rpow_nonneg hlS.le _)) hM1
  have hNm' := HNm N hNm
  have hm96 : 96 * (L + 1) * mLong β κ N ≤ 1 := hNm'
  have hLm0' : 0 ≤ L * mLong β κ N := mul_nonneg hL hm.le
  have hm1 : mLong β κ N ≤ 1 := by linarith
  have hLm1 : L * mLong β κ N ≤ 1 / 96 := by linarith
  have hmsq : mLong β κ N ^ 2 ≤ mLong β κ N := by
    rw [sq]; exact mul_le_of_le_one_right hm.le hm1
  have hLm : L * mLong β κ N ^ 2 ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hmsq hL; linarith
  have hk3 : (L + 1) * 3 * mLong β κ N ≤ 1 / 32 := by linarith
  have hA0' : 0 ≤ A := by rw [hAdef]; linarith
  have hA0 : 0 ≤ A * pLong β κ N + 2 * Real.log N :=
    add_nonneg (mul_nonneg hA0' hpL) (mul_nonneg (by norm_num) hlog0)
  -- the scales from `shortAvg_good_scales`
  have hsc := HNsc N hNsc
  dsimp only at hsc
  obtain ⟨-, hmM0, hη0⟩ := hsc
  have hmM : mLong β κ N * M ≤ 1 :=
    hmM0.trans (Real.rpow_le_one_of_one_le_of_nonpos hLs1 (by norm_num))
  have hη : 4 * mLong β κ N * etaScale β N ≤ cutoffScale β N := by linarith
  have hsh : (shellCountLong β κ N : ℝ) + 1 ≤ Real.exp (2 * Real.log N) := HNsh N hNsh
  have hK : ((shellCountLong β κ N + 1 : ℕ) : ℝ) ≤ Real.exp (2 * Real.log N) := by
    push_cast; exact hsh
  obtain ⟨hgrp, hcont, -, -⟩ := q.flow.long_facts hε q.sol.kernel
  have hr : ∀ k ∈ Finset.range (shellCountLong β κ N + 1), 0 < shellScaleLong β N k :=
    fun k _ => mul_pos (by positivity) hε
  have hBcap : 0 < Λ → 0 < shortAvgFarCap β κ N Λ := by
    intro hΛpos
    unfold shortAvgFarCap
    have h20 : 0 < lScale N ^ (-20 : ℝ) := Real.rpow_pos_of_pos hlS _
    have h11 : 0 < lScale N ^ (11 / 10 : ℝ) := Real.rpow_pos_of_pos hlS _
    exact add_pos (div_pos (by linarith) (mul_pos (mul_pos hN0 hm) h20))
      (div_pos (by linarith) (mul_pos (mul_pos (mul_pos hN0 hm) hε) h11))
  -- the test sets (thresholds of the constant `CA0`; the `M` argument is `N ^ k`)
  have hEt : MeasurableSet ((fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
        shortAvgBadTests q.env Cb cc T ((N : ℝ) ^ k) C₁ C₂
          (CA0 * lScale N ^ σ' * M1Long β N) (CA0 * lScale N ^ σ' * pLong β κ N)
          (CA0 * lScale N ^ σ' * (mLong β κ N * M1Long β N)) q.tl q.Φ q.good) ∧
      initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs)
          ((fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
            shortAvgBadTests q.env Cb cc T ((N : ℝ) ^ k) C₁ C₂
              (CA0 * lScale N ^ σ' * M1Long β N) (CA0 * lScale N ^ σ' * pLong β κ N)
              (CA0 * lScale N ^ σ' * (mLong β κ N * M1Long β N)) q.tl q.Φ q.good)
          (ENNReal.ofReal (Real.exp ((B - A) * p / 2)))) ≤
        ENNReal.ofReal (T * Real.exp ((B - A) * p / 2)) :=
    HT N hNT q B Cs ((N : ℝ) ^ k)
  -- the far (clipped rows) exceptional set; empty when `Λ = 0`
  let Efar : Set (ℝ × Config N) :=
    if 0 < Λ then (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
      ShortAvgFarSet β κ N Cm A (2 * Real.log N) Λ M q.env.sctx else ∅
  have hfar : initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs) Efar
      (ENNReal.ofReal (Real.exp ((B - A) * p / 2)))) ≤
      ENNReal.ofReal (T * Real.exp ((B - A) * p / 2)) := by
    by_cases hΛpos : 0 < Λ
    · have H := HM q.f q.φ N q.Kε q.ob q.sol q.Φ q.flow (shellCountLong β κ N + 1) (mLong β κ N) M Λ
        (shortAvgFarCap β κ N Λ) A B (2 * Real.log N) hm hm1 hM0 hΛnn (hBcap hΛpos) hA0
        hK hmM (fun k => shellScaleLong β N k) hr
      refine le_trans (measure_mono ?_) H
      rintro Z ⟨ts, hts, hstop, hbig⟩
      refine ⟨ts, hts, fun t ht => (hstop t ht).1, ?_⟩
      rw [show Efar = (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
        ShortAvgFarSet β κ N Cm A (2 * Real.log N) Λ M q.env.sctx from if_pos hΛpos] at hbig
      exact hbig
    · have hΛ0 : Λ = 0 := le_antisymm (not_lt.1 hΛpos) hΛnn
      rw [show Efar = ∅ from if_neg hΛpos, shortAvgTimeBudgetBad_empty]
      simp
  set Etests : Set (ℝ × Config N) := (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
    shortAvgBadTests q.env Cb cc T ((N : ℝ) ^ k) C₁ C₂
      (CA0 * lScale N ^ σ' * M1Long β N) (CA0 * lScale N ^ σ' * pLong β κ N)
      (CA0 * lScale N ^ σ' * (mLong β κ N * M1Long β N)) q.tl q.Φ q.good with hEtDef
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hφc : Continuous (fun pr : ℝ × ℝ × Phase => q.φ pr.1 pr.2.1 pr.2.2) :=
    IsVlasovCharacteristic.continuous hω q.sol.sol q.sol.char
  have hmapm : Measurable (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) :=
    measurable_fst.prodMk hcont.measurable
  -- the far exceptional set is measurable
  have hFarMeas : MeasurableSet Efar := by
    by_cases hΛpos : 0 < Λ
    · rw [show Efar = (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
        ShortAvgFarSet β κ N Cm A (2 * Real.log N) Λ M q.env.sctx from if_pos hΛpos]
      refine MeasurableSet.preimage ?_ hmapm
      exact shortAvg_clipped_rows_bad_measurable q.env.sctx hφc (shellCountLong β κ N + 1)
        (fun k => 4 * shellScaleLong β N k)
        (fun k => shortAvgClipCoeff N (mLong β κ N) (shellScaleLong β N k) M Λ)
        (fun _ => shortAvgFarCap β κ N Λ)
        (fun k => 2 * (2 * Λ * Cm * (shellScaleLong β N k + mLong β κ N ^ 2 * M) +
          (A * pLong β κ N + 2 * Real.log N + Real.log N) * shortAvgFarCap β κ N Λ))
        (mLong β κ N)
    · rw [show Efar = ∅ from if_neg hΛpos]
      exact MeasurableSet.empty
  -- the union of the two budgets
  have hU := shortAvg_two_test_union (initialLaw fin N) T (shortAvgStop q B Cs) Etests Efar _ _ _ _
    hEt.2 hfar
  have hBA : (B - A) * p / 2 = -p := by rw [hAdef]; ring
  have hthr : ENNReal.ofReal (Real.exp ((B - A) * p / 2)) +
      ENNReal.ofReal (Real.exp ((B - A) * p / 2)) = ENNReal.ofReal (2 * Real.exp (-p)) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, hBA]
    congr 1
    ring
  have hNeg : ((2 : ℕ) : ℝ) * Real.exp (-pLong β κ N) ≤ 2 * (N : ℝ) ^ (-D) :=
    HNng N hNng 2 (by norm_num)
  have hCP2 : 2 * T ≤ CP := by
    rw [hCPdef]
    have := abs_nonneg CD
    linarith
  have hbd : ENNReal.ofReal (T * Real.exp ((B - A) * p / 2)) +
      ENNReal.ofReal (T * Real.exp ((B - A) * p / 2)) ≤ ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hT.le (Real.exp_pos _).le)
      (mul_nonneg hT.le (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [hBA]
    have h2 : (2 : ℝ) * Real.exp (-p) ≤ 2 * (N : ℝ) ^ (-D) := by
      push_cast at hNeg
      exact hNeg
    linarith [mul_le_mul_of_nonneg_left h2 hT.le, mul_le_mul_of_nonneg_right hCP2 hNeg0]
  have hbad : initialLaw fin N (shortAvgTimeBudgetBad T (shortAvgStop q B Cs) (Etests ∪ Efar)
      (ENNReal.ofReal (2 * Real.exp (-p)))) ≤ ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) := by
    have h := hU
    rw [hthr] at h
    exact h.trans hbd
  -- the initial-data exceptional set `F = F_occ ∪ F_sparse`
  let Focc : Set (Config N) := {Z₀ | ∃ t ∈ Icc (0 : ℝ) T,
    (∀ i, phaseDist (q.Φ t Z₀ i) (q.φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
      ¬ OccupationCondition β C₁ C₂ (q.Φ t Z₀)}
  let Fsp : Set (Config N) := {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
    (∀ t ∈ Icc (0 : ℝ) ts, logRatio q.Φ (referenceDensity ϕ Cg W fin q.φ N) fin t Z₀ ≤
      B * pLong β κ N) ∧
    ∃ i ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      (i : ℝ) * lScale N ^ (-(13 : ℝ)) ∈ Icc (0 : ℝ) ts ∧
      ¬ ShortAvgSparseRows
        (shortAvgBlockVisit (shortAvgRefPos q.φ ((i : ℝ) * lScale N ^ (-(13 : ℝ))))
        (2 * lScale N ^ (-(13 : ℝ))) (Cd * lScale N ^ (11 / 10 : ℝ))
        (Cr * lScale N ^ (-(20 : ℝ))))
        (lScale N ^ (1 / 10 : ℝ)) Ca (pLong β κ N)
        (q.Φ ((i : ℝ) * lScale N ^ (-(13 : ℝ))) Z₀)}
  have hOcc : initialLaw fin N Focc ≤ ENNReal.ofReal (CD * (N : ℝ) ^ (-D)) :=
    HO q.f q.φ N q.Kε q.ob q.sol hNO q.Φ
  have hMesh : initialLaw fin N Fsp ≤ ENNReal.ofReal ((T + 1) * (N : ℝ) ^ (-D)) :=
    HMesh q.sol hNM q.flow
  have hFbd : initialLaw fin N (Focc ∪ Fsp) ≤ ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) := by
    refine (measure_union_le _ _).trans ?_
    have h1 : initialLaw fin N Focc ≤ ENNReal.ofReal (|CD| * (N : ℝ) ^ (-D)) :=
      hOcc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self CD) hNeg0))
    have hsum : ENNReal.ofReal (|CD| * (N : ℝ) ^ (-D)) + ENNReal.ofReal ((T + 1) * (N : ℝ) ^ (-D)) =
        ENNReal.ofReal ((|CD| + (T + 1)) * (N : ℝ) ^ (-D)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hNeg0)
        (mul_nonneg (by linarith) hNeg0)]
      congr 1
      ring
    refine (add_le_add h1 hMesh).trans ?_
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    have hCP1 : |CD| + (T + 1) ≤ CP := by
      rw [hCPdef]
      linarith
    exact mul_le_mul_of_nonneg_right hCP1 hNeg0
  refine ⟨Focc ∪ Fsp, Etests ∪ Efar, hEt.1.union hFarMeas, hFbd, hbad, ?_⟩
  -- regularity almost everywhere (for the fixed `σ`, `q`, `N`)
  have hReg := HB' N hN1 σ q
  have hSH := (Henv q.f q.φ N q.Kε q.ob q.sol).1
  have hN3 : 3 ≤ N := by omega
  have hlogp : Real.log N ≤ pLong β κ N := HNlp N hNlp
  have hh : 0 < lScale N ^ (-(13 : ℝ)) := Real.rpow_pos_of_pos hlS _
  have hCAle : CA0 ≤ CA := le_max_left _ _
  have hCoB : B + 6 ≤ Co := by
    rw [hCodef]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 729) hC₂') hfac
    linarith
  have hbnd_log : ∀ x : ℝ, Real.log 3 ≤ x → 729 * C₂' * (x + 8) ≤ Co * x := by
    intro x hx
    have h8 : 8 ≤ 8 / Real.log 3 * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
      linarith
    have := mul_le_mul_of_nonneg_left h8 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 729) hC₂')
    have hx0 : 0 ≤ x := le_trans hlog3.le hx
    calc 729 * C₂' * (x + 8) = 729 * C₂' * x + 729 * C₂' * 8 := by ring
      _ ≤ 729 * C₂' * x + 729 * C₂' * (8 / Real.log 3 * x) := by linarith
      _ = 729 * C₂' * (1 + 8 / Real.log 3) * x := by ring
      _ ≤ Co * x := by
        apply mul_le_mul_of_nonneg_right _ hx0
        rw [hCodef]
        linarith
  have hCo' : A * pLong β κ N + 2 * Real.log N + Real.log N ≤ Co * pLong β κ N := by
    have h1 : A * pLong β κ N = B * pLong β κ N + 2 * pLong β κ N := by
      rw [hAdef]; ring
    have h2 : (B + 6) * pLong β κ N ≤ Co * pLong β κ N :=
      mul_le_mul_of_nonneg_right hCoB hpL
    linarith [h1, h2, hlogp, hpL]
  filter_upwards [hReg] with Z₀ hZ₀
  refine ⟨hZ₀.mono fun t ht => ht.2, fun hZF ts hts hstop => ⟨?_, ?_⟩⟩
  · intro j hj hjts
    by_contra hbad
    exact hZF (Or.inr ⟨ts, hts, fun t ht => (hstop t ht).1, j, hj,
      ⟨(shortAvgBlockIndices_start hT.le hh hj).1, hjts⟩, hbad⟩)
  · have hIoo : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        (t, q.Φ t Z₀) ∈ q.env.regSet Cb cc N T ((N : ℝ) ^ k) q.tl q.Φ :=
      hZ₀.mono fun t ht => ht.1
    have hsub : Ioo (0 : ℝ) ts ⊆ Ioo 0 T := Ioo_subset_Ioo_right hts.2
    have hEq : volume.restrict (Ioo (0 : ℝ) ts) = volume.restrict (Icc (0 : ℝ) ts) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc
    have h2 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts),
        (t, q.Φ t Z₀) ∈ q.env.regSet Cb cc N T ((N : ℝ) ^ k) q.tl q.Φ := by
      rw [← hEq]
      exact ae_restrict_of_ae_restrict_of_subset hsub hIoo
    filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with t ht htIcc
    intro hnotE
    have htT : t ∈ Icc (0 : ℝ) T := ⟨htIcc.1, htIcc.2.trans hts.2⟩
    have hst := hstop t htIcc
    have ho : OccupationCondition β C₁ C₂ (q.Φ t Z₀) := by
      by_contra hbad
      exact hZF (Or.inl ⟨t, htT, fun i => hst.2 i, hbad⟩)
    have hnotT : (t, Z₀) ∉ Etests := fun h => hnotE (Or.inl h)
    have hnotF : (t, Z₀) ∉ Efar := fun h => hnotE (Or.inr h)
    have hg : (t, q.Φ t Z₀) ∉ shortAvgBadTests q.env Cb cc T ((N : ℝ) ^ k) C₁ C₂
        (CA0 * lScale N ^ σ' * M1Long β N) (CA0 * lScale N ^ σ' * pLong β κ N)
        (CA0 * lScale N ^ σ' * (mLong β κ N * M1Long β N)) q.tl q.Φ q.good := hnotT
    obtain ⟨-, hev, hcard, hBi, hnear⟩ := shortAvg_good_basic_inputs q.env ho ht hg
    simp only [shiftPath_flow hgrp] at hev
    have hBiF : ∀ i, q.env.Bi Cb N t (q.tl t (q.Φ t Z₀)) i ≤ mLong β κ N * M := by
      intro i
      refine (hBi i).trans ?_
      calc CA0 * lScale N ^ σ' * (mLong β κ N * M1Long β N)
          ≤ CA * lScale N ^ σ' * (mLong β κ N * M1Long β N) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCAle (Real.rpow_nonneg hlS.le _)) (mul_nonneg hm.le hM1)
        _ = mLong β κ N * M := by ring
    have hevF : ∀ i, ‖q.env.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i‖ ≤ M := by
      intro i
      refine (hev i).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCAle (Real.rpow_nonneg hlS.le _)) hM1
    have hcardF : ((q.good t (q.tl t (q.Φ t Z₀)))ᶜ.card : ℝ) ≤ CA * lScale N ^ σ' * pLong β κ N :=
      hcard.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCAle (Real.rpow_nonneg hlS.le _)) hpL)
    -- Lipschitz bound and the shift hypothesis on the shifted context
    have hLipT : ∀ s ∈ Icc (-mLong β κ N) (mLong β κ N), ∀ x y : Pos,
        ‖selfField q.env.sctx.ω q.env.sctx.f (t + s) x -
          selfField q.env.sctx.ω q.env.sctx.f (t + s) y‖ ≤ L * ‖x - y‖ :=
      fun s hs x y => hSH.lip (t + s) ⟨by linarith [hs.1, htT.1, hm1],
        by linarith [hs.2, htT.2, hm1]⟩ x y
    have hLipS : ∀ s ∈ Icc (0 : ℝ) (mLong β κ N), ∀ x y : Pos,
        ‖selfField q.env.sctx.ω q.env.sctx.f (t + s) x -
          selfField q.env.sctx.ω q.env.sctx.f (t + s) y‖ ≤ L * ‖x - y‖ :=
      fun s hs => hLipT s ⟨by linarith [hs.1, hm.le], hs.2⟩
    have hr4 : ∀ k' ≤ shellCountLong β κ N,
        4 * mLong β κ N * etaScale β N ≤ shellScaleLong β N k' := by
      intro k' hk'
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k' := one_le_pow₀ (by norm_num)
      have hc : cutoffScale β N ≤ shellScaleLong β N k' := by
        unfold shellScaleLong
        exact le_mul_of_one_le_left hε.le h2k
      exact (hη.trans hc)
    have hvis : ∀ k' ≤ shellCountLong β κ N, ∀ i j,
        visitTimeR q.env.ctx (3 * shellScaleLong β N k') (mLong β κ N) t
          (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j) ≤
        visitTimeR q.env.ctx (4 * shellScaleLong β N k') (mLong β κ N) t
          (q.Φ t Z₀ i) (q.Φ t Z₀ j) := by
      intro k' hk' i j
      have H := shortAvg_visit_le_sctx q.env q.shift htT hSH.char hL hm.le hLm hLipT
        (hr4 k' hk') (q.Φ t Z₀) hnear i j
      rw [visitTimeR_sctx_eq] at H
      exact H
    have hfar_row : ∀ k' ≤ shellCountLong β κ N, ∀ i,
        ∑ j ∈ Finset.univ.erase i,
          min (shortAvgClipCoeff N (mLong β κ N) (shellScaleLong β N k') M Λ *
            visitTimeR q.env.ctx (4 * shellScaleLong β N k') (mLong β κ N) t
              (q.Φ t Z₀ i) (q.Φ t Z₀ j)) (shortAvgFarCap β κ N Λ) ≤
        shortAvgFarLevel β κ N Λ M Cm (Co * pLong β κ N) k' := by
      intro k' hk' i
      rcases eq_or_lt_of_le hΛnn with hΛ0 | hΛpos
      · simp [shortAvgClipCoeff, shortAvgFarCap, shortAvgFarLevel, ← hΛ0]
      · have hEq' : Efar = (fun s : ℝ × Config N => (s.1, q.Φ s.1 s.2)) ⁻¹'
            ShortAvgFarSet β κ N Cm A (2 * Real.log N) Λ M q.env.sctx := if_pos hΛpos
        rw [hEq'] at hnotF
        have hnotS : (t, q.Φ t Z₀) ∉ ShortAvgFarSet β κ N Cm A (2 * Real.log N) Λ M q.env.sctx :=
          hnotF
        have hlt : ∑ j ∈ Finset.univ.erase i,
            min (shortAvgClipCoeff N (mLong β κ N) (shellScaleLong β N k') M Λ *
              visitTimeR q.env.sctx (4 * shellScaleLong β N k') (mLong β κ N) t
                (q.Φ t Z₀ i) (q.Φ t Z₀ j)) (shortAvgFarCap β κ N Λ) <
            2 * (2 * Λ * Cm * (shellScaleLong β N k' + mLong β κ N ^ 2 * M) +
              (A * pLong β κ N + 2 * Real.log N + Real.log N) * shortAvgFarCap β κ N Λ) := by
          by_contra hcon
          push_neg at hcon
          exact hnotS ⟨k', Finset.mem_range.2 (Nat.lt_succ_of_le hk'), i, hcon⟩
        rw [visitTimeR_sctx_eq] at hlt
        have hkey : (A * pLong β κ N + 2 * Real.log N + Real.log N) * shortAvgFarCap β κ N Λ ≤
            (Co * pLong β κ N) * shortAvgFarCap β κ N Λ :=
          mul_le_mul_of_nonneg_right hCo' (hBcap hΛpos).le
        unfold shortAvgFarLevel
        linarith
    have hslow : ∀ k' ≤ shellCountLong β κ N, shellScaleLong β N k' < lScale N ^ (-20 : ℝ) →
        ∀ i, ((((Finset.univ.erase i).filter fun j =>
          ‖(q.tl t (q.Φ t Z₀) i).2 - (q.tl t (q.Φ t Z₀) j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
          0 < visitTimeR q.env.ctx (3 * shellScaleLong β N k') (mLong β κ N) t
            (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) j))).card : ℝ) ≤ Co * Real.log N := by
      intro k' hk' hsmall i
      have hocc' : OccupationCondition β C₁ C₂' (q.Φ t Z₀) := occupation_mono_C₂ hN1' ho hC₂le
      have H := shortAvg_verySlow_sctx q.env q.shift htT hSH.char hN1' hP.β_mem
        hP.κ_mem.1.le hC₁L hC₂' hL hk3 hLipS
        (hr k' (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))) hsmall.le (q.Φ t Z₀) hocc' hnear i
      rw [visitTimeR_sctx_eq] at H
      exact H.trans (hbnd_log _ (Real.log_le_log (by norm_num) (by exact_mod_cast hN3)))
    exact ⟨hBiF, hevF, hcardF, hnear, hvis, hfar_row, hslow⟩

