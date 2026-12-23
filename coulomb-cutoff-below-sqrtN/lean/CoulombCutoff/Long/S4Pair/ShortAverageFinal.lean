module

public import CoulombCutoff.Long.S4Pair.ShortAverageFinalDefs
public import CoulombCutoff.Long.S4Pair.RowgShell

/-!
# rev3 §4.7, `∫ R ≪ p`: the final assembly (node B.4.14)

`shortAverageEventually_of` deduces the stopped estimate from the four statements of
`ShortAverageFinalDefs` (rev3 L1448-1507).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- The final assembly of rev3 §4.7 (L1488-1507). -/
theorem shortAverageEventually_of (HP : ShortAvgPointwiseStatement) (HB : ShortAvgBlockStatement)
    (HE : ShortAvgEventsStatement) (HN : ShortAvgNumericsStatement) : ShortAverageEventually := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  obtain ⟨σn, a, hσn, ha, HN⟩ := HN β hP.β_mem κ hP.κ_mem T hP.T_pos
  obtain ⟨σ₀, hσ₀, HB⟩ := HB ω T β c C₀ κ χ W n fin ϕ Cg hP
  obtain ⟨c₁₀, θ, hc₁₀, hθ, HE⟩ := HE ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb (min σn σ₀)
    (lt_min hσn hσ₀)
  refine ⟨c₁₀, θ, hc₁₀, hθ, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ B Cs D hB hCs hD
  obtain ⟨σ', hσ', hσcap, HE⟩ := HE c₁ hc₁ hc₁le cc hcc hccle σ hσ
  obtain ⟨Cd, Cr, Cv, hCd, hCr, hCv, HB⟩ := HB Cs hCs
  obtain ⟨CΛ', N₁, hcaps⟩ := shortAvg_capsAt ω T β c C₀ κ χ W n fin ϕ Cg hP σ' hσ'
  obtain ⟨_, N₂, hlin⟩ := rowgS_linear ω T β c C₀ κ χ W n fin ϕ Cg hP 1 one_pos
  set CΛ := max CΛ' 0 with hCΛ
  have hCΛ0 : 0 ≤ CΛ := le_max_right _ _
  obtain ⟨CA, Cm, Ca, Co, CP, k, hCA, hCm, hCa, hCo, N₃, HE⟩ :=
    HE B Cs D CΛ Cd Cr hB hCs hD hCΛ0 hCd hCr
  obtain ⟨N₄, HB⟩ := HB CA σ' hCA (hσcap.trans (min_le_right _ _))
  obtain ⟨C, hC, N₅, HN⟩ := HN σ' hσ' (hσcap.trans (min_le_left _ _)) CA CΛ Cm Ca Co Cv k
    hCA hCΛ0 hCm hCa hCo hCv.le
  refine ⟨a, max C (2 * |CP|), ha, max (max N₁ N₂) (max N₃ (max N₄ N₅)), ?_⟩
  intro N hN q
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₄ : N₄ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₅ : N₅ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨hsc, HN⟩ := HN N hN₅
  have hN1 : 1 ≤ N := hsc.one_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL1 : 1 ≤ lScale N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hL0 : 0 < lScale N := zero_lt_one.trans_le hL1
  set p := pLong β κ N with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hL0.le _
  set M := CA * lScale N ^ σ' * M1Long β N with hM
  set Λ := CΛ * lScale N ^ σ' with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set h := lScale N ^ (-(13 : ℝ)) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  set As := Co * Real.log N with hAs
  have hAs0 : 0 ≤ As := mul_nonneg hCo (Real.log_nonneg (by exact_mod_cast hN1))
  set Q := CA * lScale N ^ σ' * p with hQ
  have hQ0 : 0 ≤ Q := by positivity
  obtain ⟨F, E, hEm, hF, hEb, hgood⟩ := HE N hN₃ q
  set K := Finset.range (shellCountLong β κ N + 1) with hK
  have key := shortAvg_stopped_shell_event (initialLaw fin N) T (shortAvgStop q B Cs)
    (shortAvgCost q) F E (δ := ENNReal.ofReal (2 * Real.exp (-p)))
    (Q := ENNReal.ofReal (C * lScale N ^ (-a) * p)) (ι := Fin N) (jdx := ℕ) (κ := ℕ) ?_
  · -- probability bookkeeping
    have hmono : shortAvgBadEvent q B Cs a (max C (2 * |CP|)) ⊆
        {Z | ∃ ts ∈ Icc (0 : ℝ) T, shortAvgStop q B Cs Z ts ∧
          ENNReal.ofReal (C * lScale N ^ (-a) * p) <
            ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (shortAvgCost q Z t)} := by
      rw [shortAvgBadEvent_eq_stopped_integral]
      rintro Z ⟨ts, hts, hs, hb⟩
      refine ⟨ts, hts, hs, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hb⟩
      have hLa : 0 ≤ lScale N ^ (-a) := Real.rpow_nonneg hL0.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLa) hp0
    refine (measure_mono hmono).trans (key.trans ((add_le_add hF hEb).trans ?_))
    have hND : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
    have h1 : ENNReal.ofReal (CP * (N : ℝ) ^ (-D)) ≤ ENNReal.ofReal (|CP| * (N : ℝ) ^ (-D)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hND)
    refine (add_le_add h1 h1).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |CP| * (N : ℝ) ^ (-D) + |CP| * (N : ℝ) ^ (-D) = 2 * |CP| * (N : ℝ) ^ (-D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hND
  -- the certificate on one trajectory
  filter_upwards [hgood] with Z₀ hZ₀ hZF ts hts hstop
  obtain ⟨hpoly, hZ₀⟩ := hZ₀
  obtain ⟨hsparse, hgt⟩ := hZ₀ hZF ts hts hstop
  -- good times of block `j`
  set GT : ℝ → Prop := fun t => ShortAvgGoodTime q.env N Cb t Λ M Cm (Co * p) As Q (q.Φ t Z₀)
    (q.tl t (q.Φ t Z₀)) (fun i => q.env.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i)
    (q.good t (q.tl t (q.Φ t Z₀))) with hGT
  set HH : ℕ → Set ℝ := fun j => {t | t ∈ Icc ((j : ℝ) * h) ((j : ℝ) * h + h) ∧ t ∈ Icc (0 : ℝ) ts ∧
    GT t} with hHH
  set Sg : ℕ → Finset (Fin N) := fun j => omitGood (shortAvgBlockVisit
    (shortAvgRefPos q.φ ((j : ℝ) * h)) (2 * h) (Cd * lScale N ^ (11 / 10 : ℝ))
    (Cr * lScale N ^ (-(20 : ℝ)))) (lScale N ^ (1 / 10 : ℝ)) (q.Φ ((j : ℝ) * h) Z₀) with hSg
  set Hv : ℕ → Finset (Fin N) := fun j => if (j : ℝ) * h ≤ ts then (Sg j)ᶜ else ∅ with hHv
  set bi : Fin N → ℝ → ℝ := fun i t => q.env.Bi Cb N t (q.tl t (q.Φ t Z₀)) i with hbi
  set vi : Fin N → ℝ → ℝ := fun i t =>
    ‖q.env.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i‖ with hvi
  set cst : ℕ → Fin N × Fin N → ℝ → ℝ≥0∞ := fun k' pr t =>
    ENNReal.ofReal (shortAvgMediumCost q.env.ctx N Λ (mLong β κ N) (shellScaleLong β N k') t
      (bi pr.1 t) (vi pr.1 t) (q.tl t (q.Φ t Z₀) pr.1) (q.tl t (q.Φ t Z₀) pr.2)) with hcst
  have hclose : ∀ t ∈ Icc (0 : ℝ) ts, ∀ i, phaseDist (q.Φ t Z₀ i) (q.φ t 0 (Z₀ i)) ≤
      Cs * etaScale β N := fun t ht => (hstop t ht).2
  have hblock := fun (j : ℕ) (hj : (j : ℝ) * h ≤ ts) =>
    HB N hN₄ Cb cc c₁ σ q Z₀ ts hts hclose Λ hΛ0 ((j : ℝ) * h) ⟨by positivity, hj⟩
      (HH j) (fun t ht => ⟨ht.1, ht.2.1.2, ht.2.2.near⟩)
  have hε0 : 0 ≤ cutoffScale β N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBi0 : ∀ i t, 0 ≤ bi i t := fun i t => by
    unfold bi PairEnv.Bi AvgCtx.bRow
    exact Finset.sum_nonneg fun k _ =>
      AvgCtx.bPair_nonneg _ hCb.le hε0 N
        (Real.rpow_nonneg hL0.le _) t _ _
  have hmaj : ∀ j : ℕ, ∀ k' : ℕ, ∀ pr : Fin N × Fin N, ∃ major : ℝ → ℝ≥0∞,
      (j : ℝ) * h ≤ ts → k' ≤ shellCountLong β κ N → Measurable major ∧
        (∀ t ∈ HH j, cst k' pr t ≤ major t) ∧
        (∫⁻ t in Icc ((j : ℝ) * h) ((j : ℝ) * h + h), major t) ≤
          ENNReal.ofReal (Cv * Λ / N * (shellScaleLong β N k')⁻¹) := by
    intro j k' pr
    by_cases hj : (j : ℝ) * h ≤ ts ∧ k' ≤ shellCountLong β κ N
    · obtain ⟨mj, h1, h2, h3⟩ := (hblock j hj.1 k' hj.2 pr.1 pr.2).2 (bi pr.1) (vi pr.1)
        (fun t ht => ⟨hBi0 _ t, ht.2.2.Bi_le _, norm_nonneg _,
          ht.2.2.ev_le _⟩)
      exact ⟨mj, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h1 h2 => (hj ⟨h1, h2⟩).elim⟩
  choose mj hmj using hmaj
  have hHvj : ∀ j, (Hv j).Nonempty → (j : ℝ) * h ≤ ts := by
    intro j hj
    by_contra hcon
    simp [hHv, hcon] at hj
  refine ⟨(N : ℝ) ^ k, ENNReal.ofReal (shortAvgPointCost β κ N Λ M Cm (Co * p) As Q),
    shortAvgBlockIndices T h, K, fun j => (j : ℝ) * h, fun j => (j : ℝ) * h + h, Hv, mj,
    fun _ k' => ENNReal.ofReal (Cv * Λ / N * (shellScaleLong β N k')⁻¹), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact measurableSet_Icc.inter (measurable_prodMk_right hEm)
  · intro j _ k' hk' pr hpr
    have hj := hHvj j ⟨pr.1, (Finset.mem_product.1 hpr).1⟩
    exact (hmj j k' pr hj (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk'))).1
  · intro j _ k' hk' pr hpr
    have hj := hHvj j ⟨pr.1, (Finset.mem_product.1 hpr).1⟩
    exact (hmj j k' pr hj (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk'))).2.2
  · -- good times
    filter_upwards [hgt, ae_restrict_mem measurableSet_Icc] with t htg ht htE
    have hG : GT t := htg (fun hE' => htE ⟨ht, hE'⟩)
    obtain ⟨j, hjb, hjt⟩ := shortAvgBlockIndices_cover hh0 (T := T) (t := t)
      ⟨ht.1, ht.2.trans hts.2⟩
    have hjt' : t ∈ Icc ((j : ℝ) * h) ((j : ℝ) * h + h) := by
      refine ⟨hjt.1, hjt.2.trans (le_of_eq (by ring))⟩
    have hjs : (j : ℝ) * h ≤ ts := hjt.1.trans ht.2
    have htH : t ∈ HH j := ⟨hjt', ht, hG⟩
    refine ⟨j, hjb, hjt', ?_⟩
    obtain ⟨_, hsp1, hsp2⟩ := hsparse j hjb hjs
    set Zb := q.Φ ((j : ℝ) * h) Z₀ with hZb
    set Kb : Fin N → Fin N → ℝ := fun i i' => shortAvgBlockVisit
      (shortAvgRefPos q.φ ((j : ℝ) * h)) (2 * h) (Cd * lScale N ^ (11 / 10 : ℝ))
      (Cr * lScale N ^ (-(20 : ℝ))) (Zb i) (Zb i') with hKb
    have hpt := HP q.env N Cb t Λ M Cm (Co * p) As Q (q.Φ t Z₀) (q.tl t (q.Φ t Z₀))
      (fun i => q.env.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i) (Sg j)
      (q.good t (q.tl t (q.Φ t Z₀))) Kb hCb.le hΛ0 hCm (mul_nonneg hCo hp0) hAs0 hQ0 hsc hG
      (hlin q.f q.φ N q.Kε q.ob q.sol hN₂ t ⟨ht.1, ht.2.trans hts.2⟩ (mLong β κ N)
        (Or.inl rfl))
      (fun k' hk' i i' => by
        have := hcaps q.f q.φ N q.Kε q.ob q.sol hN₁ t ⟨ht.1, ht.2.trans hts.2⟩ (mLong β κ N)
          (Or.inl rfl) k' hk' (q.tl t (q.Φ t Z₀) i) (q.tl t (q.Φ t Z₀) i')
        rw [hΛ, hCΛ, max_eq_left this.2]
        exact this.1)
      (fun i i' => (shortAvgBlockVisit_bounds _ _ _ _ _ _).1)
      (fun i i' => shortAvgBlockVisit_symm _ _ _ _ _ _) hsp1 hsp2
      (fun k' hk' i i' _ hmed => by
        have hmem := (hblock j hjs k' hk' i i').1 t htH hmed
        simp only [hKb, shortAvgBlockVisit]
        rw [Set.indicator_of_mem hmem])
    have hHv' : Hv j = (Sg j)ᶜ := by simp [hHv, hjs]
    refine (ENNReal.ofReal_le_ofReal hpt).trans ?_
    have hc0 : ∀ k' i i', 0 ≤ shortAvgMediumCost q.env.ctx N Λ (mLong β κ N)
        (shellScaleLong β N k') t (bi i t) (vi i t) (q.tl t (q.Φ t Z₀) i)
        (q.tl t (q.Φ t Z₀) i') := fun k' i i' =>
      shortAvgMediumCost_nonneg _ hΛ0 (Real.rpow_nonneg hL0.le _)
        (mul_nonneg (by positivity) hε0) (hBi0 i t) (norm_nonneg _) _ _
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rw [hHv', ENNReal.ofReal_sum_of_nonneg
      (fun k' _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => hc0 k' i i')]
    refine Finset.sum_le_sum fun k' hk' => ?_
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun i _ => Finset.sum_nonneg fun i' _ => hc0 k' i i'), Finset.sum_product]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun i' _ => hc0 k' i i')]
    refine (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans
      (Finset.sum_le_sum fun i' _ => ?_)
    exact (hmj j k' (i, i') hjs (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk'))).2.1 t htH
  · exact hpoly
  · -- the budget
    refine HN (fun j => (Hv j).card) (fun j hj => ?_)
    by_cases hjs : (j : ℝ) * h ≤ ts
    · have := (hsparse j hj hjs).1
      have hHj : Hv j = (Sg j)ᶜ := ite_eq_left hjs
      rw [hHj]
      exact this
    · simp only [hHv, hjs, ite_false, Finset.card_empty, Nat.cast_zero]
      positivity

end CoulombCutoff
