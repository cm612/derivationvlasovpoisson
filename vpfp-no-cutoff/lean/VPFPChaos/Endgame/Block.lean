module

public import VPFPChaos.Endgame.Comparison
public import VPFPChaos.Endgame.Integrand
public import VPFPChaos.Endgame.IidBound
public import VPFPChaos.Endgame.Statements
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

/-! # Block entropy and switching cost (blueprint E5: `comp_block_tv`, `switch_cost`)

`comp_block_of_calA`: for every comparison setting `S` and every `B ≥ 𝒜(T)`, the first `k` comparison paths are at
total variation distance `≤ √(k B/(σ N))` from `P^{⊗k}` (exchangeability, superadditivity of the relative entropy on
`⌊N/k⌋` blocks, `comp_entropy_path`, Pinsker). With `B = C N^e` this gives `C' √(k/N^{1-e})`:
`e = 17/25` is `comp_block_tv`, `e = 2/3` is the block bound of the companion note (`path_bound_part`).

`switch_cost`: the first `k` original paths and the first `k` comparison paths differ only on
`{ζ ≤ T} ∪ ⋃_{i<k} {τ_i ≤ T < ζ}`; the second event has probability `E m(T)/N` by relabelling. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set VPFPChaos.Girsanov
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- The comparison paths are a.e. measurable (they agree a.s. with the measurable version `compPathsM`). -/
theorem compPaths_aemeasurable (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    AEMeasurable (fun p : Sp S.N => fun i => compPaths I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p i) S.P := by
  obtain ⟨Cδ, hCδ⟩ := delta_bounded S
  have hG : Measurable (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p i) :=
    measurable_compPathsM I S.hF (fun u : Config S.N × ℝ => u.1) measurable_fst (delta_measurable S) hCδ
  have hW := S.hW.isProbabilityMeasure
  have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin S.N => S.W), ∀ i : Fin S.N, x i 0 = 0 :=
    ae_all_iff.mpr fun i =>
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin S.N => S.W) i).ae (wiener_ae_zero S.hW))
  have hw : ∀ᵐ p ∂S.P, ∀ i : Fin S.N, p.2 i 0 = 0 :=
    (Measure.quasiMeasurePreserving_snd
      (μ := margin S.fIn S.N) (ν := Measure.pi fun _ : Fin S.N => S.W)).ae h1
  refine hG.aemeasurable.congr ?_
  filter_upwards [hw] with p hp
  exact (compPaths_eq_compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
    S.delta p hp).symm

/-- **The block bound from `𝒜(T) ≤ B`**: exchangeability, superadditivity on `⌊N/k⌋` blocks and Pinsker. -/
theorem comp_block_of_calA (S : CompSetting I α Mα Λ T c Cρ Cℓ) (B : ℝ) (hB : S.calA T ≤ B)
    (k : ℕ) (hk : k ≤ S.N) (hk1 : 1 ≤ k) :
    tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
        (fun u : Config S.N × ℝ => u.1) S.delta p i)))
        (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ Real.sqrt ((k : ℝ) * B / (I.σ * S.N)) := by
  have hW := S.hW.isProbabilityMeasure
  have := S.instProb
  have hνp : IsProbabilityMeasure (onePathLaw I T S.fIn (canonicalField I S.f) S.W) :=
    onePathLaw_isProbabilityMeasure I T S.fIn _ S.W
  have hcomp := compPaths_aemeasurable S
  set Q := S.P.map (fun p : Sp S.N => fun i => compPaths I T (canonicalField I S.f)
    (fun u : Config S.N × ℝ => u.1) S.delta p i) with hQ
  have hQp : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hcomp).2 inferInstance
  set ν := onePathLaw I T S.fIn (canonicalField I S.f) S.W with hν
  have hmeasproj : Measurable (fun (Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase)) (i : Fin k) =>
      Z (Fin.castLE hk i)) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hQk : IsProbabilityMeasure (firstMarginal hk Q) :=
    (Measure.isProbabilityMeasure_map_iff hmeasproj.aemeasurable).2 hQp
  -- blocks
  set n : ℕ := S.N / k with hn
  have hkpos : 0 < k := hk1
  have hnk : n * k ≤ S.N := Nat.div_mul_le_self S.N k
  have hn1 : 1 ≤ n := Nat.div_pos hk hkpos
  have hNlt : S.N < 2 * n * k := by
    have h1 := Nat.div_add_mod S.N k
    have h2 := Nat.mod_lt S.N hkpos
    have h3 : k ≤ n * k := Nat.le_mul_of_pos_left k hn1
    nlinarith
  have hsup := klDiv_marginal_mul_le ν hnk Q (comp_exchangeable S) hk
  have hKL := comp_entropy_path S
  have hKLtop : klDiv Q (Measure.pi fun _ : Fin S.N => ν) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKL
  have hfin : klDiv (firstMarginal hk Q) (Measure.pi fun _ : Fin k => ν) ≠ ⊤ := by
    intro htop
    have h' : klDiv (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i))) (Measure.pi fun _ : Fin k => ν) = ⊤ := htop
    rw [h', ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at hsup
    exact hKLtop (top_le_iff.1 hsup)
  have hpin := tvDist_le_sqrt_klDiv (firstMarginal hk Q) (Measure.pi fun _ : Fin k => ν) hfin
  set b := (klDiv (firstMarginal hk Q) (Measure.pi fun _ : Fin k => ν)).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hσ : 0 < I.σ := I.σ_pos
  have hcalA0 : 0 ≤ S.calA T := S.calA_nonnegative T
  set a : ℝ := S.calA T / (4 * I.σ) with ha
  have ha0 : 0 ≤ a := by positivity
  have hreal : (n : ℝ) * b ≤ a := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsup.trans hKL)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha0] at h1
    exact h1
  have hNpos : (0 : ℝ) < S.N := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
  have hNlt' : (S.N : ℝ) ≤ 2 * n * k := by exact_mod_cast hNlt.le
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hNb : (S.N : ℝ) * b ≤ 2 * k * a := by
    have h1 : (S.N : ℝ) * b ≤ (2 * n * k) * b := mul_le_mul_of_nonneg_right hNlt' hb0
    have h2 : (n * b) * k ≤ a * k := mul_le_mul_of_nonneg_right hreal hkr.le
    nlinarith
  have h2b : 2 * b ≤ (k : ℝ) * B / (I.σ * S.N) := by
    rw [le_div_iff₀ (by positivity)]
    have haσ : 4 * I.σ * a = S.calA T := by rw [ha]; field_simp
    have h1 : 2 * b * (I.σ * S.N) = 2 * I.σ * ((S.N : ℝ) * b) := by ring
    rw [h1]
    have h3 : 2 * I.σ * ((S.N : ℝ) * b) ≤ 2 * I.σ * (2 * k * a) :=
      mul_le_mul_of_nonneg_left hNb (by positivity)
    have h4 : 2 * I.σ * (2 * k * a) = k * S.calA T := by rw [← haσ]; ring
    have h5 : (k : ℝ) * S.calA T ≤ k * B := mul_le_mul_of_nonneg_left hB hkr.le
    linarith
  exact hpin.trans (Real.sqrt_le_sqrt h2b)

section rates

variable (I α Mα Λ T c Cρ Cℓ)

/-- The statement `𝒜(T) ≲ N^e` (`e = 17/25` is `calA_bound`, `e = 2/3` is `calA_bound_note`). -/
def CalABoundStatement (e : ℝ) : Prop :=
  ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → S.calA T ≤ C * (S.N : ℝ) ^ e

/-- The block bound with a power rate: `𝒜(T) ≲ N^e` gives `tvDist ≲ √(k/N^{1-e})`. -/
theorem comp_block_rpow_of (e : ℝ) (h : CalABoundStatement I α Mα Λ T c Cρ Cℓ e) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N → ∀ (k : ℕ) (hk : k ≤ S.N), 1 ≤ k →
      tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i)))
          (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
        ≤ C * Real.sqrt ((k : ℝ) / (S.N : ℝ) ^ (1 - e)) := by
  obtain ⟨C, N0, hC⟩ := h
  refine ⟨Real.sqrt (max C 0 / I.σ), N0, fun S hN k hk hk1 => ?_⟩
  have hσ : 0 < I.σ := I.σ_pos
  have hNpos : (0 : ℝ) < S.N := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
  have hB : S.calA T ≤ max C 0 * (S.N : ℝ) ^ e :=
    (hC S hN).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hNpos.le _))
  refine (comp_block_of_calA S _ hB k hk hk1).trans (le_of_eq ?_)
  have hsub : (S.N : ℝ) ^ (1 - e) = S.N / (S.N : ℝ) ^ e := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  rw [← Real.sqrt_mul (div_nonneg (le_max_right _ _) hσ.le), hsub]
  congr 1
  have : (0 : ℝ) < (S.N : ℝ) ^ e := Real.rpow_pos_of_pos hNpos _
  field_simp

/-- **`comp_block_tv`** of the blueprint, from `calA_bound` in exactly the blueprint form. -/
theorem comp_block_tv_of (h : ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
      S.calA T ≤ C * (S.N : ℝ) ^ (17 / 25 : ℝ)) :
    CompBlockStatement I α Mα Λ T c Cρ Cℓ := by
  have h' := comp_block_rpow_of I α Mα Λ T c Cρ Cℓ (17 / 25 : ℝ) h
  have e : (1 : ℝ) - 17 / 25 = 8 / 25 := by norm_num
  rw [e] at h'
  exact h'

end rates

/-! ## The switching cost -/

/-- **Total variation of two images of one measure**: at most twice the mass of the set where they differ. -/
theorem tvDist_map_le_of_ne {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {F G : γ → δ}
    (μ : Measure γ) [IsProbabilityMeasure μ] (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    tvDist (μ.map F) (μ.map G) ≤ 2 * (μ {p | F p ≠ G p}).toReal := by
  have : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have : IsProbabilityMeasure (μ.map G) := (Measure.isProbabilityMeasure_map_iff hG).2 inferInstance
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.map F) (μ.map G)
  have hv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet] at hv
  have e1 : (μ.map F).real s = μ.real (F ⁻¹' s) := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hF hs.measurableSet]
  have e2 : (μ.map G).real s = μ.real (G ⁻¹' s) := by
    rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hG hs.measurableSet]
  rw [e1, e2] at hv
  have hsub : G ⁻¹' s ⊆ F ⁻¹' s ∪ {p | F p ≠ G p} := by
    intro p hp
    by_cases h : F p = G p
    · left; simp only [Set.mem_preimage] at hp ⊢; rw [h]; exact hp
    · right; exact h
  have h3 : μ (G ⁻¹' s) ≤ μ (F ⁻¹' s) + μ {p | F p ≠ G p} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h3
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h4
  have h5 : μ.real (G ⁻¹' s) ≤ μ.real (F ⁻¹' s) + (μ {p | F p ≠ G p}).toReal := h4
  linarith

/-- On `{T < ζ}`, for a label with `T < τ_i` and agreement `compMap = Z` on `[0,T]`, the original path of label `i`
is the comparison path. -/
theorem pathMap_eq_comp (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) (i : Fin S.N)
    (hζ : (T : ℝ≥0∞) < S.ζ p) (hτ : (T : ℝ≥0∞) < S.tau i p)
    (hg : ∀ s : Set.Icc (0 : ℝ) (T : ℝ), (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p →
      S.compMap s p i = S.Z s.1.toNNReal p i) :
    pathMap I T p.1.1 p.2 i = Sum.inl (compPaths I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p i) := by
  have hl : (T : ℝ≥0∞) < lifetime I p.2 p.1.1 := hζ.trans_le (S.hstop.le_life p)
  unfold pathMap
  rw [dite_eq_left hl]
  congr 1
  refine ContinuousMap.ext fun s => ?_
  have hs0 : 0 ≤ s.1 := s.2.1
  have hsT : s.1.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact s.2.2
  have hsτ : (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p :=
    ((ENNReal.coe_le_coe.mpr hsT).trans hτ.le)
  have hsζ : (s.1.toNNReal : ℝ≥0∞) ≤ S.ζ p := (ENNReal.coe_le_coe.mpr hsT).trans hζ.le
  have h1 : (compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i) s
      = S.compMap s p i := rfl
  change solOf I hl (s : ℝ) i = _
  rw [h1, hg s hsτ]
  unfold CompSetting.Z
  rw [min_eq_left hsζ, ENNReal.toNNReal_coe, solAt_eq_solOf I hl hsT, Real.coe_toNNReal _ hs0]

/-- The event `{τ_j ≤ T < ζ}`. -/
def switchSet (S : CompSetting I α Mα Λ T c Cρ Cℓ) (j : Fin S.N) : Set (Sp S.N) :=
  {p | S.tau j p ≤ (T : ℝ≥0∞) ∧ (T : ℝ≥0∞) < S.ζ p}

theorem measurableSet_switchSet (S : CompSetting I α Mα Λ T c Cρ Cℓ) (j : Fin S.N) :
    MeasurableSet (switchSet S j) := by
  have h1 : Measurable (S.tau j) := measurable_stopTime' (tau_isStopTime S j)
  exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const S.hstop.meas)

/-- Relabelling: `P(τ_j ≤ T < ζ)` does not depend on `j`. -/
theorem P_switchSet_eq (S : CompSetting I α Mα Λ T c Cρ Cℓ) (i j : Fin S.N) :
    S.P (switchSet S i) = S.P (switchSet S j) := by
  let σ : Equiv.Perm (Fin S.N) := Equiv.swap i j
  have hσ : σ j = i := Equiv.swap_apply_right i j
  have hpre : permSp σ ⁻¹' switchSet S j = switchSet S i := by
    ext p
    simp only [switchSet, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [CompSetting.tau_perm S σ p j, S.hstop.symm σ p, hσ]
  have h := P_permSp_map S σ
  calc S.P (switchSet S i) = S.P (permSp σ ⁻¹' switchSet S j) := by rw [hpre]
    _ = (S.P.map (permSp σ)) (switchSet S j) :=
        (Measure.map_apply (measurable_permSp S.N σ) (measurableSet_switchSet S j)).symm
    _ = S.P (switchSet S j) := by rw [h]

open Classical in
/-- `m(T) = ∑_j 1_{τ_j ≤ T < ζ}`. -/
theorem mAct_eq_sum (S : CompSetting I α Mα Λ T c Cρ Cℓ) (p : Sp S.N) :
    (S.mAct T p : ℝ≥0∞) = ∑ j : Fin S.N, (switchSet S j).indicator 1 p := by
  by_cases hζ : (T : ℝ≥0∞) < S.ζ p
  · have h1 : ∀ j : Fin S.N, (switchSet S j).indicator (1 : Sp S.N → ℝ≥0∞) p =
        if S.tau j p ≤ (T : ℝ≥0∞) then 1 else 0 := by
      intro j
      by_cases h : S.tau j p ≤ (T : ℝ≥0∞)
      · rw [Set.indicator_of_mem (show p ∈ switchSet S j from ⟨h, hζ⟩), ite_eq_left h]; rfl
      · rw [Set.indicator_of_notMem (show p ∉ switchSet S j from fun hh => h hh.1), ite_eq_right h]
    simp only [h1]
    rw [Finset.sum_boole]
    unfold CompSetting.mAct CompSetting.Iact
    rw [ite_eq_left hζ, ite_eq_left hζ]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin S.N)))
      (fun j => (T : ℝ≥0∞) < S.tau j p)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hneg : (Finset.univ.filter (fun j : Fin S.N => ¬ (T : ℝ≥0∞) < S.tau j p)) =
        Finset.univ.filter (fun j : Fin S.N => S.tau j p ≤ (T : ℝ≥0∞)) := by
      ext j; simp
    rw [hneg] at hc
    have : S.N - (Finset.univ.filter (fun j : Fin S.N => (T : ℝ≥0∞) < S.tau j p)).card =
        (Finset.univ.filter (fun j : Fin S.N => S.tau j p ≤ (T : ℝ≥0∞))).card := by omega
    rw [this]
  · unfold CompSetting.mAct
    rw [ite_eq_right hζ]
    simp only [Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Set.indicator_of_notMem (fun hh : p ∈ switchSet S j => hζ hh.2) _

/-- `E m(T) = N · P(τ_i ≤ T < ζ)`, for every label `i`. -/
theorem lintegral_mAct_eq (S : CompSetting I α Mα Λ T c Cρ Cℓ) (i : Fin S.N) :
    ∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P = (S.N : ℝ≥0∞) * S.P (switchSet S i) := by
  have hm : ∀ j : Fin S.N, Measurable ((switchSet S j).indicator (1 : Sp S.N → ℝ≥0∞)) :=
    fun j => measurable_one.indicator (measurableSet_switchSet S j)
  simp_rw [mAct_eq_sum S]
  rw [lintegral_finsetSum _ fun j _ => hm j]
  have : ∀ j : Fin S.N, ∫⁻ p, (switchSet S j).indicator (1 : Sp S.N → ℝ≥0∞) p ∂S.P = S.P (switchSet S i) := by
    intro j
    rw [lintegral_indicator_one (measurableSet_switchSet S j), P_switchSet_eq S j i]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Switching cost** for every comparison setting and every `k`. -/
theorem switch_cost_all (S : CompSetting I α Mα Λ T c Cρ Cℓ) (k : ℕ) (hk : k ≤ S.N) :
    tvDist (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)))
        ((firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
          (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)))
      ≤ 2 * ((S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal + k * (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal / S.N) := by
  have hW := S.hW.isProbabilityMeasure
  have := S.instProb
  have hpm : AEMeasurable (fun p : Sp S.N => pathMap I T p.1.1 p.2) S.P :=
    pathMapSp_aemeasurable I T S.fIn S.W S.hW
  have hcomp := compPaths_aemeasurable S
  have hproj1 : Measurable (fun (Z : Fin S.N → CemPath T) (i : Fin k) => Z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hproj2 : Measurable (fun (Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase)) (i : Fin k) =>
      Z (Fin.castLE hk i)) := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hinl : Measurable (fun (Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase)) i => (Sum.inl (Z i) : CemPath T)) :=
    measurable_pi_iff.2 fun i => measurable_inl.comp (measurable_pi_apply i)
  set Fk : Sp S.N → (Fin k → CemPath T) := fun p i => pathMap I T p.1.1 p.2 (Fin.castLE hk i) with hFk
  set Gk : Sp S.N → (Fin k → CemPath T) := fun p i =>
    (Sum.inl (compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p (Fin.castLE hk i)) : CemPath T)
    with hGk
  have hFa : AEMeasurable Fk S.P := hproj1.comp_aemeasurable hpm
  have hGa : AEMeasurable Gk S.P := hinl.comp_aemeasurable (hproj2.comp_aemeasurable hcomp)
  have hL : firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)) = S.P.map Fk := by
    unfold firstMarginal
    exact AEMeasurable.map_map_of_aemeasurable hproj1.aemeasurable hpm
  have hR : (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
          (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T))
      = S.P.map Gk := by
    unfold firstMarginal
    rw [AEMeasurable.map_map_of_aemeasurable hproj2.aemeasurable hcomp]
    exact AEMeasurable.map_map_of_aemeasurable hinl.aemeasurable (hproj2.comp_aemeasurable hcomp)
  rw [hL, hR]
  refine (tvDist_map_le_of_ne S.P hFa hGa).trans ?_
  -- the set where they differ
  have hnull : S.P {p | ¬ ∀ (i : Fin S.N) (s : Set.Icc (0 : ℝ) (T : ℝ)),
      (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i} = 0 :=
    ae_iff.1 (comp_eq_original S)
  have hsub : {p | Fk p ≠ Gk p} ⊆ {p | S.ζ p ≤ (T : ℝ≥0∞)} ∪ (⋃ i : Fin k, switchSet S (Fin.castLE hk i)) ∪
      {p | ¬ ∀ (i : Fin S.N) (s : Set.Icc (0 : ℝ) (T : ℝ)),
        (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i} := by
    intro p hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hcon
    obtain ⟨⟨hA, hB⟩, hg⟩ := hcon
    refine hp (funext fun i => ?_)
    have hζ : (T : ℝ≥0∞) < S.ζ p := not_le.1 hA
    have hτ : (T : ℝ≥0∞) < S.tau (Fin.castLE hk i) p := by
      by_contra h
      exact hB i ⟨not_lt.1 h, hζ⟩
    exact pathMap_eq_comp S p (Fin.castLE hk i) hζ hτ (hg _)
  have hP : S.P {p | Fk p ≠ Gk p} ≤ S.P {p | S.ζ p ≤ (T : ℝ≥0∞)} +
      (k : ℝ≥0∞) * S.P (switchSet S ⟨0, by have := S.hN; omega⟩) := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    rw [hnull, add_zero]
    have hU : S.P (⋃ i : Fin k, switchSet S (Fin.castLE hk i)) ≤
        (k : ℝ≥0∞) * S.P (switchSet S ⟨0, by have := S.hN; omega⟩) := by
      refine (measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)
      simp only [P_switchSet_eq S _ ⟨0, by have := S.hN; omega⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    exact (measure_union_le _ _).trans (add_le_add le_rfl hU)
  have hfin1 : S.P {p | S.ζ p ≤ (T : ℝ≥0∞)} ≠ ⊤ := measure_ne_top _ _
  have hfin2 : S.P (switchSet S ⟨0, by have := S.hN; omega⟩) ≠ ⊤ := measure_ne_top _ _
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hfin2⟩) hP
  rw [ENNReal.toReal_add hfin1 (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hfin2),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
  have hm := lintegral_mAct_eq S ⟨0, by have := S.hN; omega⟩
  have hNpos : (0 : ℝ) < S.N := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
  have hm' : (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal =
      (S.N : ℝ) * (S.P (switchSet S ⟨0, by have := S.hN; omega⟩)).toReal := by
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hm']
  have : (k : ℝ) * ((S.N : ℝ) * (S.P (switchSet S ⟨0, by have := S.hN; omega⟩)).toReal) / S.N =
      k * (S.P (switchSet S ⟨0, by have := S.hN; omega⟩)).toReal := by
    field_simp
  rw [this]
  linarith

/-- **`switch_cost`** of the blueprint (the constants are not needed). -/
theorem switch_cost : SwitchCostStatement I α Mα Λ T c Cρ Cℓ :=
  ⟨0, 0, fun S _ k hk => switch_cost_all S k hk⟩

end VPFPChaos.Endgame
