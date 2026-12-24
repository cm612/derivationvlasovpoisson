module
public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Variation.SignedTail
public import RepulsiveChaos.Restart.Variation.SignedEvent
public import RepulsiveChaos.Restart.Variation.PositiveTail
public import RepulsiveChaos.Restart.Pure.Lists
public import RepulsiveChaos.Restart.Pure.Good
public import RepulsiveChaos.Restart.Pure.Canon

/-! Section E of the plan `VariationAssemblySplit.lean`: lists, the union bound over colourings and lists,
class events, intersections of `SampleGood` sets, budget bookkeeping. -/

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- (VE1) Number of admissible lists: `#{S | N - |S| ≤ x} ≤ (N+1)^{⌊x⌋}`. -/
theorem lists_card_le (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ x)).card ≤ (N+1)^(⌊x⌋₊) := by
  set m := ⌊x⌋₊ with hm
  have h1 : (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ x)).card ≤
      (Finset.univ.filter (fun T : Finset (Fin N) => T.card ≤ m)).card := by
    apply Finset.card_le_card_of_injOn (fun S => Sᶜ)
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
        Finset.mem_filter] at hS ⊢
      rw [Finset.card_compl, Fintype.card_fin]
      exact (Nat.le_floor_iff hx).2 hS
    · intro S _ T _ h
      simpa using h
  have h2 : (Finset.univ.filter (fun T : Finset (Fin N) => T.card ≤ m)).card ≤
      ∑ l ∈ Finset.range (m+1), N.choose l := by
    have heq : (Finset.univ.filter (fun T : Finset (Fin N) => T.card ≤ m)) =
        (Finset.range (m+1)).biUnion (fun l => Finset.powersetCard l Finset.univ) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h
        exact ⟨T.card, by omega, rfl⟩
      · rintro ⟨l, hl, hT⟩
        omega
    rw [heq]
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h3 : ∑ l ∈ Finset.range (m+1), N.choose l ≤ (N+1)^m := by
    rw [add_pow]
    apply Finset.sum_le_sum
    intro l hl
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hc : 0 < m.choose l := Nat.choose_pos hlm
    calc N.choose l ≤ N^l := Nat.choose_le_pow N l
      _ = N^l * 1^(m-l) * 1 := by simp
      _ ≤ N^l * 1^(m-l) * m.choose l := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hc)
  exact h1.trans (h2.trans h3)

/-- (VE2) Absorption of the union: `(N+1)^{⌊Bud⌋} N^{100} · 2 exp(-N^{θ+η}) ≤ exp(-(a₀+1) N^θ)` for `0 ≤ Bud ≤ Cb L^Kb p`, `N ≥ N₀`. -/
theorem union_absorb (δ η a₀ Cb : ℝ) (Kb : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) (hCb : 0 ≤ Cb) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Bud : ℝ, 0 ≤ Bud → Bud ≤ Cb*logScale N^Kb*likelihoodScale δ N →
      (((N:ℝ)+1)^(⌊Bud⌋₊))*(N:ℝ)^100*(2*Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) ≤
        Real.exp (-(a₀+1)*(N:ℝ)^(1/6-δ/8)) := by
  obtain ⟨N₁, hN₁⟩ := polylog_le_rpow η (Cb + |a₀| + 102) (by positivity) (Kb+1) (by positivity)
  refine ⟨max N₁ 2, fun N hN Bud hBud0 hBudU => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2r : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hW := hN₁ N hN1
  have hBudU' : Bud ≤ Cb * logScale N ^ Kb * (N:ℝ)^(1/6-δ/8) := hBudU
  have hθ : 0 ≤ 1/6 - δ/8 := by linarith
  have hp1 : (1:ℝ) ≤ (N:ℝ)^(1/6-δ/8) := Real.one_le_rpow (by linarith) hθ
  have hLe : Real.exp (logScale N) = 2*N := by
    rw [logScale, Real.exp_log (by positivity)]
  have hL1 : (1:ℝ) ≤ logScale N := by
    have h4 : Real.exp 1 ≤ 2*(N:ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    show (1:ℝ) ≤ Real.log (2*N)
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2*N) := Real.log_le_log (Real.exp_pos 1) h4
  obtain ⟨L, hL⟩ : ∃ L, logScale N = L := ⟨_, rfl⟩
  rw [hL] at hW hBudU' hLe hL1
  have hT : 1 ≤ L^(Kb+1) := one_le_pow₀ hL1
  have hLT : L ≤ L^(Kb+1) := by
    calc L = L^1 := (pow_one L).symm
      _ ≤ L^(Kb+1) := pow_le_pow_right₀ hL1 (by omega)
  have hX : (N:ℝ)^((1/6-δ/8)+η) = (N:ℝ)^(1/6-δ/8) * (N:ℝ)^η := Real.rpow_add hNpos _ _
  have hNa : (N:ℝ)+1 ≤ Real.exp L := by rw [hLe]; linarith
  have hNb : (N:ℝ) ≤ Real.exp L := by rw [hLe]; linarith
  have hA : ((N:ℝ)+1)^⌊Bud⌋₊ ≤ Real.exp (⌊Bud⌋₊ * L) := by
    calc ((N:ℝ)+1)^⌊Bud⌋₊ ≤ (Real.exp L)^⌊Bud⌋₊ := pow_le_pow_left₀ (by positivity) hNa _
      _ = Real.exp (⌊Bud⌋₊ * L) := (Real.exp_natCast_mul _ _).symm
  have hB : (N:ℝ)^100 ≤ Real.exp (100 * L) := by
    have h := Real.exp_natCast_mul 100 L
    push_cast at h
    rw [h]
    exact pow_le_pow_left₀ hNpos.le hNb 100
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have hM : (⌊Bud⌋₊:ℝ) ≤ Bud := Nat.floor_le hBud0
  have hML : (⌊Bud⌋₊:ℝ) * L ≤ Cb * L^(Kb+1) * (N:ℝ)^(1/6-δ/8) := by
    have h5 : (⌊Bud⌋₊:ℝ) ≤ Cb * L^Kb * (N:ℝ)^(1/6-δ/8) := hM.trans hBudU'
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : (0:ℝ) ≤ L)
    calc (⌊Bud⌋₊:ℝ) * L ≤ Cb * L^Kb * (N:ℝ)^(1/6-δ/8) * L := h6
      _ = Cb * L^(Kb+1) * (N:ℝ)^(1/6-δ/8) := by ring
  have hkey : Cb * L^(Kb+1) * (N:ℝ)^(1/6-δ/8) + 100 * L + 1 + (a₀+1) * (N:ℝ)^(1/6-δ/8) ≤
      (N:ℝ)^(1/6-δ/8) * (N:ℝ)^η := by
    have hW' : (N:ℝ)^(1/6-δ/8) * ((Cb + |a₀| + 102) * L^(Kb+1)) ≤ (N:ℝ)^(1/6-δ/8) * (N:ℝ)^η :=
      mul_le_mul_of_nonneg_left hW (by linarith)
    have hp0 : (0:ℝ) ≤ (N:ℝ)^(1/6-δ/8) := by linarith
    have hT1 : (0:ℝ) ≤ L^(Kb+1) - 1 := by linarith
    have hp1' : (0:ℝ) ≤ (N:ℝ)^(1/6-δ/8) - 1 := by linarith
    have hLT' : (0:ℝ) ≤ L^(Kb+1) - L := by linarith
    have ha : a₀ ≤ |a₀| := le_abs_self a₀
    have hA0 : (0:ℝ) ≤ |a₀| := abs_nonneg a₀
    nlinarith [mul_nonneg hp0 hT1, mul_nonneg hT1 hp1', mul_nonneg (mul_nonneg hA0 hp0) hT1,
      mul_nonneg hA0 hp0, mul_nonneg hT1 (by linarith : (0:ℝ) ≤ L^(Kb+1))]
  have hfin : ((N:ℝ)+1)^⌊Bud⌋₊ * (N:ℝ)^100 * (2*Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) ≤
      Real.exp (⌊Bud⌋₊ * L) * Real.exp (100*L) * (Real.exp 1 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) := by
    apply mul_le_mul (mul_le_mul hA hB (by positivity) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity)
    positivity
  have hexp : Real.exp (⌊Bud⌋₊ * L) * Real.exp (100*L) * (Real.exp 1 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) =
      Real.exp (⌊Bud⌋₊ * L + 100*L + 1 + -1*(N:ℝ)^((1/6-δ/8)+η)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexp2 : Real.exp (⌊Bud⌋₊ * L + 100*L + 1 + -1*(N:ℝ)^((1/6-δ/8)+η)) ≤
      Real.exp (-(a₀+1)*(N:ℝ)^(1/6-δ/8)) := by
    apply Real.exp_le_exp.2
    rw [hX]
    linarith
  exact hfin.trans (hexp ▸ hexp2)

/-- (VE3) The union over colourings and lists for the tests VT5 and VT6. -/
theorem colour_tail_union (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (γ : ℝ) (hγ : 0 < γ) :
    ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∀ (a₀ Cb : ℝ) (Kb : ℕ), 0 < a₀ → 0 ≤ Cb → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) → (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (M' : Phase → Phase → ℝ → ℝ), Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2) →
      (∀ z z' s, 0 ≤ M' z z' s) → (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (cF : (Fin N → Bool) → Config N → Fin N → Phase),
      (∀ κ Z Z' i, (∀ k ∈ colourT κ, Z k = Z' k) → cF κ Z i = cF κ Z' i) →
      (∀ κ, Measurable (fun p : Config N × Fin N => cF κ p.1 p.2)) →
    ∀ (wF : (Fin N → Bool) → Config N → Fin N → ℝ),
      (∀ κ Z Z' i, (∀ k ∈ colourT κ, Z k = Z' k) → wF κ Z i = wF κ Z' i) →
      (∀ κ, Measurable (fun p : Config N × Fin N => wF κ p.1 p.2)) →
    ∀ Bud : ℝ, 0 ≤ Bud → Bud ≤ Cb*logScale N^Kb*likelihoodScale δ N →
    ∃ G : Set (Config N), SampleGood δ (a₀+1) 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Z ∈ G,
      ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Bud →
        ((Finset.univ.filter (fun κ : Fin N → Bool =>
          Z ∈ sigEvent δ γ η₅ μ g (cF κ) κ S ∨ Z ∈ posEvent δ γ η₆ μ M' (wF κ) κ S)).card : ℝ) <
          (N:ℝ)^(-100:ℤ)*2^N := by
  obtain ⟨η₅, hη₅, N₅, hN₅⟩ := signed_colour_tail δ hδ hδ' 1 γ one_pos hγ
  obtain ⟨η₆, hη₆, N₆, hN₆⟩ := positive_colour_tail δ hδ hδ' 1 γ one_pos hγ
  refine ⟨η₅, η₆, hη₅, hη₆, fun a₀ Cb Kb ha₀ hCb => ?_⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min η₅ η₆ := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hηdef]; exact lt_min hη₅ hη₆
  have hη5 : η ≤ η₅ := by rw [hηdef]; exact min_le_left _ _
  have hη6 : η ≤ η₆ := by rw [hηdef]; exact min_le_right _ _
  obtain ⟨N₇, hN₇⟩ := union_absorb δ η a₀ Cb Kb hδ hδ' hηpos hCb
  refine ⟨max (max N₅ N₆) (max N₇ 1), ?_⟩
  intro N hN μ _ g hg hgb hg0 M' hM' hM0 hMint cF hcF hcFm wF hwF hwFm Bud hBud0 hBudU
  have hN' := hN
  simp only [max_le_iff] at hN'
  obtain ⟨⟨hN5, hN6⟩, hN7, hN1'⟩ := hN'
  have hN1 : 1 ≤ N := hN1'
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hdisj : ∀ κ : Fin N → Bool, Disjoint (colourT κ) (colourF κ) := by
    intro κ
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [colourT, colourF, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    simp [hi] at hj
  have hsig : ∀ κ S, (Measure.pi fun _ : Fin N => μ) (sigEvent δ γ η₅ μ g (cF κ) κ S) ≤
      ENNReal.ofReal (Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₅))) :=
    fun κ S => hN₅ N hN5 μ g hg hgb hg0 (colourT κ) (colourF κ) S (hdisj κ) (cF κ) (hcF κ) (hcFm κ)
  have hpos : ∀ κ S, (Measure.pi fun _ : Fin N => μ) (posEvent δ γ η₆ μ M' (wF κ) κ S) ≤
      ENNReal.ofReal (Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₆))) :=
    fun κ S => hN₆ N hN6 μ M' hM' hM0 hMint (colourT κ) (colourF κ) S (hdisj κ) (wF κ) (hwF κ) (hwFm κ)
  have hsM : ∀ κ S, MeasurableSet (sigEvent δ γ η₅ μ g (cF κ) κ S) := fun κ S =>
    signed_event_measurable μ g hg hgb (colourT κ) (colourF κ) S (cF κ) (hcFm κ)
      (spacingD N * (N:ℝ)^(-γ)) ((N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2) (spacingD N*(N:ℝ)^((1/6-δ/8)-η₅))
  have hpM : ∀ κ S, MeasurableSet (posEvent δ γ η₆ μ M' (wF κ) κ S) := fun κ S =>
    positive_event_measurable μ M' hM' (colourT κ) (colourF κ) S (wF κ) (hwFm κ)
      (spacingD N * (N:ℝ)^(-γ)) ((N:ℝ)^((1/6-δ/8)-γ)*spacingD N) (spacingD N*(N:ℝ)^((1/6-δ/8)-η₆))
  have hbound5 : Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₅)) ≤ Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η)) := by
    apply Real.exp_le_exp.2
    have : (N:ℝ)^((1/6-δ/8)+η) ≤ (N:ℝ)^((1/6-δ/8)+η₅) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    linarith
  have hbound6 : Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₆)) ≤ Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η)) := by
    apply Real.exp_le_exp.2
    have : (N:ℝ)^((1/6-δ/8)+η) ≤ (N:ℝ)^((1/6-δ/8)+η₆) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    linarith
  have hprob : ∀ κ : Fin N → Bool, ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ Bud),
      (Measure.pi fun _ : Fin N => μ) (sigEvent δ γ η₅ μ g (cF κ) κ S ∪ posEvent δ γ η₆ μ M' (wF κ) κ S) ≤
        ENNReal.ofReal (2 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) := by
    intro κ S _
    calc (Measure.pi fun _ : Fin N => μ) (sigEvent δ γ η₅ μ g (cF κ) κ S ∪ posEvent δ γ η₆ μ M' (wF κ) κ S)
        ≤ (Measure.pi fun _ : Fin N => μ) (sigEvent δ γ η₅ μ g (cF κ) κ S) +
          (Measure.pi fun _ : Fin N => μ) (posEvent δ γ η₆ μ M' (wF κ) κ S) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₅))) +
          ENNReal.ofReal (Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₆))) := add_le_add (hsig κ S) (hpos κ S)
      _ = ENNReal.ofReal (Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₅)) + Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η₆))) :=
          (ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨G, hGmeas, hGμ, hGcard⟩ := colour_lists_union hN1 (Measure.pi fun _ : Fin N => μ)
    (fun κ S => sigEvent δ γ η₅ μ g (cF κ) κ S ∪ posEvent δ γ η₆ μ M' (wF κ) κ S)
    (fun κ S => (hsM κ S).union (hpM κ S))
    (Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ Bud))
    (2 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) (by positivity) hprob
  refine ⟨G, ⟨hGmeas, ?_⟩, ?_⟩
  · refine hGμ.trans (ENNReal.ofReal_le_ofReal ?_)
    have hc : ((Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ Bud)).card : ℝ) ≤
        ((N:ℝ)+1)^⌊Bud⌋₊ := by
      have := lists_card_le N Bud hBud0
      exact_mod_cast this
    have hU := hN₇ N hN7 Bud hBud0 hBudU
    calc ((Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ Bud)).card : ℝ) *
          (N:ℝ)^100 * (2 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η)))
        ≤ ((N:ℝ)+1)^⌊Bud⌋₊ * (N:ℝ)^100 * (2 * Real.exp (-1*(N:ℝ)^((1/6-δ/8)+η))) := by
          gcongr
      _ ≤ Real.exp (-(a₀+1)*(N:ℝ)^(1/6-δ/8)) := hU
      _ = 1 * Real.exp (-(a₀+1) * likelihoodScale δ N) := by
          simp only [likelihoodScale, one_mul]
  · intro Z hZ S hS
    have hSmem : S ∈ Finset.univ.filter (fun S : Finset (Fin N) => ((N-S.card:ℕ):ℝ) ≤ Bud) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS
    have h := hGcard Z hZ S hSmem
    simp only [Set.mem_union] at h
    exact h

/-- (VE4) The class events `(GJ (I_κ))ᶜ` over all colourings (no union over lists): with the single list `∅`. -/
theorem class_events_good (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
      (GJ : Finset (Fin N) → Set (Config N)),
      (∀ J, SampleGood δ (a₀+2) 1 (Measure.pi fun _ : Fin N => μ) (GJ J)) →
      ∃ G : Set (Config N), SampleGood δ (a₀+1) 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Z ∈ G,
        ((Finset.univ.filter (fun κ : Fin N → Bool => Z ∉ GJ (colourT κ))).card : ℝ) < (N:ℝ)^(-100:ℤ)*2^N := by
  obtain ⟨N₁, hN₁⟩ := polylog_le_rpow (1/6-δ/8) 100 (by linarith) 1 (by norm_num)
  refine ⟨max N₁ 1, fun N hN μ _ GJ hGJ => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW := hN₁ N hN1
  rw [pow_one] at hW
  have hNb : (N:ℝ) ≤ Real.exp (logScale N) := by
    rw [logScale, Real.exp_log (by positivity)]
    linarith
  have hpow : (N:ℝ)^100 ≤ Real.exp (likelihoodScale δ N) := by
    calc (N:ℝ)^100 ≤ (Real.exp (logScale N))^100 := pow_le_pow_left₀ hNpos.le hNb 100
      _ = Real.exp (100 * logScale N) := by
          rw [← Real.exp_natCast_mul]
          norm_num
      _ ≤ Real.exp (likelihoodScale δ N) := Real.exp_le_exp.2 (by unfold likelihoodScale; linarith)
  have hε : (0:ℝ) ≤ Real.exp (-(a₀+2)*likelihoodScale δ N) := (Real.exp_pos _).le
  obtain ⟨G, hGmeas, hGμ, hGcard⟩ := colour_lists_union (by omega : 1 ≤ N) (Measure.pi fun _ : Fin N => μ)
    (fun κ _ => (GJ (colourT κ))ᶜ) (fun κ _ => (hGJ (colourT κ)).1.compl) ({∅} : Finset (Finset (Fin N)))
    (Real.exp (-(a₀+2)*likelihoodScale δ N)) hε (by
      intro κ S hS
      rw [Finset.mem_singleton] at hS
      subst hS
      have h := (hGJ (colourT κ)).2
      rw [one_mul] at h
      exact h)
  refine ⟨G, ⟨hGmeas, ?_⟩, ?_⟩
  · refine hGμ.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (({∅} : Finset (Finset (Fin N))).card : ℝ) = 1 := by simp
    calc (({∅} : Finset (Finset (Fin N))).card : ℝ) * (N:ℝ)^100 * Real.exp (-(a₀+2)*likelihoodScale δ N)
        = (N:ℝ)^100 * Real.exp (-(a₀+2)*likelihoodScale δ N) := by rw [hcard, one_mul]
      _ ≤ Real.exp (likelihoodScale δ N) * Real.exp (-(a₀+2)*likelihoodScale δ N) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (-(a₀+1)*likelihoodScale δ N) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ = 1 * Real.exp (-(a₀+1)*likelihoodScale δ N) := (one_mul _).symm
  · intro Z hZ
    have h := hGcard Z hZ ∅ (Finset.mem_singleton_self ∅)
    simpa only [Set.mem_compl_iff] using h

/-- (VE5) Intersection of the six events of the proof: `SampleGood δ (a₀+1) 1` for each of `G₁,…,G₆` gives `SampleGood δ a₀ 1` of the intersection. -/
theorem sampleGood_six (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure (Config N)) (G₁ G₂ G₃ G₄ G₅ G₆ : Set (Config N)),
      SampleGood δ (a₀+1) 1 μ G₁ → SampleGood δ (a₀+1) 1 μ G₂ → SampleGood δ (a₀+1) 1 μ G₃ →
      SampleGood δ (a₀+1) 1 μ G₄ → SampleGood δ (a₀+1) 1 μ G₅ → SampleGood δ (a₀+1) 1 μ G₆ →
      SampleGood δ a₀ 1 μ (G₁ ∩ G₂ ∩ G₃ ∩ G₄ ∩ G₅ ∩ G₆) := by
  obtain ⟨N₁, hN₁⟩ := sampleGood_inter δ (a₀+1) 1 a₀ 1 hδ hδ' one_pos ha₀ (by linarith)
  refine ⟨max N₁ 6, fun N hN μ G₁ G₂ G₃ G₄ G₅ G₆ h1 h2 h3 h4 h5 h6 => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN6 : 6 ≤ N := le_trans (le_max_right _ _) hN
  have key := hN₁ N hN1 μ (Finset.univ : Finset (Fin 6)) ![G₁, G₂, G₃, G₄, G₅, G₆]
    (by rw [Finset.card_univ, Fintype.card_fin, pow_one]; exact hN6)
    (by
      intro k _
      fin_cases k <;> simp [h1, h2, h3, h4, h5, h6])
  convert key using 2
  ext Z
  simp [Set.mem_iInter, Fin.forall_fin_succ, and_assoc]

/-- (VE6) Budget bookkeeping: if `S ⊆ S₀`, `N - |S₀| ≤ x₁` and `|S₀| - |S| ≤ x₂` then `N - |S| ≤ x₁ + x₂`. -/
theorem list_budget {N : ℕ} (S₀ S : Finset (Fin N)) (hS : S ⊆ S₀) (x₁ x₂ : ℝ)
    (h₁ : ((N-S₀.card:ℕ):ℝ) ≤ x₁) (h₂ : ((S₀.card-S.card:ℕ):ℝ) ≤ x₂) :
    ((N-S.card:ℕ):ℝ) ≤ x₁+x₂ := by
  have hle1 : S.card ≤ S₀.card := Finset.card_le_card hS
  have hle2 : S₀.card ≤ N := by
    have := Finset.card_le_univ S₀
    simpa using this
  have hnat : N - S.card = (N - S₀.card) + (S₀.card - S.card) := by omega
  rw [hnat, Nat.cast_add]
  linarith

end RepulsiveChaos.VariationAssembly
