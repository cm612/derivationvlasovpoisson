module
public import ThermalChaos.Stop.SmoothEnergy
public import ThermalChaos.Stop.Flux
public import ThermalChaos.Stop.Work
public import ThermalChaos.Stop.Definition
public import ThermalChaos.Stop.Shared.Arithmetic

/-! Gate E2b, ST-8.  Assembly of `loss_explicit` (TeX L698-701, "adding the bounds, including the initial loss").
`R_exit` and `initial_failure` are statements of `Stop/Loss.lean`, the file of `loss_explicit` itself, so they
enter as explicit hypotheses (their exact frozen statements).  All other ingredients are imported statements. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem measure_union6_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (A B C D E F : Set α)
    {a b c d e f : ℝ≥0∞} (ha : μ A ≤ a) (hb : μ B ≤ b) (hc : μ C ≤ c) (hd : μ D ≤ d) (he : μ E ≤ e)
    (hf : μ F ≤ f) : μ (A ∪ B ∪ C ∪ D ∪ E ∪ F) ≤ a + b + c + d + e + f :=
  (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ha hb)) hc)) hd)) he)) hf)

/-- `{τ_M ≤ T} ⊆ {¬InitGood} ∪ (five exits)` (stopTime_facts 5). -/
theorem stop_le_subset (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ)
    (N : ℕ) (hN : 2 ≤ N) (M A T : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T) :
    {Z | stopTime g s a ρ M A Z ≤ ENNReal.ofReal T} ⊆
      {Z | ¬ InitGood g a ρ M Z} ∪
      exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|) ∪
      exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) ∪
      exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y)) := by
  intro Z hZ
  by_cases hI : InitGood g a ρ M Z
  · have hfin : stopTime g s a ρ M A Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
    obtain ⟨t, ht0, hτ, hsv, hse⟩ :=
      (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN A hA).2.2.2.2.2 M Z hI hfin
    have htT : t ≤ T := by
      have hZ' : stopTime g s a ρ M A Z ≤ ENNReal.ofReal T := hZ
      rw [hτ] at hZ'; exact (ENNReal.ofReal_le_ofReal_iff hT).1 hZ'
    have hex : ∀ c : ℝ → Config g N → Prop, c t (liveFlow g s t Z) →
        Z ∈ exitEvent g s a ρ M A T N c := fun c hc => ⟨hI, t, ht0, htT, hτ, hsv, hc⟩
    rcases hse with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hex _ h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hex (fun _ Y => 100 ≤ Rval g a (configPos Y)) h))))
    · exact Or.inl (Or.inl (Or.inr (hex (fun _ Y => TwoClosePairs g (configPos Y)) h)))
    · exact Or.inl (Or.inr (hex (fun _ Y => LowEnergy g s Y) h))
    · exact Or.inr (hex (fun _ Y => CloseReach g (configPos Y)) h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hI))))

/-- ST-8 assembly of `loss_explicit`.  Hypotheses `hR` (frozen `R_exit`) and `hI` (frozen `initial_failure`,
with the same parameters) are the statements of `Stop/Loss.lean`. -/
theorem loss_explicit_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a)
    (hR : ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N
            (fun _ Y => 100 ≤ Rval g a (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T / N))
    (hI : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N {Z | ¬ InitGood g a ρ M Z} ≤
          ENNReal.ofReal (C * Real.exp (-c * M) + C / N)) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ A : ℝ, A₀ ≤ A → LongLossEstimate g s β Cρ a A := by
  obtain ⟨A₁, c₁, hA₁, hc₁, hL⟩ := L_exit g hg s β Cρ a hβ hCρ hrow
  refine ⟨max A₁ 1, le_max_of_le_right (by norm_num), fun A hA => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA0 : 0 ≤ A := le_trans (by norm_num) (le_trans (le_max_right _ _) hA)
  obtain ⟨C₁, hC₁, N₁, hL1⟩ := hL A hA1
  obtain ⟨C₂, hC₂, N₂, hR'⟩ := hR A hA0
  obtain ⟨C₃, hC₃, N₃, hP⟩ := twoPairs_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨C₄, hC₄, N₄, hLo⟩ := lowEnergy_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨C₅, hC₅, N₅, hCl⟩ := closeReach_exit g hg s β Cρ a hβ hCρ hrow A hA0
  obtain ⟨c₆, C₆, hc₆, hC₆, N₆, hI'⟩ := hI
  set Cs := C₁ + C₂ + C₃ + C₄ + C₅ + C₆ with hCs
  have hCs0 : 0 < Cs := by positivity
  refine ⟨min c₁ c₆, 6 * Cs, lt_min hc₁ hc₆, by positivity,
    max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn1 : N₁ ≤ N := by omega
  have hn2 : N₂ ≤ N := by omega
  have hn3 : N₃ ≤ N := by omega
  have hn4 : N₄ ≤ N := by omega
  have hn5 : N₅ ≤ N := by omega
  have hn6 : N₆ ≤ N := by omega
  have hsub := stop_le_subset g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density N hN2 M A T hA0 hT
  have b1 := hL1 T hT ρ heq N hn1 hN2 M hM
  have b2 := hR' T hT ρ heq N hn2 hN2 M hM
  have b3 := hP T hT ρ heq N hn3 hN2 M hM
  have b4 := hLo T hT ρ heq N hn4 hN2 M hM
  have b5 := hCl T hT ρ heq N hn5 hN2 M hM
  have b6 := hI' ρ heq.density N hn6 hN2 M hM
  rw [mul_assoc, N4q5 N hN2, ← div_eq_mul_inv] at b3
  have hM0 : 0 ≤ M := by linarith
  have w1 : 0 ≤ timeWeight C₁ M A T := le_trans hC₁.le (tw_ge hC₁.le hM0 hT)
  have w2 : 0 ≤ timeWeight C₂ M A T := le_trans hC₂.le (tw_ge hC₂.le hM0 hT)
  have w3 : 0 ≤ timeWeight C₃ M A T := le_trans hC₃.le (tw_ge hC₃.le hM0 hT)
  have w4 : 0 ≤ timeWeight C₄ M A T := le_trans hC₄.le (tw_ge hC₄.le hM0 hT)
  have w5 : 0 ≤ timeWeight C₅ M A T := le_trans hC₅.le (tw_ge hC₅.le hM0 hT)
  have w6 : 0 ≤ timeWeight C₆ M A T := le_trans hC₆.le (tw_ge hC₆.le hM0 hT)
  have hNinv : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have x0 : 0 ≤ C₆ * Real.exp (-c₆ * M) + C₆ / N := by positivity
  have x1 : 0 ≤ C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N := by positivity
  have x2 : 0 ≤ timeWeight C₂ M A T / N := by positivity
  have x3 : 0 ≤ timeWeight C₃ M A T / N := by positivity
  have x4 : 0 ≤ timeWeight C₄ M A T / N := by positivity
  have x5 : 0 ≤ timeWeight C₅ M A T / N := by positivity
  have hU : initialLaw g β ρ N ({Z | ¬ InitGood g a ρ M Z} ∪
      exitEvent g s a ρ M A T N (fun t Y => Kfun M A t ≤ |Lval g a ρ (configPos Y)|) ∪
      exitEvent g s a ρ M A T N (fun _ Y => 100 ≤ Rval g a (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)) ∪
      exitEvent g s a ρ M A T N (fun _ Y => LowEnergy g s Y) ∪
      exitEvent g s a ρ M A T N (fun _ Y => CloseReach g (configPos Y))) ≤
      ENNReal.ofReal (C₆ * Real.exp (-c₆ * M) + C₆ / N) +
      ENNReal.ofReal (C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N) +
      ENNReal.ofReal (timeWeight C₂ M A T / N) + ENNReal.ofReal (timeWeight C₃ M A T / N) +
      ENNReal.ofReal (timeWeight C₄ M A T / N) + ENNReal.ofReal (timeWeight C₅ M A T / N) := by
    exact measure_union6_le _ _ _ _ _ _ _ b6 b1 b2 b3 b4 b5
  refine (measure_mono hsub).trans (hU.trans ?_)
  rw [← ENNReal.ofReal_add x0 x1, ← ENNReal.ofReal_add (add_nonneg x0 x1) x2,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg x0 x1) x2) x3,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg x0 x1) x2) x3) x4,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg x0 x1) x2) x3) x4) x5]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc1 : Real.exp (-c₁ * M) ≤ Real.exp (-(min c₁ c₆) * M) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₆])
  have hc6 : Real.exp (-c₆ * M) ≤ Real.exp (-(min c₁ c₆) * M) :=
    Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₆])
  have hE := Real.exp_pos (-(min c₁ c₆) * M)
  have t1 : timeWeight C₁ M A T ≤ timeWeight Cs M A T := tw_mono hC₁.le (by linarith) hM0 hT
  have t2 : timeWeight C₂ M A T ≤ timeWeight Cs M A T := tw_mono hC₂.le (by linarith) hM0 hT
  have t3 : timeWeight C₃ M A T ≤ timeWeight Cs M A T := tw_mono hC₃.le (by linarith) hM0 hT
  have t4 : timeWeight C₄ M A T ≤ timeWeight Cs M A T := tw_mono hC₄.le (by linarith) hM0 hT
  have t5 : timeWeight C₅ M A T ≤ timeWeight Cs M A T := tw_mono hC₅.le (by linarith) hM0 hT
  have t6 : timeWeight C₆ M A T ≤ timeWeight Cs M A T := tw_mono hC₆.le (by linarith) hM0 hT
  have hsc := tw_scale (k := 6) (C := Cs) (M := M) (A := A) (T := T) (by norm_num) hCs0.le hM0 hT
  have c6 : C₆ ≤ timeWeight C₆ M A T := tw_ge hC₆.le hM0 hT
  have e1 : (C₆ * Real.exp (-c₆ * M) + C₆ / N) + (C₁ * Real.exp (-c₁ * M) + timeWeight C₁ M A T / N) +
      timeWeight C₂ M A T / N + timeWeight C₃ M A T / N + timeWeight C₄ M A T / N +
      timeWeight C₅ M A T / N =
      (C₆ * Real.exp (-c₆ * M) + C₁ * Real.exp (-c₁ * M)) +
      (timeWeight C₁ M A T + timeWeight C₂ M A T + timeWeight C₃ M A T + timeWeight C₄ M A T +
        timeWeight C₅ M A T + C₆) / N := by ring
  rw [e1]
  have f1 : C₆ * Real.exp (-c₆ * M) + C₁ * Real.exp (-c₁ * M) ≤ 6 * Cs * Real.exp (-(min c₁ c₆) * M) := by
    have : C₆ * Real.exp (-c₆ * M) ≤ C₆ * Real.exp (-(min c₁ c₆) * M) := by gcongr
    have : C₁ * Real.exp (-c₁ * M) ≤ C₁ * Real.exp (-(min c₁ c₆) * M) := by gcongr
    nlinarith
  have f2 : (timeWeight C₁ M A T + timeWeight C₂ M A T + timeWeight C₃ M A T + timeWeight C₄ M A T +
        timeWeight C₅ M A T + C₆) / N ≤ timeWeight (6 * Cs) M A T / N := by
    gcongr
    linarith
  linarith

end ThermalChaos.StopProofs
