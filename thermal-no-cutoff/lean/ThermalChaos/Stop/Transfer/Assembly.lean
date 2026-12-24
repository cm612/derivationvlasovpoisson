module
public import ThermalChaos.Stop.Definition
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Infra.Flow
public import ThermalChaos.Partition.Split
public import ThermalChaos.Infra.Flow.Sublaw

/-! Gate E2b, block A, A4 (transfer to the stationary product law): proof file for
`transfer_estimate` of `Stop/Transfer.lean`.  Contains the pointwise bound `tf_pointwise`
(plan `harness/blueprint/lean/StopProofs.lean`, TF block) and the assembly `transfer_estimate_proof`.
Helpers are prefixed `tf_`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem tf_sign_abs (s : Sign) : |s.val| = 1 := by
  cases s <;> norm_num [Sign.val]

/-- Pointwise bound of the likelihood factor on `{t < τ_M}` (the heart of A4). -/
theorem tf_pointwise (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t → ∀ Z : Config g N,
        ENNReal.ofReal t < stopTime g s a ρ M A Z →
          InstRestr g s (liveFlow g s t Z) ∧
          likelihoodFactor g s β ρ Z t ≤ C * Real.exp (β * (M + Kfun M A t)) *
            (Pfun g s β a ρ (configPos (liveFlow g s t Z)) *
              Real.exp (s.val * β * Jlive g (liveFlow g s t Z))) := by
  obtain ⟨Cs, hCs, hsplit⟩ := split_decomposition g hg Cρ hCρ
  refine ⟨Real.exp (β * Cs), Real.exp_pos _, fun a ha ha' ρ heq N hN M A hM hA t ht Z hZ => ?_⟩
  have hqpos : 0 < q N := by
    unfold q
    have : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hstF := stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN A hA
  have hLifeF := lifetime_facts g hg s N hN
  -- the initial requirements hold, otherwise the stopping time is `0`
  have hI : InitGood g a ρ M Z := by
    by_contra hI
    unfold stopTime at hZ
    rw [if_neg hI] at hZ
    simp at hZ
  have hlife : ENNReal.ofReal t < lifetime g s Z :=
    lt_of_lt_of_le hZ (hstF.1 M Z)
  have hsurv : survives g s t Z := (hLifeF.2.1 Z t ht).2 hlife
  have hstop : stopTime g s a ρ M A Z = sInf {r | ∃ t' : ℝ, 0 ≤ t' ∧ r = ENNReal.ofReal t' ∧
      survives g s t' Z ∧ StopEvent g s a ρ M A t' (liveFlow g s t' Z)} := by
    unfold stopTime
    rw [if_pos hI]
  have hnotS : ¬ StopEvent g s a ρ M A t (liveFlow g s t Z) := by
    intro hE
    have hmem : ENNReal.ofReal t ∈ {r | ∃ t' : ℝ, 0 ≤ t' ∧ r = ENNReal.ofReal t' ∧
        survives g s t' Z ∧ StopEvent g s a ρ M A t' (liveFlow g s t' Z)} :=
      ⟨t, ht, rfl, hsurv, hE⟩
    have := sInf_le hmem
    rw [← hstop] at this
    exact absurd hZ (not_lt.2 this)
  simp only [StopEvent, not_or, not_le] at hnotS
  obtain ⟨hL, hR, hTC, hLE, hCR⟩ := hnotS
  have hLE' : ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s (liveFlow g s t Z) i j := by
    unfold LowEnergy at hLE
    push_neg at hLE
    exact hLE
  have hCR' : ∀ i j : Fin N, i ≠ j → (q N)^2 < pairDist g (configPos (liveFlow g s t Z)) i j := by
    unfold CloseReach at hCR
    push_neg at hCR
    exact hCR
  have hpd : PosDistinct g (configPos (liveFlow g s t Z)) := by
    intro i j hij
    exact lt_trans (pow_pos hqpos 2) (hCR' i j hij)
  have hinst : InstRestr g s (liveFlow g s t Z) := ⟨hTC, hLE'⟩
  refine ⟨hinst, ?_⟩
  obtain ⟨hB, hJ⟩ := hsplit a ha ha' ρ heq.density N hN (configPos (liveFlow g s t Z)) hpd
  have hBZ : |B g ρ (configPos Z)| ≤ M := hI.1
  have hPY : Pfun g s β a ρ (configPos (liveFlow g s t Z)) =
      Real.exp (s.val * β * Dval g a ρ (configPos (liveFlow g s t Z))) := by
    unfold Pfun
    rw [if_pos hR.le]
  have hsabs := tf_sign_abs s
  set Y := liveFlow g s t Z with hYdef
  set b := B g ρ (configPos Y) with hbdef
  set z := B g ρ (configPos Z) with hzdef
  set L := Lval g a ρ (configPos Y) with hLdef
  set D := Dval g a ρ (configPos Y) with hDdef
  set J := Jval g (configPos Y) with hJdef
  have e1 : |s.val * β * (b - (L + D + J))| ≤ β * Cs := by
    rw [abs_mul, abs_mul, hsabs, abs_of_pos hβ, one_mul]
    exact mul_le_mul_of_nonneg_left hB hβ.le
  have e2 : s.val * β * L ≤ β * Kfun M A t := by
    have h1 : |s.val * β * L| = β * |L| := by
      rw [abs_mul, abs_mul, hsabs, abs_of_pos hβ, one_mul]
    have h2 : s.val * β * L ≤ |s.val * β * L| := le_abs_self _
    rw [h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hL.le hβ.le)
  have e3 : -(s.val * β * z) ≤ β * M := by
    have h1 : |s.val * β * z| = β * |z| := by
      rw [abs_mul, abs_mul, hsabs, abs_of_pos hβ, one_mul]
    have h2 : -(s.val * β * z) ≤ |s.val * β * z| := neg_le_abs _
    rw [h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hBZ hβ.le)
  have hsum : s.val * β * (b - z) = s.val * β * (b - (L + D + J)) + s.val * β * L
      + s.val * β * D + s.val * β * J + -(s.val * β * z) := by ring
  have hexp : s.val * β * (b - z) ≤ β * Cs + β * (M + Kfun M A t) + s.val * β * D + s.val * β * J := by
    have := (abs_le.1 e1).2
    nlinarith
  rw [hPY]
  unfold likelihoodFactor
  show Real.exp (s.val * β * (b - z)) ≤ _
  calc Real.exp (s.val * β * (b - z))
      ≤ Real.exp (β * Cs + β * (M + Kfun M A t) + s.val * β * D + s.val * β * J) :=
        Real.exp_le_exp.2 (by linarith [hexp])
    _ = Real.exp (β * Cs) * Real.exp (β * (M + Kfun M A t)) *
          (Real.exp (s.val * β * D) * Real.exp (s.val * β * J)) := by
        simp only [Real.exp_add]
        ring
    _ = _ := rfl

/-- A4, `eq:transfer` (TeX L537-550): assembly from `sublaw_density`, `flow_volume` and `tf_pointwise`. -/
theorem transfer_estimate_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
      ∀ t : ℝ, 0 ≤ t → ∀ Φ : Config g N → ℝ≥0∞, Measurable Φ →
        stoppedExpect g s β a ρ M A N t Φ ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ Y, Set.indicator {Y | InstRestr g s Y}
              (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
                Real.exp (s.val * β * Jlive g Y)) * Φ Y) Y ∂initialLaw g β ρ N := by
  obtain ⟨C, hC, htf⟩ := tf_pointwise g hg s β Cρ hβ hCρ
  refine ⟨C, hC, fun a ha ha' ρ heq N hN M A hM hA t ht Φ hΦ => ?_⟩
  have hstF := stopTime_facts g hg s Cρ a hCρ ha ha' ρ heq.density N hN A hA
  have hLifeF := lifetime_facts g hg s N hN
  obtain ⟨G, hGdef⟩ : ∃ G : Set (Config g N), G = {Z | ENNReal.ofReal t < stopTime g s a ρ M A Z} :=
    ⟨_, rfl⟩
  have hGm : MeasurableSet G := by
    rw [hGdef]
    exact measurableSet_lt measurable_const (hstF.2.2.2.1 M)
  have hGS : G ⊆ survivalDomain g s N t := by
    intro Z hZ
    rw [hGdef] at hZ
    have hlife : ENNReal.ofReal t < lifetime g s Z := lt_of_lt_of_le hZ (hstF.1 M Z)
    exact (hLifeF.2.1 Z t ht).2 hlife
  obtain ⟨hSm, hsub⟩ := sublaw_density g hg s β Cρ hβ hCρ ρ heq N hN t ht G hGm hGS
  obtain ⟨-, -, hinvM, hinv, -, hMP⟩ := flow_volume g hg s N hN t ht
  have hLm : Measurable (liveFlow g s t : Config g N → Config g N) := hMP.measurable
  have hdens : Measurable (fun Y : Config g N =>
      ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t)) :=
    ENNReal.measurable_ofReal.comp
      ((FlowProofs.fe_likelihood_meas g hg s β Cρ hCρ ρ heq.density N t).comp hinvM)
  have hP0all : ∀ Y : Config g N, 0 ≤ Pfun g s β a ρ (configPos Y) := fun Y => by
    unfold Pfun; split_ifs <;> positivity
  -- step A: the stopped expectation as an integral over `G`
  have hA1 : stoppedExpect g s β a ρ M A N t Φ =
      ∫⁻ Z in G, Φ (liveFlow g s t Z) ∂(initialLaw g β ρ N) := by
    unfold stoppedExpect
    rw [hGdef, lintegral_indicator (hGdef ▸ hGm)]
  rw [hA1, ← lintegral_map hΦ hLm, hsub,
    lintegral_withDensity_eq_lintegral_mul _ hdens hΦ]
  have hCe : 0 ≤ C * Real.exp (β * (M + Kfun M A t)) := mul_nonneg hC.le (Real.exp_pos _).le
  have hmemG : ∀ Z ∈ G, ENNReal.ofReal t < stopTime g s a ρ M A Z := fun Z hZ => by
    rw [hGdef] at hZ
    exact hZ
  have hpt : ∀ Y ∈ liveFlow g s t '' G,
      ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t) * Φ Y ≤
        ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
          (ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * Real.exp (s.val * β * Jlive g Y)) * Φ Y) := by
    rintro Y ⟨Z, hZG, rfl⟩
    obtain ⟨-, hlik⟩ := htf a ha ha' ρ heq N hN M A hM hA t ht Z (hmemG Z hZG)
    rw [hinv Z (hGS hZG)]
    have hbound : ENNReal.ofReal (likelihoodFactor g s β ρ Z t) ≤
        ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal
          (Pfun g s β a ρ (configPos (liveFlow g s t Z)) *
            Real.exp (s.val * β * Jlive g (liveFlow g s t Z))) := by
      rw [← ENNReal.ofReal_mul hCe]
      exact ENNReal.ofReal_le_ofReal hlik
    calc ENNReal.ofReal (likelihoodFactor g s β ρ Z t) * Φ (liveFlow g s t Z)
        ≤ (ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal
          (Pfun g s β a ρ (configPos (liveFlow g s t Z)) *
            Real.exp (s.val * β * Jlive g (liveFlow g s t Z)))) * Φ (liveFlow g s t Z) :=
          mul_le_mul_of_nonneg_right hbound zero_le
      _ = _ := mul_assoc _ _ _
  have hST : liveFlow g s t '' G ⊆ {Y | InstRestr g s Y} := by
    rintro Y ⟨Z, hZG, rfl⟩
    exact (htf a ha ha' ρ heq N hN M A hM hA t ht Z (hmemG Z hZG)).1
  calc ∫⁻ Y, (fun Y => ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t) * Φ Y) Y
        ∂((initialLaw g β ρ N).restrict (liveFlow g s t '' G))
      ≤ ∫⁻ Y in liveFlow g s t '' G, ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
          (ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * Real.exp (s.val * β * Jlive g Y)) * Φ Y)
          ∂(initialLaw g β ρ N) :=
        setLIntegral_mono' hSm hpt
    _ = ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) * ∫⁻ Y in liveFlow g s t '' G,
          ENNReal.ofReal (Pfun g s β a ρ (configPos Y) * Real.exp (s.val * β * Jlive g Y)) * Φ Y
          ∂(initialLaw g β ρ N) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ Y, Set.indicator {Y | InstRestr g s Y}
            (fun Y => ENNReal.ofReal (Pfun g s β a ρ (configPos Y) *
              Real.exp (s.val * β * Jlive g Y)) * Φ Y) Y ∂initialLaw g β ρ N := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← lintegral_indicator hSm]
        exact lintegral_mono fun Y => indicator_le_indicator_of_subset hST (fun _ => zero_le) Y

end ThermalChaos.StopProofs
