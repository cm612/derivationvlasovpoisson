module
public import ThermalChaos.Chaos.Event.JumpDet
public import ThermalChaos.Stop.Maxwell
public import ThermalChaos.Stop.Shared.MarkedPairAssembly
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Stop.Time.InitialCover
public import ThermalChaos.Partition.Repulsion.Laws
public import ThermalChaos.Partition.Kernel.Potential
public import ThermalChaos.Stop.Time.Assembly

/-! Explicit-time jump mean (`lt_jump_mean`, blueprint `ChaosProofs.lean`), the input of `long_time_entropy`.
Route: `G ⊆ {t < τ_M}`; `velocity_integration` (first clause) with `Y = ofReal Jval`; on `¬TwoClosePairs`
`S^{1/2} J ≤ Σ_{i<j} 1_{r<q}(q/r)^{3/2}` (`jump_pair_dom_of`, `jval_eq_sfun_sub_one`); the pair weights are
bounded by `marked_pair` (`p = 3/2`, `k = 0`) with `pm_zero`; there are at most `N²` pairs and `N² q³ = 1/N`.
Helpers carry the prefix `jm_`. -/

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem jm_jval_meas (g : Geometry) (N : ℕ) : Measurable (fun X : Fin N → Position g => Jval g X) := by
  unfold Jval
  refine measurable_const.mul (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_)))
  have hc : ∀ k : Fin N, Measurable (fun X : Fin N → Position g => (X k).val) :=
    fun k => measurable_subtype_coe.comp (measurable_pi_apply k)
  exact (PartitionProofs.jKernel_measurable g N).comp ((hc i).sub (hc j))

theorem jm_Pfun_nonneg (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : 0 ≤ Pfun g s β a ρ X := by
  unfold Pfun
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem jm_pairDist_nonneg (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i j : Fin N) :
    0 ≤ pairDist g X i j := by
  cases g <;> unfold pairDist distance <;> positivity

/-- Explicit-time jump mean (blueprint `lt_jump_mean`): uniform in `A, T ≥ 0`, `M ≥ 1`. -/
theorem lt_jump_mean (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ A T : ℝ, 0 ≤ A → 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Icc 0 T,
        ∫⁻ Z in commonLevel g s a ρ A T N M,
          ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N ≤
        ENNReal.ofReal (C * Real.exp (β * (M + 2 * M * Real.exp (A * T))) / N) := by
  obtain ⟨Cv, hCv, hvel⟩ := velocity_integration g hg s β Cρ hβ hCρ
  obtain ⟨N₀v, hvN⟩ := hvel a hrow.1 hrow.2.1
  obtain ⟨Ck, hCk, N₀m, hmk⟩ :=
    StopProofs.marked_pair g hg s β Cρ a hβ hCρ hrow (3/2) ⟨by norm_num, le_refl _⟩ 0
  refine ⟨Cv * Ck, mul_pos hCv hCk, max N₀v N₀m, ?_⟩
  intro A T hA hT ρ heq N hN hN2 M hM t ht
  have hN0v : N₀v ≤ N := le_trans (le_max_left _ _) hN
  have hN0m : N₀m ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hρ := heq.density
  have hK : Measurable (hKernel g a N) := (StopProofs.hKernel_meas_even g hg a hrow.1 hrow.2.1 N).1
  have hPm : Measurable (Pfun g s β a ρ : (Fin N → Position g) → ℝ) :=
    StopProofs.Pfun_meas_of g s β Cρ a ρ hρ N hK
  have hYm : Measurable (fun X : Fin N → Position g => ENNReal.ofReal (Jval g X)) :=
    ENNReal.measurable_ofReal.comp (jm_jval_meas g N)
  have hGm : MeasurableSet (commonLevel g s a ρ A T N M) :=
    measurableSet_lt measurable_const
      ((StopProofs.stopTime_facts_proof g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ hρ N hN2 A hA).2.2.2.1 M)
  -- Step A: the common level lies inside `{t < τ_M}`
  have hA1 : ∫⁻ Z in commonLevel g s a ρ A T N M,
      ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N ≤
      stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal (Jval g (configPos Z))) := by
    unfold stoppedExpect
    rw [← lintegral_indicator hGm]
    refine lintegral_mono (fun Z => ?_)
    by_cases hZ : Z ∈ commonLevel g s a ρ A T N M
    · have hZ' : ENNReal.ofReal t < stopTime g s a ρ M A Z :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hZ
      rw [indicator_of_mem hZ, indicator_of_mem hZ']
    · rw [indicator_of_notMem hZ]
      exact zero_le
  -- Step B: velocity integration (first clause, `Y = ofReal Jval`)
  have hA2 : stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal (Jval g (configPos Z))) ≤
      ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
        ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) *
            ENNReal.ofReal (Jval g X)) X
          ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
    (hvN ρ heq N hN0v hN2 M A hM hA t ht.1).1 _ hYm
  -- Step C: pointwise domination by the pair weights
  have hpt : ∀ X : Fin N → Position g,
      Set.indicator {X | ¬ TwoClosePairs g X}
        (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) *
          ENNReal.ofReal (Jval g X)) X ≤
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Pfun g s β a ρ X *
        (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0)) := by
    intro X
    by_cases h2 : TwoClosePairs g X
    · rw [indicator_of_notMem (show X ∉ {X | ¬ TwoClosePairs g X} from fun h => h h2)]
      exact zero_le
    · rw [indicator_of_mem (show X ∈ {X | ¬ TwoClosePairs g X} from h2)]
      have hJ : Jval g X = Sfun g X - 1 := StopProofs.jval_eq_sfun_sub_one g X h2
      have hd := ChaosProofs.jump_pair_dom_of g N hN2 X h2 hJ
      have hS1 : 0 ≤ (Sfun g X)^(1/2 : ℝ) := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
      have hPS : 0 ≤ Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ) :=
        mul_nonneg (jm_Pfun_nonneg g s β a ρ X) hS1
      have hnn : ∀ i j : Fin N, 0 ≤ Pfun g s β a ρ X *
          (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0) := by
        intro i j
        refine mul_nonneg (jm_Pfun_nonneg g s β a ρ X) ?_
        split_ifs
        · exact Real.rpow_nonneg (div_nonneg (by unfold q; positivity) (jm_pairDist_nonneg g X i j)) _
        · exact le_rfl
      rw [← ENNReal.ofReal_mul hPS]
      have hsum : Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ) * Jval g X ≤
          ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Pfun g s β a ρ X *
            (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0) := by
        calc Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ) * Jval g X
            = Pfun g s β a ρ X * ((Sfun g X)^(1/2 : ℝ) * Jval g X) := by ring
          _ ≤ Pfun g s β a ρ X * ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
                (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0) :=
              mul_le_mul_of_nonneg_left hd (jm_Pfun_nonneg g s β a ρ X)
          _ = _ := by simp only [Finset.mul_sum]
      calc ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ) * Jval g X)
          ≤ ENNReal.ofReal (∑ i : Fin N, ∑ j ∈ Finset.Ioi i, Pfun g s β a ρ X *
              (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0)) :=
            ENNReal.ofReal_le_ofReal hsum
        _ = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Pfun g s β a ρ X *
              (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hnn i j)]
  -- Step D: integrate the pair weights (`marked_pair`, `pm_zero`)
  have hmeasTerm : ∀ i j : Fin N, Measurable (fun X : Fin N → Position g =>
      ENNReal.ofReal (Pfun g s β a ρ X *
        (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0))) := by
    intro i j
    refine ENNReal.measurable_ofReal.comp (hPm.mul ?_)
    exact Measurable.ite (measurableSet_lt (StopProofs.initial_pairDist_meas g N i j) measurable_const)
      ((measurable_const.div (StopProofs.initial_pairDist_meas g N i j)).pow_const _) measurable_const
  have hterm : ∀ i j : Fin N, i < j → ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X *
      (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0))
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (Ck * q N ^ 3) := by
    intro i j hij
    have h := hmk ρ hρ N hN0m hN2 (Nat.zero_le N) (fun _ => wrap g 0) i j hij (Or.inl (Nat.zero_le _))
    rwa [PartitionProofs.pm_zero g ρ (fun _ => wrap g 0)] at h
  have hI : ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
      (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * ENNReal.ofReal (Jval g X)) X
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal (Ck / N) := by
    calc _ ≤ ∫⁻ X, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Pfun g s β a ρ X *
              (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0))
              ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_mono hpt
      _ = ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ∫⁻ X, ENNReal.ofReal (Pfun g s β a ρ X *
              (if pairDist g X i j < q N then (q N / pairDist g X i j)^(3/2:ℝ) else 0))
              ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hmeasTerm i j))]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [lintegral_finsetSum _ (fun j _ => hmeasTerm i j)]
      _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, ENNReal.ofReal (Ck * q N ^ 3) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hterm i j (Finset.mem_Ioi.mp hj)))
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ENNReal.ofReal (Ck * q N ^ 3) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ = ENNReal.ofReal (Ck / N) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hc : 0 ≤ Ck * q N ^ 3 := mul_nonneg hCk.le (by unfold q; positivity)
          have e : (N:ℝ≥0∞) * ((N:ℝ≥0∞) * ENNReal.ofReal (Ck * q N ^ 3)) =
              ENNReal.ofReal ((N:ℝ) * ((N:ℝ) * (Ck * q N ^ 3))) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
          rw [e]
          congr 1
          unfold q
          field_simp
  -- Step E: assemble
  have hKle : Kfun M A t ≤ 2 * M * Real.exp (A * T) := by
    unfold Kfun
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hA)) (by linarith)
  have hexp : Real.exp (β * (M + Kfun M A t)) ≤ Real.exp (β * (M + 2 * M * Real.exp (A * T))) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hβ.le)
  have hv0 : 0 ≤ Cv * Real.exp (β * (M + Kfun M A t)) := mul_nonneg hCv.le (Real.exp_pos _).le
  calc ∫⁻ Z in commonLevel g s a ρ A T N M,
        ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N
      ≤ stoppedExpect g s β a ρ M A N t (fun Z => ENNReal.ofReal (Jval g (configPos Z))) := hA1
    _ ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) *
              ENNReal.ofReal (Jval g X)) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := hA2
    _ ≤ ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t))) * ENNReal.ofReal (Ck / N) :=
        mul_le_mul_of_nonneg_left hI zero_le
    _ = ENNReal.ofReal (Cv * Real.exp (β * (M + Kfun M A t)) * (Ck / N)) :=
        (ENNReal.ofReal_mul hv0).symm
    _ ≤ ENNReal.ofReal (Cv * Ck * Real.exp (β * (M + 2 * M * Real.exp (A * T))) / N) := by
        apply ENNReal.ofReal_le_ofReal
        have e : Cv * Real.exp (β * (M + Kfun M A t)) * (Ck / N) =
            (Cv * Ck * Real.exp (β * (M + Kfun M A t))) / N := by ring
        rw [e]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (mul_nonneg hCv.le hCk.le)) hNpos.le

/-- `jump_mean` PROVED from `lt_jump_mean` (fixed `A`, `T`: `κ₀ = 1/(12 β (1 + 2 e^{AT}))`, `N` large so that
`Mstar κ N ≥ 1`; then `e^{β(M + 2M e^{AT})} ≤ N^{κ β(1+2e^{AT})} ≤ N^{1/12}`). -/
theorem jump_mean_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (T : ℝ) (hT : 0 < T) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
          ∫⁻ Z in commonLevel g s a ρ A T N (Mstar κ N),
              ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N ≤
            ENNReal.ofReal (C * (N:ℝ)^(-(11/12 : ℝ))) := by
  obtain ⟨C, hC, N₀, hlt⟩ := lt_jump_mean g hg s β Cρ a hβ hCρ hrow
  set D : ℝ := β * (1 + 2 * Real.exp (A * T)) with hD
  have hDpos : 0 < D := mul_pos hβ (by positivity)
  refine ⟨1 / (12 * D), by positivity, ?_⟩
  intro κ hκ hκle
  refine ⟨C, hC, max N₀ (⌈Real.exp (1/κ)⌉₊ + 2), ?_⟩
  intro ρ heq N hN hN2 t ht
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNge : Real.exp (1/κ) ≤ N := by
    have h1 : ⌈Real.exp (1/κ)⌉₊ + 2 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Real.exp (1/κ) ≤ (⌈Real.exp (1/κ)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈Real.exp (1/κ)⌉₊ + 2 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hN1 : (1:ℝ) ≤ N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogκ : 1 ≤ κ * Real.log N := by
    have h := Real.log_le_log (Real.exp_pos _) hNge
    rw [Real.log_exp] at h
    have h' : 1 / κ ≤ Real.log N := h
    rw [div_le_iff₀ hκ] at h'
    linarith
  have hMdef : Mstar κ N = (⌊κ * Real.log N⌋₊ : ℝ) := rfl
  have hM1 : (1:ℝ) ≤ Mstar κ N := by
    have h1 : 1 ≤ ⌊κ * Real.log N⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [hMdef]
    exact_mod_cast h1
  have hMle : Mstar κ N ≤ κ * Real.log N := by
    rw [hMdef]
    exact Nat.floor_le (mul_nonneg hκ.le hlog0)
  have hκD : κ * D ≤ 1 / 12 := by
    calc κ * D ≤ 1 / (12 * D) * D := mul_le_mul_of_nonneg_right hκle hDpos.le
      _ = 1 / 12 := by field_simp
  have hbound := hlt A T hA hT.le ρ heq N hN0 hN2 (Mstar κ N) hM1 t ht
  have hexpN : Real.exp (β * (Mstar κ N + 2 * Mstar κ N * Real.exp (A * T))) ≤ (N:ℝ)^(1/12:ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.2
    have e : β * (Mstar κ N + 2 * Mstar κ N * Real.exp (A * T)) = Mstar κ N * D := by
      rw [hD]; ring
    rw [e]
    calc Mstar κ N * D ≤ κ * Real.log N * D := mul_le_mul_of_nonneg_right hMle hDpos.le
      _ = Real.log N * (κ * D) := by ring
      _ ≤ Real.log N * (1 / 12) := mul_le_mul_of_nonneg_left hκD hlog0
      _ = Real.log N * (1 / 12) := rfl
  have hpow : (N:ℝ)^(-(11/12 : ℝ)) = (N:ℝ)^(1/12:ℝ) / N := by
    rw [show (-(11/12:ℝ)) = 1/12 - 1 by norm_num, Real.rpow_sub hNpos, Real.rpow_one]
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hpow]
  have e2 : C * (N:ℝ)^(1/12:ℝ) / N = C * ((N:ℝ)^(1/12:ℝ) / N) := by ring
  rw [← e2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexpN hC.le) hNpos.le

end ThermalChaos.ChaosProofs
