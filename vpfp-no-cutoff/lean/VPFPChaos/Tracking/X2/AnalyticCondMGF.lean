module

public import VPFPChaos.Tracking.X2.AnalyticSup
public import VPFPChaos.Tracking.X2.X2MeshCondH
public import VPFPChaos.Tracking.X2.OmegaEstimates

/-!
# X2: marginal MGF bounds from the cutoff conditional-MGF theorem

This file transfers the conditional-MGF bounds for the canonical solution to
arbitrary solutions of `Solves`, and integrates the conditional expectation
bound to obtain unconditional marginal MGF bounds for the two square-root
martingales.  The transfer only uses a.e. equality of solutions and the
interval additivity of the pathwise martingale.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1
  VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Positivity of `ν` from `InRange` for `N ≥ 2`. -/
lemma trkX2_inRange_pos {L0 ν : ℝ} {N : ℕ} (hN : 2 ≤ N) (h : InRange L0 ν N) :
    0 < ν := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hexp : 0 < Real.exp (L0 * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) :=
    Real.exp_pos _
  exact lt_of_lt_of_le (mul_pos hpow hexp) h.1

/-- `ν ≤ 1` from `InRange`. -/
lemma trkX2_inRange_le_one {L0 ν : ℝ} {N : ℕ} (h : InRange L0 ν N) : ν ≤ 1 := h.2

/-- The cutoff generator integrand is continuous on `[0,T]` along a solution. -/
lemma trkX2_genK_continuousOn_of_isSol {N : ℕ} {ν T : ℝ} {z0 : Config N}
    {w : Noise N} {Z : ℝ → Config N} (hSol : IsSol ν T z0 w Z) {f : Config N → ℝ}
    (hf2 : ∀ t ∈ Icc (0 : ℝ) T, ContDiffAt ℝ 2 f (Z t)) :
    ContinuousOn (fun s : ℝ => genK ν f (Z s) (forceC N (Z s))) (Icc (0 : ℝ) T) := by
  intro t ht
  have hno : ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1 :=
    fun i j hij => hSol.noCollision t ht i j hij
  have hg : ContinuousAt (fun z : Config N => genK ν f z (forceC N z)) (Z t) :=
    trkX2_genK_continuousAt_of_contDiffAt (hf2 t ht) (trkX2_forceC_continuousAt hno)
  exact hg.comp_continuousWithinAt (hSol.continuousOn t ht)

/-- On an a.e. agreement event, the window martingale equals the difference of the
pathwise martingale functional. -/
lemma trkX2_martWin_eq_mart_sub {N : ℕ} {ν T : ℝ}
    {f : Config N → ℝ} {canZ : ℝ≥0 → Config N × Noise N → Config N}
    {Z : Config N × Noise N → ℝ → Config N} {P : Measure (Config N × Noise N)}
    (hag : ∀ᵐ ω ∂P, ∀ u ∈ Icc (0 : ℝ) T, canZ (Real.toNNReal u) ω = Z ω u)
    (hint : ∀ᵐ ω ∂P, ContinuousOn
      (fun u : ℝ => genK ν f (Z ω u) (forceC N (Z ω u))) (Icc (0 : ℝ) T))
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    (fun ω : Config N × Noise N => trkX2_martWin ν f canZ s t ω)
      =ᵐ[P] fun ω => trkX2_martFunc ν f Z t ω - trkX2_martFunc ν f Z s ω := by
  filter_upwards [hag, hint] with ω hagω hcontω
  set zpath : ℝ → Config N := fun u => Z ω u with hzpath
  set G : ℝ → ℝ := fun u => genK ν f (zpath u) (forceC N (zpath u)) with hGdef
  have hGcont : ContinuousOn G (Icc (0 : ℝ) T) := hcontω
  have hInt_0s : IntervalIntegrable G volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs0
      (hGcont.mono (Icc_subset_Icc le_rfl (le_trans hst htT)))
  have hInt_st : IntervalIntegrable G volume s t :=
    ContinuousOn.intervalIntegrable_of_Icc hst (hGcont.mono (Icc_subset_Icc hs0 htT))
  have hadj := intervalIntegral.integral_add_adjacent_intervals hInt_0s hInt_st
  have hIeq : (∫ u in (0 : ℝ)..t, G u) - (∫ u in (0 : ℝ)..s, G u) =
      ∫ u in s..t, G u := by linarith
  have hWin : trkX2_martWin ν f canZ s t ω =
      f (zpath t) - f (zpath s) - ∫ u in s..t, G u := by
    have ht_eq : canZ (Real.toNNReal t) ω = zpath t :=
      hagω t ⟨le_trans hs0 hst, htT⟩
    have hs_eq : canZ (Real.toNNReal s) ω = zpath s :=
      hagω s ⟨hs0, le_trans hst htT⟩
    have hint_eq : (∫ u in s..t,
        genK ν f (canZ (Real.toNNReal u) ω) (forceC N (canZ (Real.toNNReal u) ω))) =
        ∫ u in s..t, G u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu' : u ∈ Icc s t := by
        rw [Set.uIcc_of_le hst] at hu; exact hu
      have hu0 : 0 ≤ u := le_trans hs0 hu'.1
      have huT : u ≤ T := le_trans hu'.2 htT
      have hcan := hagω u ⟨hu0, huT⟩
      simp only [G, zpath]
      exact congrArg (fun z => genK ν f z (forceC N z)) hcan
    simp only [trkX2_martWin, ht_eq, hs_eq, hint_eq]
  have hMart : trkX2_martFunc ν f Z t ω - trkX2_martFunc ν f Z s ω =
      f (zpath t) - f (zpath s) - ∫ u in s..t, G u := by
    unfold trkX2_martFunc trkX2_mart
    rw [← hIeq]
    simp only [G, zpath]
    ring
  rw [hWin, hMart]

/-- Integrated conditional-MGF bound from a conditional expectation estimate. -/
lemma trkX2_integral_le_of_condExp_bound {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    {F : Ω → ℝ} {K : ℝ} (_hInt : Integrable F P)
    (hcond : (P[F | m]) ≤ᵐ[P] fun _ => K) :
    ∫ ω, F ω ∂P ≤ K := by
  haveI : SigmaFinite (P.trim hm) := inferInstance
  have hIntCE : Integrable (P[F | m]) P := integrable_condExp
  have hle : ∫ ω, P[F | m] ω ∂P ≤ ∫ ω, (fun _ : Ω => K) ω ∂P :=
    integral_mono_ae hIntCE (integrable_const K) hcond
  rw [integral_condExp hm] at hle
  simpa using hle

/-- Fixed-component marginal MGF bound obtained from `trkX2_condMGF_H`. -/
theorem trkX2_fixed_H_condMGF
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (J : Finset (Fin N)) (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (Z : Config N × Noise N → ℝ → Config N) (hSol : Solves T ν fIn W Z) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)))
      (sampleLaw N fIn W) ∧
    ((sampleLaw N fIn W)[
        fun ω => Real.exp (lam *
          (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[sampleLaw N fIn W] fun _ => Real.exp (ν * lam ^ 2 * (t - s)) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  let canZ : ℝ≥0 → Config N × Noise N → Config N := fun u ω =>
    trkX2_canZ (wholeI ν hν) T hT (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (by infer_instance) W hData.wiener ω (u : ℝ)
  have hcond := trkX2_condMGF_H hT hm hκ hν hν1 hData hN hRange lam J s t hs0 hst htT
  have hcond' : Integrable (fun ω => Real.exp (lam *
        trkX2_martWin ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) canZ s t ω)) P ∧
      (P[fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) canZ s t ω) |
          Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
        ≤ᵐ[P] fun _ => Real.exp (ν * lam ^ 2 * (t - s)) := by
    simpa [P, canZ] using hcond
  have hcan : ∀ᵐ ω ∂P, ∀ u ∈ Icc (0 : ℝ) T,
      canZ (Real.toNNReal u) ω = Z ω u := by
    have hbase := trkX2_canZ_ae_eq hT hν hData (by omega : 1 ≤ N) Z hSol
    filter_upwards [hbase] with ω hω u hu
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
    simp only [canZ, hcoe]
    exact hω u hu
  have hGcont : ∀ᵐ ω ∂P, ContinuousOn
      (fun u : ℝ => genK ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) (Z ω u) (forceC N (Z ω u))) (Icc (0 : ℝ) T) := by
    filter_upwards [hSol] with ω hω
    exact trkX2_genK_continuousOn_of_isSol hω
      (fun t ht => trkX2_sqrt_H_contDiffAt J
        (fun i j hij => hω.noCollision t ht i j hij))
  have hEq := trkX2_martWin_eq_mart_sub (P := P) (canZ := canZ) (Z := Z)
    (f := fun z : Config N => Real.sqrt (trkX2_H N J z)) hcan hGcont hs0 hst htT
  have hExpEq : (fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) canZ s t ω))
      =ᵐ[P] fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)) := by
    filter_upwards [hEq] with ω hω
    rw [hω]
  have hInt : Integrable (fun ω => Real.exp (lam *
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω))) P :=
    hcond'.1.congr hExpEq
  have hce_eq : P[fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) canZ s t ω) |
      Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)] =ᵐ[P]
      P[fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)] :=
    condExp_congr_ae hExpEq
  have hbound : (P[fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[P] fun _ => Real.exp (ν * lam ^ 2 * (t - s)) := by
    filter_upwards [hce_eq.symm, hcond'.2] with ω heqω hleω
    rw [heqω]
    exact hleω
  exact ⟨hInt, hbound⟩

/-- Fixed-energy marginal MGF bound obtained from `trkX2_condMGF_E`. -/
theorem trkX2_fixed_E_condMGF
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (Z : Config N × Noise N → ℝ → Config N) (hSol : Solves T ν fIn W Z) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)))
      (sampleLaw N fIn W) ∧
    ((sampleLaw N fIn W)[
        fun ω => Real.exp (lam *
          (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[sampleLaw N fIn W]
        fun _ => Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
  let P : Measure (Config N × Noise N) := sampleLaw N fIn W
  let canZ : ℝ≥0 → Config N × Noise N → Config N := fun u ω =>
    trkX2_canZ (wholeI ν hν) T hT (Measure.pi fun _ : Fin N => initialMeasure fIn)
      (by infer_instance) W hData.wiener ω (u : ℝ)
  have hcond := trkX2_condMGF_E hT hm hκ hν hν1 hData hN hRange lam s t hs0 hst htT
  have hcond' : Integrable (fun ω => Real.exp (lam *
        trkX2_martWin ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) canZ s t ω)) P ∧
      (P[fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) canZ s t ω) |
          Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
        ≤ᵐ[P] fun _ => Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
    simpa [P, canZ] using hcond
  have hcan : ∀ᵐ ω ∂P, ∀ u ∈ Icc (0 : ℝ) T,
      canZ (Real.toNNReal u) ω = Z ω u := by
    have hbase := trkX2_canZ_ae_eq hT hν hData (by omega : 1 ≤ N) Z hSol
    filter_upwards [hbase] with ω hω u hu
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
    simp only [canZ, hcoe]
    exact hω u hu
  have hGcont : ∀ᵐ ω ∂P, ContinuousOn
      (fun u : ℝ => genK ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) (Z ω u) (forceC N (Z ω u))) (Icc (0 : ℝ) T) := by
    filter_upwards [hSol] with ω hω
    exact trkX2_genK_continuousOn_of_isSol hω
      (fun t ht => trkX2_sqrt_energy_contDiffAt
        (fun i j hij => hω.noCollision t ht i j hij))
  have hEq := trkX2_martWin_eq_mart_sub (P := P) (canZ := canZ) (Z := Z)
    (f := fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) hcan hGcont hs0 hst htT
  have hExpEq : (fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) canZ s t ω))
      =ᵐ[P] fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)) := by
    filter_upwards [hEq] with ω hω
    rw [hω]
  have hInt : Integrable (fun ω => Real.exp (lam *
      (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω))) P :=
    hcond'.1.congr hExpEq
  have hce_eq : P[fun ω => Real.exp (lam * trkX2_martWin ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) canZ s t ω) |
      Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)] =ᵐ[P]
      P[fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)] :=
    condExp_congr_ae hExpEq
  have hbound : (P[fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)) |
        Dynkin.filt (U := Config N) (N := N) (Real.toNNReal s)])
      ≤ᵐ[P] fun _ => Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
    filter_upwards [hce_eq.symm, hcond'.2] with ω heqω hleω
    rw [heqω]
    exact hleω
  exact ⟨hInt, hbound⟩

/-- Unconditional fixed-component marginal MGF integral bound. -/
theorem trkX2_fixed_H_mgf
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (J : Finset (Fin N)) (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (Z : Config N × Noise N → ℝ → Config N) (hSol : Solves T ν fIn W Z) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω)))
      (sampleLaw N fIn W) ∧
    ∫ ω, Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z s ω))
        ∂(sampleLaw N fIn W) ≤ Real.exp (ν * lam ^ 2 * (t - s)) := by
  haveI : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  obtain ⟨hInt, hcond⟩ := trkX2_fixed_H_condMGF hT hm hκ hν hν1 hData hN hRange
    J s t hs0 hst htT Z hSol lam
  refine ⟨hInt, ?_⟩
  exact trkX2_integral_le_of_condExp_bound
    (Dynkin.filt_le (U := Config N) (N := N) (Real.toNNReal s)) hInt hcond

/-- Unconditional fixed-energy marginal MGF integral bound. -/
theorem trkX2_fixed_E_mgf
    {T C0 m κ L0 ν : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Eref : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W Eref γ)
    [hμ0 : IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 2 ≤ N) (hRange : InRange L0 ν N)
    (s t : ℝ) (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (Z : Config N × Noise N → ℝ → Config N) (hSol : Solves T ν fIn W Z) (lam : ℝ) :
    Integrable (fun ω => Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω)))
      (sampleLaw N fIn W) ∧
    ∫ ω, Real.exp (lam *
        (trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω - trkX2_martFunc ν (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z s ω))
        ∂(sampleLaw N fIn W) ≤
      Real.exp (ν * lam ^ 2 * (1 / (N : ℝ)) * (t - s)) := by
  haveI : IsProbabilityMeasure (sampleLaw N fIn W) := by
    unfold sampleLaw
    haveI : IsProbabilityMeasure W := hData.wiener.isProbabilityMeasure
    infer_instance
  obtain ⟨hInt, hcond⟩ := trkX2_fixed_E_condMGF hT hm hκ hν hν1 hData hN hRange
    s t hs0 hst htT Z hSol lam
  refine ⟨hInt, ?_⟩
  exact trkX2_integral_le_of_condExp_bound
    (Dynkin.filt_le (U := Config N) (N := N) (Real.toNNReal s)) hInt hcond

end VPFPChaos.Tracking.X2
