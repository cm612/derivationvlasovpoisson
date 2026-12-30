module

public import RieszChaos.ProofsB.S5.Local.S5LocalFiniteStep

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma continuousOn_rieszField_independent
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hT : 0 ≤ T) (hhle : signH row N ≤ 1) (Z : Phase) :
    ContinuousOn (fun r : ℝ => rieszField α f (s + r)
      (position (independentPath Φ s r Z))) (Set.Icc (0 : ℝ) (signH row N)) := by
  have hbaseC2 := hf.toBaseProfile.toC2
  have hF : ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) :=
    RieszChaos.ProofsB.rieszField_continuousOn (α := α) (T := T) (f := f) hα hbaseC2
  have hpath : ContinuousOn (fun r : ℝ => independentPath Φ s r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_independentPath hΦ hs hT hhle Z
  have hpos : ContinuousOn (fun r : ℝ => position (independentPath Φ s r Z))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn hpath
  have hmap : ContinuousOn (fun r : ℝ => (s + r, position (independentPath Φ s r Z)))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    ((continuous_const.add continuous_id).continuousOn).prodMk hpos
  have hmaps : Set.MapsTo (fun r : ℝ => (s + r, position (independentPath Φ s r Z)))
      (Set.Icc (0 : ℝ) (signH row N))
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) := by
    intro r hr
    refine ⟨?_, Set.mem_univ _⟩
    unfold profileTimeInterval
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hhle]
  have hcomp := hF.comp hmap hmaps
  simpa [Function.comp_def] using hcomp

/-- Production closeness estimates (`testedPath_close` and
`backgroundPath_final_close`) rewritten as the two closeness hypotheses of
`testedFamily_local_deriv_bounds`. -/
theorem testedFamily_closeness_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) {n : ℕ} (hn : 1 ≤ n)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2)
    (hsmall_test1 : 36 * (hQ0.C 1) * (C * predictionTarget row N 1) ≤
      signB row N / signBPrime row N)
    (hεmaj_test : signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))
        (2 * (C * predictionTarget row N 1))) *
        (predictionP row + 1) ≤ signB row N / 2) :
    (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase (signBPrime row N) (signH row N) (Z start)) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z start))‖ ≤
        2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ∧
    (∀ k : Fin N, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z k))‖ ≤
        2 * (C * predictionTarget row N 1)) := by
  let b : ℝ := signBPrime row N
  let hsH : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < hsH := signH_pos'' row hN
  have hhle : hsH ≤ 1 := signH_le_one'' row hrow hN
  have hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k
    exact continuousOn_rieszField_independent hα hf flow.characteristic hs hT hhle (Z k)
  have hclose := testedPath_close (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll hstart hother hne hn
    hsmall hεmaj hsmall_fine hεmaj_fine hsmall_test1 hεmaj_test
  have hbg := backgroundPath_final_close (flow := flow) (s := s) (C := C) (N := N)
    (i := i) (j := j) (Z := Z)
    hχ hrow hd hN hs hT hC hgood hQ0 hQ1 hEcontAll hn hsmall hεmaj hsmall_fine hεmaj_fine
  constructor
  · intro t ht q hq
    have hcli := (hclose t ht).1 q hq
    have hrewrite : scaledPath b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase b hsH (Z start)) -
        scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q
          (scalePhase b hsH (Z start)) =
        scalePhase b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z t q
              (unscalePhase b hsH (scalePhase b hsH (Z start))) -
            independentPath flow.Φ s q
              (unscalePhase b hsH (scalePhase b hsH (Z start)))) := by
      simp only [scaledPath, testedFamily, scalePhase_sub]
    rw [hrewrite]
    have hcli' : ‖scalePhase b hsH
        (testedFamily α χ row flow.Φ n s N i j start Z t q (Z start) -
          independentPath flow.Φ s q (Z start))‖ ≤
        2 * (signB row N / b) * (C * predictionTarget row N 0) := by
      simpa [testedFamily, b, hsH] using hcli
    simpa [b, hsH, unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hcli'
  · intro k q hq
    have hcli := hbg.1 k q hq
    have hrewrite : scalePhase b hsH
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q
          (scalePhase b hsH (Z k)) =
        scalePhase b hsH
          (backgroundPath α χ row flow.Φ n s N i j n k q Z -
            independentPath flow.Φ s q
              (unscalePhase b hsH (scalePhase b hsH (Z k)))) := by
      simp only [scaledPath]
      rw [scalePhase_sub, unscalePhase_scalePhase hbpos.ne' hhpos.ne']
    rw [hrewrite]
    simpa [b, hsH, unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hcli

/-- **Finite-step local derivative propagation from the good event.**
All closeness inputs are discharged by `testedFamily_closeness_of_good`
(that is, by the production part (i) estimates `testedPath_close` and
`backgroundPath_final_close`).  The only remaining hypotheses are the
contraction smallness `9 C_1 R < 1` and the neighbourhood smallness
`ε₀ + εb ≤ δ/4`. -/
theorem testedFamily_local_deriv_bounds_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (hn : 1 ≤ n)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2)
    (hsmall_test1 : 36 * (hQ0.C 1) * (C * predictionTarget row N 1) ≤
      signB row N / signBPrime row N)
    (hεmaj_test : signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))
        (2 * (C * predictionTarget row N 1))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmallK : 9 * (hQ0.C 1) * ((C + 1) * predictionTarget row N 0) < 1)
    (hεsmall : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
        2 * (C * predictionTarget row N 1)) * (predictionP row + 1) ≤
      signB row N / 4) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
          (C + 1) * predictionTarget row N 0) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
            max (independentScaledDerivBound (α := α) (T := T) (f := f)
              (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT
              (h := signH row N) (b := signBPrime row N)
              (signBPrime_pos' row hN) (signH_pos'' row hN)
              (signH_le_one'' row hrow hN)
              (le_trans (signBPrime_le_signB_le_signH row hrow hN).1
                (signBPrime_le_signB_le_signH row hrow hN).2))
            (2 / (1 - 9 * (hQ0.C 1) * ((C + 1) * predictionTarget row N 0)))) := by
  obtain ⟨hclose0, hBclose⟩ := testedFamily_closeness_of_good (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT hC hgood
    hQ0 hQ1 hstart hother hne hn hsmall hεmaj hsmall_fine hεmaj_fine
    hsmall_test1 hεmaj_test
  have hε₀0 : 0 ≤ 2 * (signB row N / signBPrime row N) *
      (C * predictionTarget row N 0) := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    have hbc : 0 < signB row N := signB_pos' row hN
    have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
    positivity
  exact testedFamily_local_deriv_bounds (flow := flow) (s := s) (C := C) (N := N)
    (Z := Z) hα hχ hf hrow hd hdα hN hs hT hC hgood n i j start other
    hstart hother hne hQ0 hε₀0 hclose0 hBclose hsmallK
    hεsmall

lemma tendsto_nat_rpow_zero_of_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

lemma signB_div_signBPrime_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signB row N / signBPrime row N =
      (N : ℝ) ^ ((row.bPrime : ℝ) - (row.b : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

lemma signBPrime_div_signB_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signB row N =
      (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

/-- The scale-dependent neighbourhood condition of the finite-step theorem
holds eventually: after normalising by `signB`, the tested-path term is
`O(N^{-a_0+κ})` and the last-background term is
`O(N^{-(b'-b-a_1-κ)})`, both tending to zero. -/
lemma eventually_neighbourhood_small
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {C : ℝ} (_hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      signBPrime row N *
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1)) * (predictionP row + 1) ≤
        signB row N / 4 := by
  have hPpos : 0 < predictionP row := by
    rcases hrow with rfl | rfl <;>
      norm_num [predictionP, scalesRowSubcritical, scalesRowCoulomb]
  have hP1pos : 0 < predictionP row + 1 := by linarith
  have hNge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  -- first normalised term tends to zero
  have ht0 : Tendsto (fun N : ℕ =>
      (signBPrime row N / signB row N) *
        (2 * (signB row N / signBPrime row N) *
          (C * predictionTarget row N 0)) * (predictionP row + 1))
      atTop (𝓝 0) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (signBPrime row N / signB row N) *
          (2 * (signB row N / signBPrime row N) *
            (C * predictionTarget row N 0)) * (predictionP row + 1) =
        2 * C * (predictionP row + 1) *
          (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by
      filter_upwards [hNge1] with N hN1
      have hbpos : signB row N ≠ 0 := (signB_pos' row hN1).ne'
      have hratio : signBPrime row N / signB row N *
          (signB row N / signBPrime row N) = 1 := by
        field_simp [hbpos, (signBPrime_pos' row hN1).ne']
      calc (signBPrime row N / signB row N) *
            (2 * (signB row N / signBPrime row N) *
              (C * predictionTarget row N 0)) * (predictionP row + 1)
          = 2 * C * (predictionP row + 1) * predictionTarget row N 0 *
              (signBPrime row N / signB row N *
                (signB row N / signBPrime row N)) := by ring
        _ = 2 * C * (predictionP row + 1) * predictionTarget row N 0 := by
            rw [hratio, mul_one]
        _ = 2 * C * (predictionP row + 1) *
              (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by
            simp [predictionTarget]
    have hlim : Tendsto (fun N : ℕ =>
        2 * C * (predictionP row + 1) *
          (N : ℝ) ^ (-predictionA0 row + predictionKappa)) atTop (𝓝 0) := by
      have hexp : -predictionA0 row + predictionKappa < 0 := by
        linarith [predictionKappa_lt_A0 row hrow]
      have h := (tendsto_nat_rpow_zero_of_neg hexp).const_mul
        (2 * C * (predictionP row + 1))
      simpa using h
    exact hlim.congr' (heq.mono fun N hN => hN.symm)
  -- second normalised term tends to zero
  have htb : Tendsto (fun N : ℕ =>
      (signBPrime row N / signB row N) *
        (2 * (C * predictionTarget row N 1)) * (predictionP row + 1))
      atTop (𝓝 0) := by
    have hmargin := predictionA1_add_two_kappa_lt_bPrime_sub_b row hrow
    have hexp : (row.b : ℝ) - (row.bPrime : ℝ) + predictionA1 row + predictionKappa < 0 := by
      have hκ : 0 < predictionKappa := predictionKappa_pos
      linarith
    have heq : ∀ᶠ N : ℕ in atTop,
        (signBPrime row N / signB row N) *
          (2 * (C * predictionTarget row N 1)) * (predictionP row + 1) =
        2 * C * (predictionP row + 1) *
          (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ) + predictionA1 row + predictionKappa) := by
      filter_upwards [hNge1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hrat := signBPrime_div_signB_eq_rpow row hN1
      have ht1 : predictionTarget row N 1 =
          (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
        simp [predictionTarget]
      rw [hrat, ht1]
      calc (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ)) *
            (2 * (C * (N : ℝ) ^ (predictionA1 row + predictionKappa))) *
            (predictionP row + 1)
          = (2 * C * (predictionP row + 1)) *
              ((N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ)) *
                (N : ℝ) ^ (predictionA1 row + predictionKappa)) := by ring
        _ = 2 * C * (predictionP row + 1) *
              (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ) +
                predictionA1 row + predictionKappa) := by
            rw [← Real.rpow_add hNpos]
            ring
    have hlim : Tendsto (fun N : ℕ =>
        2 * C * (predictionP row + 1) *
          (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ) + predictionA1 row + predictionKappa))
        atTop (𝓝 0) := by
      have h := (tendsto_nat_rpow_zero_of_neg hexp).const_mul
        (2 * C * (predictionP row + 1))
      simpa using h
    exact hlim.congr' (heq.mono fun N hN => hN.symm)
  have hsum := ht0.add htb
  have hquarter : ∀ᶠ N : ℕ in atTop,
      (signBPrime row N / signB row N) *
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1)) * (predictionP row + 1) < 1 / 4 := by
    have hlim_half : Tendsto (fun N : ℕ =>
        (signBPrime row N / signB row N) *
          (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
            2 * (C * predictionTarget row N 1)) * (predictionP row + 1))
        atTop (𝓝 0) := by
      have hcollapse : (fun N : ℕ =>
          (signBPrime row N / signB row N) *
            (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
              2 * (C * predictionTarget row N 1)) * (predictionP row + 1)) =
          fun N : ℕ =>
            (signBPrime row N / signB row N) *
              (2 * (signB row N / signBPrime row N) *
                (C * predictionTarget row N 0)) * (predictionP row + 1) +
            (signBPrime row N / signB row N) *
              (2 * (C * predictionTarget row N 1)) * (predictionP row + 1) := by
        funext N; ring
      rw [hcollapse]
      simpa using hsum
    exact hlim_half.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hquarter, hNge1] with N hNq hN1
  have hbpos : 0 < signB row N := signB_pos' row hN1
  have hmul := mul_le_mul_of_nonneg_left hNq.le hbpos.le
  have hleft : signB row N *
      ((signBPrime row N / signB row N) *
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1)) * (predictionP row + 1)) =
      signBPrime row N *
        (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1)) * (predictionP row + 1) := by
    field_simp [hbpos.ne']
  rw [hleft] at hmul
  linarith

end RieszChaos
