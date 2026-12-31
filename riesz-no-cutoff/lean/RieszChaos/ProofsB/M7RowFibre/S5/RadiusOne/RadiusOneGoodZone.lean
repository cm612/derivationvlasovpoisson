module

public import RieszChaos.ProofsB.M7RowFibre.S5.RadiusOne.RadiusOneGood
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S3.GoodRowDefs
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneGood
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneGoodZone
public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageScalingAdapter
public import RieszChaos.ProofsB.S7.S7Core


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace


namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos
open RieszChaos.ProofsB.S7


noncomputable def m7rf_fiberGoodZone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) : Set Phase :=
  {z' | ∃ z : Phase,
    fiberGoodRow α T f χ row flow n s N i j Z z ∧
    fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1}


lemma m7rf_fiberGoodZone_good_zone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) :
    ∀ z z' : Phase,
      fiberGoodRow α T f χ row flow n s N i j Z z →
      fiberScaledDist (signBPrime row N) (signH row N) z z' ≤ 1 →
      z' ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z := by
  intro z z' hz hdist
  exact ⟨z, hz, hdist⟩


lemma m7rf_fiberGood_mem_fiberGoodZone
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (Z : Config N) {z : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z) :
    z ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z :=
  ⟨z, hz, by rw [fiberScaledDist_self]; norm_num⟩


theorem m7rf_eventually_fiberGoodZone_radius_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ),
        (∀ z' ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (∑ k ∈ predictionIndexSet i j,
            predictionHAt row N (signB row N) flow.Φ s
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) z'))
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
            2 * predictionTarget row N 0) ∧
        (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
          ∀ z' ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
            ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z t) q)
              (scalePhase (signBPrime row N) (signH row N) z')‖ ≤
              m2Dstar (α := α) (T := T) (f := f) hf row N 1
                (forceOrderOneMajorant α χ hχ row)) := by
  filter_upwards [eventually_ge_atTop 1,
    m7rf_eventually_testedFamily_local_deriv_bounds_of_good_radius_one
      (flow := flow) hα hχ hf hrow hd hdα] with N hNle hN
  intro s hs hT i j hij Z n
  constructor
  · intro z' hz'
    obtain ⟨z, hzgood, hdist⟩ := hz'
    let W : Config N := Function.update Z j z
    have hgoodW : PredictionGoodRow 1 α T f χ row flow s N W := hzgood
    have hWj : W j = z := by simp [W]
    have hgoodZone := hN s hs hT W hgoodW n i j j i
      (Or.inr rfl) (Or.inl rfl) hij.symm
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hNle
    have hhpos : 0 < signH row N := signH_pos'' row hNle
    have hsymm : fiberScaledDist (signBPrime row N) (signH row N) z' z ≤ 1 := by
      rwa [fiberScaledDist_symm_m2]
    have hmem : scalePhase (signBPrime row N) (signH row N) z' ∈
        Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (W j)) 1 := by
      rw [hWj]
      exact (RieszChaos.ProofsB.S5TwoPreimage.fiberScaledDist_le_one_iff_mem_closedBall
        (signBPrime row N) (signH row N) hbpos hhpos z' z).mp hsymm
    have hsum := hgoodZone.1 (scalePhase (signBPrime row N) (signH row N) z') hmem
    have hsum' : (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s z'
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        2 * predictionTarget row N 0 := by
      refine le_trans ?_ hsum
      refine Finset.sum_le_sum fun k hk => ?_
      have hkj : k ≠ j := (mem_predictionIndexSet.mp hk).2
      have hWk : W k = Z k := by
        dsimp [W]
        simp [hkj]
      have hzun : unscalePhase (signBPrime row N) (signH row N)
          (scalePhase (signBPrime row N) (signH row N) z') = z' :=
        unscalePhase_scalePhase hbpos.ne' hhpos.ne' z'
      rw [hWk, hzun]
    simpa [unscalePhase_scalePhase hbpos.ne' hhpos.ne'] using hsum'
  · intro t ht q hq z' hz'
    obtain ⟨z, hzgood, hdist⟩ := hz'
    let W : Config N := Function.update Z j z
    have hgoodW : PredictionGoodRow 1 α T f χ row flow s N W := hzgood
    have hWj : W j = z := by simp [W]
    have hgoodZone := hN s hs hT W hgoodW n i j j i
      (Or.inr rfl) (Or.inl rfl) hij.symm
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hNle
    have hhpos : 0 < signH row N := signH_pos'' row hNle
    have hsymm : fiberScaledDist (signBPrime row N) (signH row N) z' z ≤ 1 := by
      rwa [fiberScaledDist_symm_m2]
    have hmem : scalePhase (signBPrime row N) (signH row N) z' ∈
        Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (W j)) 1 := by
      rw [hWj]
      exact (RieszChaos.ProofsB.S5TwoPreimage.fiberScaledDist_le_one_iff_mem_closedBall
        (signBPrime row N) (signH row N) hbpos hhpos z' z).mp hsymm
    have hderiv := hgoodZone.2 t ht q hq
      (scalePhase (signBPrime row N) (signH row N) z') hmem
    have hfun : testedFamily α χ row flow.Φ n s N i j j W t =
        testedFamily α χ row flow.Φ n s N i j j Z t := by
      funext r w
      exact testedFamily_update_j (flow := flow) n s N i j Z z t r w
    rw [hfun] at hderiv
    exact hderiv


theorem m7rf_eventually_fiberGoodZone_deriv_bound_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ),
        ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
          ∀ z' ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
            ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z t) q)
              (scalePhase (signBPrime row N) (signH row N) z')‖ ≤
              max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 := by
  have hM : 0 ≤ forceOrderOneMajorant α χ hχ row :=
    forceOrderOneMajorant_nonneg hα hχ row hd
  filter_upwards [m7rf_eventually_fiberGoodZone_radius_one
      (flow := flow) hα hχ hf hrow hd hdα,
    eventually_m2Dstar_le (α := α) (T := T) (f := f) hf row hrow
      (M := forceOrderOneMajorant α χ hχ row) hM]
    with N hzone hD
  intro s hs hT i j hij Z n t ht q hq z' hz'
  exact (hzone s hs hT i j hij Z n).2 t ht q hq z' hz' |>.trans hD


end RieszChaos.ProofsB.M2RadiusOne
