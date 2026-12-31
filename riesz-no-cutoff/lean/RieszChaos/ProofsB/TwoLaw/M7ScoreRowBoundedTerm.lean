module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.RowBoundedTerm
public import RieszChaos.ProofsB.TwoLaw.S10S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.RowBoundedTerm`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

set_option maxHeartbeats 400000 in
lemma integrable_goodTermGen_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw (lawN N) s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    Integrable (goodTermGen α T f χ row flow n s N i j u θ A)
      (productLaw (lawN N) s N) := by
  classical
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hExtmeas : Measurable (fun Z : Config N =>
      goodTermExtGen α T f χ row flow n s N i j u θ A Z) :=
    (goodTermExtGen_measurable (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hχ hN i j hθ_meas hAmeas).comp (measurable_id.prodMk measurable_const)
  have hGoodmeas : Measurable (fun Z : Config N =>
      goodTermGen α T f χ row flow n s N i j u θ A Z) := by
    have heq : (fun Z : Config N =>
        goodTermGen α T f χ row flow n s N i j u θ A Z) =
        fun Z : Config N =>
          goodTermExtGen α T f χ row flow n s N i j u θ A Z := by
      funext Z
      exact goodTermExtGen_eq (α := α) (T := T) (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s) (N := N)
        (i := i) (j := j) (u := u) (θ := θ) (A := A) (Z := Z)
        hχ hN hu.1
    rw [heq]
    exact hExtmeas
  have hAintM : Integrable (fun Z : Config N => M * A Z) (productLaw (lawN N) s N) :=
    hAint.const_mul M
  refine hAintM.mono' hGoodmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have h := goodTermExtGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hrow hN i j hθ0 hθ1 hA0 hu Z
  have hEq := goodTermExtGen_eq (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    (i := i) (j := j) (u := u) (θ := θ) (A := A) (Z := Z)
    hχ hN hu.1
  have hnn : 0 ≤ goodTermGen α T f χ row flow n s N i j u θ A Z := by
    rw [hEq]; exact h.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hEq]
  simpa [M, c1, c2] using h.2

lemma intervalIntegrable_goodTermGen_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw (lawN N) s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, goodTermGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw (lawN N) s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hFmeas := goodTermExtGen_measurable (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hN i j hθ_meas hAmeas
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ goodTermExtGen α T f χ row flow n s N i j u θ A Z ∧
        goodTermExtGen α T f χ row flow n s N i j u θ A Z ≤ M * A Z := by
    intro u hu Z
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have h := goodTermExtGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hχ hrow hN i j hθ0 hθ1 hA0 huIcc Z
    simpa [M, c1, c2] using h
  have hIntExt : IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, goodTermExtGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw (lawN N) s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw (lawN N) s N)
      (F := fun Z u => goodTermExtGen α T f χ row flow n s N i j u θ A Z)
      (A := A) (H := signH row N) (M := M)
      hH0 hM0 hFmeas hAint hA0 hbound
  refine hIntExt.congr_uIoo ?_
  intro u hu
  have hmin : min (0 : ℝ) (signH row N) = 0 := min_eq_left hH0
  have hlt : 0 < u := by
    have := hu.1
    rw [hmin] at this
    exact this
  have hu0 : 0 ≤ u := le_of_lt hlt
  have hEt := m3_transEtaExt_eq hχ row hN hu0
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  unfold goodTermExtGen goodTermGen
  rw [hEt]

lemma intervalIntegrable_tinyGen_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : GPack α T f lawN lawD) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N)
    {θ : Config N → ℝ} (hθ_meas : Measurable θ)
    (hθ0 : ∀ Z, 0 ≤ θ Z) (hθ1 : ∀ Z, θ Z ≤ 1)
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw (lawN N) s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N, tinyTermGen α T f χ row flow n s N i j u θ A Z
        ∂(productLaw (lawN N) s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    isProbabilityMeasure_vlasovMeasure_of_base_gen hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw (lawN N) s N) := by
    rw [productLaw_eq_pi_gen (lawN := lawN)]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw (lawN N) s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hFmeas := tinyTermGen_measurable_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hN i j hθ_meas hAmeas
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ tinyTermGen α T f χ row flow n s N i j u θ A Z ∧
        tinyTermGen α T f χ row flow n s N i j u θ A Z ≤ M * A Z := by
    intro u hu Z
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨le_of_lt hu.1, hu.2⟩
    have h := tinyTermGen_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hrow hN i j hθ0 hθ1 hA0 huIcc Z
    simpa [M, c1, c2] using h
  exact m3_intervalIntegrable_inner_of_dom (μ := productLaw (lawN N) s N)
    (F := fun Z u => tinyTermGen α T f χ row flow n s N i j u θ A Z)
    (A := A) (H := signH row N) (M := M)
    hH0 hM0 hFmeas hAint hA0 hbound

end RieszChaos.ProofsB.S11RowMigrate
