module

public import ChaosF.Section7.Proofs.PthCompareFinish
public import ChaosF.Section7.Proofs.PthPathCompare
public import ChaosF.Section7.Proofs.PthWorkDiff
public import ChaosF.Section7.Proofs.PthCoefChange
public import ChaosF.Section7.Proofs.PthStepRegular
public import ChaosF.Section7.Proofs.PthSuffixRegular
public import ChaosF.Section7.Proofs.PthDirectPair

/-! # Comparison of the two weighted works on the suffix (L8263–8412) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_suffix_compare (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ)
    (h_large_displacement : AlongPath P Bs T pad Cf cf χ fun F L Z U _ K c' Λ₂ c _ S =>
    Cheap F L Z U Λ₂ c S fun i j => ¬ RegPair F L Z K c' S i j)
    (h_omitted_suffix : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i))
    (h_omitted_step : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ * (stepRem F L Z back Sᶜ i j + stepRem F L Z back Sᶜ j i + pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i))
    (h_propagation : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k)))
    (h_marker_excess : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      mu F L Z back i j * (mk F L Z back i j - min (mk F L Z false i j) (mk F L Z true i j)) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c)
    (h_mult_excess : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      (mu F L Z back i j - min (mu F L Z false i j) (mu F L Z true i j)) * min (mk F L Z false i j) (mk F L Z true i j) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c _ S => ∀ Λ₃ c₃ : ℝ, c₃ ≤ c → Λ₂ ≤ Λ₃ →
    SmallUpTo F L Z U κ K c' Λ₃ c₃ S (fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * Λ₃ * (L.I.P * sStar2 F.E N + tiny L c₃) := by
  have H_path_diff : AlongPath P Bs T pad Cf cf χ pth_need_path_diff :=
    pth_path_diff P Bs T pad Cf cf χ hP hχ
  have H_work_diff : AlongPath P Bs T pad Cf cf χ pth_need_work_diff :=
    pth_work_diff P Bs T pad Cf cf χ hP hχ
  have H_coef_change : AlongPath P Bs T pad Cf cf χ pth_need_coef_change :=
    pth_coef_change P Bs T pad Cf cf χ hP hχ
  have H_large_displacement : AlongPath P Bs T pad Cf cf χ pth_need_large_displacement :=
    h_large_displacement
  have H_omitted_suffix : AlongPath P Bs T pad Cf cf χ pth_need_omitted_suffix :=
    h_omitted_suffix
  have H_omitted_step : AlongPath P Bs T pad Cf cf χ pth_need_omitted_step :=
    h_omitted_step
  have H_propagation : AlongPath P Bs T pad Cf cf χ pth_need_propagation :=
    h_propagation
  have H_step_regular : AlongPath P Bs T pad Cf cf χ pth_need_step_regular :=
    pth_step_regular P Bs T pad Cf cf χ hP hχ
  have H_suffix_regular : AlongPath P Bs T pad Cf cf χ pth_need_suffix_regular :=
    pth_suffix_regular P Bs T pad Cf cf χ hP hχ
  have H_direct_pair : AlongPath P Bs T pad Cf cf χ pth_need_direct_pair :=
    pth_direct_pair P Bs T pad Cf cf χ hP hχ
  have H_marker_excess : AlongPath P Bs T pad Cf cf χ pth_need_marker_excess :=
    h_marker_excess
  have H_mult_excess : AlongPath P Bs T pad Cf cf χ pth_need_mult_excess :=
    h_mult_excess
  exact pth_compare_finish hP (pth_compare_join
    (pth_compare_join
      (pth_compare_join
        H_path_diff
        (pth_compare_join
          H_work_diff
          H_coef_change))
      (pth_compare_join
        H_large_displacement
        (pth_compare_join
          H_omitted_suffix
          H_omitted_step)))
    (pth_compare_join
      (pth_compare_join
        H_propagation
        (pth_compare_join
          H_step_regular
          H_suffix_regular))
      (pth_compare_join
        H_direct_pair
        (pth_compare_join
          H_marker_excess
          H_mult_excess))))

end ChaosF.Proofs
