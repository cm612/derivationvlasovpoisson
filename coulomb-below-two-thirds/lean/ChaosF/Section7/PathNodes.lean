module

public import ChaosF.Section7.Proofs.PthMarkerExcess
public import ChaosF.Section7.Proofs.PthOmittedThird
public import ChaosF.Section7.Proofs.PthMultExcess
public import ChaosF.Section7.Proofs.PthOmittedStep
public import ChaosF.Section7.Proofs.PthSuffixCompare
public import ChaosF.Section7.Proofs.PthMarkDevOuter
public import ChaosF.Section7.Proofs.PthPropagation
public import ChaosF.Section7.Proofs.PthRefinedPointwise
public import ChaosF.Section7.Proofs.PthOmittedSuffix
public import ChaosF.Section7.Proofs.PthLargeDisplacement
public import ChaosF.Section7.Proofs.PthDirectPair
public import ChaosF.Section7.Proofs.PthWorkDiff
public import ChaosF.Section7.Proofs.PthSuffixInner
public import ChaosF.Section7.Proofs.PthStepRegular
public import ChaosF.Section7.Proofs.PthSuffixRegular
public import ChaosF.Section7.Proofs.PthCoefChange
public import ChaosF.Section7.Proofs.PthPathCompare
public import ChaosF.Section7.Proofs.PthShiftSmall
public import ChaosF.Section7.Proofs.PthUnclipped
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section7.Proofs.SmallUpToAdd
public import ChaosF.Section7.RestartDefs

/-! # Part F, Sections 7-8: the comparison of the forecasts along a path (L7207-8412)

All statements but the last ones are deterministic, for a path with `PathData` (the tests on both arrays hold).  The arrays are `Z a` with the position variations `U` (zero on inner steps) and `Z b₁`.
The scheme: `Σ μ m w` on the two arrays differ by the excess of the markers (`marker_excess`), of the multipliers (`mult_excess`), and, with the smaller weights, by the difference of the works.  Pairs are left out in symmetric families
`Q` of allowed cost.  For the others `work_diff` reduces to the difference of the positions at the visits, `path_diff` splits it into the step remainder, the direct force, the past and the suffix, and these are bounded by `omitted_*`, `propagation`, `direct_pair`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

open S6

variable (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)

/-! ## The difference of the works of one pair -/

/-- **Unclipped predictors** (L8263-8300): if the multiplier is positive the denominator of the predictor is one. -/
theorem unclipped (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z _ _ _ _ _ _ _ S =>
    ∀ back, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z back i j → F.den (L.I.from' back) (Z (L.I.from' back)) i j = 1 ∧ F.den (L.I.from' back) (Z (L.I.from' back)) j i = 1 :=
  ChaosF.Proofs.pth_unclipped P Bs T pad Cf cf χ hP hχ

/-- **The variation `Q`** (L8990-9010): for a positive multiplier it is small compared to `ρ`, its velocity is small compared to `b`, and it vanishes at `b₁`. -/
theorem shift_small (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ _ c _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < mu F L Z false i j → dzQ F L U (Z L.I.a) i j L.I.b = 0 ∧ ∃ Q' : ℝ → Pos, Continuous Q' ∧ ∀ t ∈ Icc L.I.b L.T',
      HasDerivWithinAt (dzQ F L U (Z L.I.a) i j) (Q' t) (Icc L.I.b L.T') t ∧ ‖dzQ F L U (Z L.I.a) i j t‖ ≤ (N : ℝ) ^ (-c) * scRho N ∧ ‖Q' t‖ ≤ (N : ℝ) ^ (-c) * scBf N :=
  ChaosF.Proofs.pth_shift_small P Bs T pad Cf cf χ hP hχ

/-- **The exact difference of two predictors** (L8263-8290).  Integrate the physical equation from `a` to `b₁` with the weight `t - u ≤ ℓ`; the free part and the mean fields cancel.  For the weights from `b₁` the reference forces from `b₁` are inserted on the step. -/
theorem path_diff (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U _ _ _ _ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Active F L Z i j → ∀ t ∈ Icc L.I.b L.T', ∀ back, ‖yv F L Z U false i j t - yv F L Z U true i j t‖ ≤
      L.ℓ * (stepRem F L Z back Finset.univ i j + stepRem F L Z back Finset.univ j i + sufDiff F L Z U Finset.univ i j + sufDiff F L Z U Finset.univ j i +
        if back then pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i else 0) + 2 * dirImp F L Z i j t :=
  ChaosF.Proofs.pth_path_diff P Bs T pad Cf cf χ hP hχ

/-- **The difference of the works** (L8290-8330 and `translation` majorants): on each shell `z` the difference of the kernels is bounded by two majorants, each supported on a visit in its own array; projection on the relative velocity; the coefficient changes
by `≤ Λ (δ_i + δ_j)`, also through the speed cutoff at speeds comparable to `b`. -/
theorem work_diff (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → |pairWork F L Z U false i j - pairWork F L Z U true i j| ≤
      Λ₂ * ∑ z ∈ shells F.E N, ∑ back : Bool, let Zs := Z (L.I.from' back); let y := yv F L Z U back; let J := Icc L.I.b L.T'
        (Ww F L back Zs y κ z J i j * sSup (insert 0 ((fun t => ‖yv F L Z U false i j t - yv F L Z U true i j t‖) '' {t ∈ J | ‖y i j t‖ ≤ κ * z})) +
          Uw F L back Zs y κ z J i j / min 1 (spd F L back Zs i j) * (dvv F L Z i + dvv F L Z j)) :=
  ChaosF.Proofs.pth_work_diff P Bs T pad Cf cf χ hP hχ

/-- **The change of the coefficient** (L8330-8352): Cauchy-Schwarz with the square estimates of the visits and of the step list, `√(τ h) ≪ p h`. -/
theorem coef_change (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ _ _ _ c _ S => ∀ back, ∀ z ∈ Icc (F.E.ε N) (scRho N),
    ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back (Z (L.I.from' back)) (yv F L Z U back) κ z (Icc L.I.b L.T') i j / min 1 (spd F L back (Z (L.I.from' back)) i j) * (dvv F L Z i + dvv F L Z j) ≤ tiny L c :=
  ChaosF.Proofs.pth_coef_change P Bs T pad Cf cf χ hP hχ

/-! ## Exclusions -/

/-- **Large displacements** (L7207-7300, 7342-7440).  On an array with positive weights, a pair which is not regular has one of the edges of `StrongEdges`: by `pointwise` a large `δ_r` gives an edge with `y u ≤ Λ q τ/R`, and the marker excludes third labels
within `2R`; the impact radii in both directions are comparable by `relative` and `contact`. -/
theorem large_displacement (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U _ K c' Λ₂ c _ S =>
    Cheap F L Z U Λ₂ c S fun i j => ¬ RegPair F L Z K c' S i j :=
  ChaosF.Proofs.pth_large_displacement P Bs T pad Cf cf χ hP hχ

/-- **Omitted sources on the suffix** (`new:arbitrary`, L7442-7505). -/
theorem omitted_suffix (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * (sufDiff F L Z U Sᶜ i j + sufDiff F L Z U Sᶜ j i) :=
  ChaosF.Proofs.pth_omitted_suffix P Bs T pad Cf cf χ hP hχ

/-- **Omitted sources on the step** (L7507-7560): the pairs with a target within `2h` of an omitted path cost `P_I F_z q/z`; for the others the column sums of the secant kernel are `≤ Λ F_z q/h³`. -/
theorem omitted_step (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ * (stepRem F L Z back Sᶜ i j + stepRem F L Z back Sᶜ j i + pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i) :=
  ChaosF.Proofs.pth_omitted_step P Bs T pad Cf cf χ hP hχ

/-- **Omitted sources at the target, inside `δ_i`** (the same estimate for the exterior force differences `miss`). -/
theorem omitted_miss (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun _ _ i j => L.ℓ * ∑ back : Bool, (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ i + L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back S₀ j) :=
  ChaosF.Proofs.pth_omitted_miss P Bs T pad Cf cf χ hP hχ

/-- **Omitted sources at the third label, inside `δ_k`** (L7955-7998), with `L₀ = N^{0.02}`: dense shells by the columns and `missplus`; on sparse shells the pairs adjacent to a source `k` within `2h` of an omitted path are dropped. -/
theorem omitted_third (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k *
      ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ k :=
  ChaosF.Proofs.pth_omitted_third P Bs T pad Cf cf χ hP hχ

/-! ## Propagation of the step errors -/

/-- **The refined pointwise bound** (L7565-7600): the exterior impulse is kept as `𝒜_i` of the array on which it is tested, with `𝒜 ≤ Λ√(qh)` for the annulus; matrix terms and omitted sources are kept. -/
theorem refined_pointwise (hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z _ Λ₂ S₀ S =>
    ∀ back, let Zs := Z (L.I.from' back); DevBound F L back Zs Λ₂ S₀ (fun r => if r ∈ S₀ then dvv F L Z r else 0) ∧
      ∀ i ∈ S, dvv F L Z i ≤ Λ₂ * (extA F L χ back Zs i + L.sq + matT F L back Zs L.I.d S₀ (dvv F L Z) i + ∑ l ∈ S₀.erase i, bn F L back Zs S₀ i l +
        ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i) :=
  ChaosF.Proofs.pth_refined_pointwise P Bs T pad Cf cf χ hP hχ

/-- **`new:prop`** (L7562-7960), with the full capped kernel and the outside factor `L_time = ℓ h₁/τ`: from `refined_pointwise`, `PropSums`, `omitted_miss`, `omitted_third`.  Since `h ≤ h₁` it covers the third choice of `Θ` with the outside factor `ℓ`. -/
theorem propagation (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.Ltime * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k) + Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) j k * (dvv F L Z j + dvv F L Z k)) :=
  ChaosF.Proofs.pth_propagation P Bs T pad Cf cf χ hP hχ (omitted_miss P Bs T pad Cf cf χ hP hχ) (omitted_third P Bs T pad Cf cf χ hP hχ)

/-- **Regular sources on the step** (L8006-8030): the marker keeps them outside `2R`, where `K_ε = K_R`; derivative bound or size bounds; the entries are uncapped where the multiplier is positive. -/
theorem step_regular (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z _ _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * (stepRem F L Z back S i j + pastDiff F L Z S i j) ≤
      Λ₂ * (L.Ltime * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k)) :=
  ChaosF.Proofs.pth_step_regular P Bs T pad Cf cf χ hP hχ

/-- **Regular sources on the suffix** (L8300-8312, 9632-9645). -/
theorem suffix_regular (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * sufDiff F L Z U S i j ≤
      Λ₂ * (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k)) :=
  ChaosF.Proofs.pth_suffix_regular P Bs T pad Cf cf χ hP hχ

/-- **The direct force of the partner** (L8300-8330), at the times of a visit in the array of the weight. -/
theorem direct_pair (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun F L Z U κ K c' Λ₂ c _ S =>
    SmallUpTo F L Z U κ K c' Λ₂ c S fun back z i j => sSup (insert 0 ((fun t => dirImp F L Z i j t) '' {t ∈ Icc L.I.b L.T' | ‖yv F L Z U back i j t‖ ≤ κ * z})) :=
  ChaosF.Proofs.pth_direct_pair P Bs T pad Cf cf χ hP hχ

/-! ## Excess of the weights -/

/-- **The displacement in the marker estimate on outer steps** (L8130-8170): without slow encounters below `2D`, and at distance `≥ h` from the omitted paths, the exterior part of the displacement is `≤ Λ h a_mark`, `a_mark = D + p₊ q/h² + q/(h d u_m)`. -/
theorem mark_dev_outer (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z _ _ _ _ Λ₂ _ S₀ S => L.Outer →
    ∀ i ∈ S, (∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, L.I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back, L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖) →
      ∀ back, ¬ SlowAt F L back (Z (L.I.from' back)) S₀ i → dvv F L Z i ≤ Λ₂ * (L.I.h * (scD N + pPlus L.I.h N * charge N / L.I.h ^ 2 + charge N / (L.I.h * L.I.d * scum N)) + ∑ l ∈ S₀.erase i, bn F L back (Z (L.I.from' back)) S₀ i l) :=
  ChaosF.Proofs.pth_mark_dev_outer P Bs T pad Cf cf χ hP hχ

/-- **The excess of the marker** (L8055-8262): factors which change have an encounter within `5R` near the step; targets near the omitted paths pay `h'/τ`; for the others `mark_dev_outer` (or `a₁` on inner steps) and `MarkSums`. -/
theorem marker_excess (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      mu F L Z back i j * (mk F L Z back i j - min (mk F L Z false i j) (mk F L Z true i j)) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c :=
  ChaosF.Proofs.pth_marker_excess P Bs T pad Cf cf χ hP hχ

/-- **The excess of the multiplier** (L8353-8412): a changing factor changes by `O(1/D_ℓ)` if the displacements are `≤ R/D_ℓ`; otherwise there is a strong past edge (`MultSums`). -/
theorem mult_excess (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      (mu F L Z back i j - min (mu F L Z false i j) (mu F L Z true i j)) * min (mk F L Z false i j) (mk F L Z true i j) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c :=
  ChaosF.Proofs.pth_mult_excess P Bs T pad Cf cf χ hP hχ

/-! ## Assembly -/

/-- Two families of errors with small sums: the union of the two exceptional families of pairs serves for the sum. -/
theorem SmallUpTo.add {F : Pred} {N : ℕ} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos} {κ K c' Λ Λ' c c₁ c₂ : ℝ} {S : Finset (Fin N)} {X X' : Bool → ℝ → Fin N → Fin N → ℝ}
    (hN : 1 ≤ N) (hh : 0 ≤ L.I.h) (hP : 0 ≤ L.I.P) (hs : 0 ≤ sStar2 F.E N) (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hc₁ : 2 * c ≤ c₁) (hc₂ : 2 * c ≤ c₂) (h2 : 2 ≤ (N : ℝ) ^ c)
    (hmu : ∀ back, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ mu F L Z back i j * mk F L Z back i j) (hX : ∀ back z, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ X back z i j) (hX' : ∀ back z, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ X' back z i j)
    (h₁ : SmallUpTo F L Z U κ K c' Λ c₁ S X) (h₂ : SmallUpTo F L Z U κ K c' Λ' c₂ S X') : SmallUpTo F L Z U κ K c' (Λ + Λ') c S fun back z i j => X back z i j + X' back z i j :=
  ChaosF.Proofs.smallUpTo_add_proof hN hh hP hs hΛ hΛ' hc₁ hc₂ h2 hmu hX hX' h₁ h₂

/-- **Stability of the Vlasov flow** (L8312-8325): without variation the deviation on the suffix is bounded by the deviation at `b`.  Then `ℓ²/τ = L_time` on the inner level reduces the suffix to `propagation`. -/
theorem err_le_dvv (hP : P.Ok) (hχ : RadialCutoff χ) : AlongList P Bs T pad Cf cf χ fun {N} F L Z U Λ₂ _ S => L.InnerL → (∀ i t, U i t = 0) → ∀ i ∈ S, err F L Z U i ≤ Λ₂ * dvv F L Z i :=
  ChaosF.Proofs.err_le_dvv_proof P Bs T pad Cf cf χ hP hχ

/-- **The comparison of the two arrays on the suffix**, if the propagated errors `err` are small in the weighted norm. -/
theorem suffix_compare (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c _ S => ∀ Λ₃ c₃ : ℝ, c₃ ≤ c → Λ₂ ≤ Λ₃ →
    SmallUpTo F L Z U κ K c' Λ₃ c₃ S (fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
      (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k))) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * Λ₃ * (L.I.P * sStar2 F.E N + tiny L c₃) :=
  ChaosF.Proofs.pth_suffix_compare P Bs T pad Cf cf χ hP hχ (large_displacement P Bs T pad Cf cf χ hP hχ) (omitted_suffix P Bs T pad Cf cf χ hP hχ) (omitted_step P Bs T pad Cf cf χ hP hχ) (propagation P Bs T pad Cf cf χ hP hχ) (marker_excess P Bs T pad Cf cf χ hP hχ) (mult_excess P Bs T pad Cf cf χ hP hχ)

/-- **Inner level**: `U = 0`, `err_le_dvv`, and `ℓ²/τ = L_time`, so `propagation` applies. -/
theorem suffix_inner (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.InnerL → (∀ i t, U i t = 0) →
    ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
      Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c :=
  ChaosF.Proofs.pth_suffix_inner P Bs T pad Cf cf χ hP hχ (propagation P Bs T pad Cf cf χ hP hχ) (suffix_compare P Bs T pad Cf cf χ hP hχ)

end S7

end ChaosF
