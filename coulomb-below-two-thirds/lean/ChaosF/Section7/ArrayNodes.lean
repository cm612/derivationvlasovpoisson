module

public import ChaosF.Section7.Proofs.MatrixSumFinal
public import ChaosF.Section7.Proofs.W1NearFinal
public import ChaosF.Section7.Proofs.ArrExtSum
public import ChaosF.Section7.Proofs.ArrRepeatedSum
public import ChaosF.Section7.Proofs.StgAll
public import ChaosF.Section7.Proofs.ArrTubesTest
public import ChaosF.Section7.Proofs.MksAll
public import ChaosF.Section7.Proofs.MltSMain
public import ChaosF.Section7.Proofs.ArrVisitsTest
public import ChaosF.Section7.Proofs.ArrTests
public import ChaosF.Section7.Proofs.AnnOmission
public import ChaosF.Section7.Proofs.ArrWeightedImpulse
public import ChaosF.Section7.Proofs.ArrProbeDisjoint
public import ChaosF.Section7.Proofs.TwoVisit
public import ChaosF.Section7.Proofs.OverlapVisit
public import ChaosF.Section7.Proofs.TupleTrim
public import ChaosF.Section7.RestartDefs

/-! # Part F, Sections 7-8: positive tests on one array (L6577-6915, 7207-7480, 7562-7960, 8060-8412)

All statements are for the product law at one end of the step (`OnArray`).  The general tools are `probe_disjoint` (`new:probe` for tuples with auxiliary labels) and `tuple_trim`; the means are integrals over independent marks on Vlasov paths.
In a sum over dyadic scales each class with expected number `≥ p` is bounded by the number of disjoint tuples times the degree, and each class with expected number `≤ p` is removed by deleting `≤ Λ p` labels.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

open S6

/-! ## Tools -/

/-- **Trimming** (L6640-6655): if a family of `n`-tuples has at most `K` pairwise disjoint members, it is met by `n K` labels, and it has at most `n K D` members when each label lies in `≤ D` of them. -/
theorem tuple_trim {V : Type*} [Fintype V] (n K : ℕ) (𝒯 : Finset (Fin n → V)) (hn : 1 ≤ n) (hK : ∀ 𝒟 ⊆ 𝒯, (∀ τ ∈ 𝒟, ∀ τ' ∈ 𝒟, τ ≠ τ' → ∀ i j, τ i ≠ τ' j) → 𝒟.card ≤ K) :
    (∃ O : Finset V, O.card ≤ n * K ∧ ∀ τ ∈ 𝒯, ∃ i, τ i ∈ O) ∧ ∀ D : ℕ, (∀ v, (𝒯.filter fun τ => ∃ i, τ i = v).card ≤ D) → 𝒯.card ≤ n * K * D :=
  ChaosF.Proofs.tuple_trim_proof n K 𝒯 hn hK

/-- **`new:probe` for tuples** (L6577-6655).  Tuples of `n + 2` distinct labels; the labels in the slots `0, 1` make a fine visit in `[b₁, T']` to the radius `κ z`; the marks satisfy `Q`; `Q'` contains `Q` after a change of the position in the slot `1` by `≤ 3R`.
If `m` bounds the expected number of tuples with `Q'` and a coarse visit to `20 R`, then `k` disjoint tuples exist with probability `≤ (C (z/R)² m)^k / k!`.  Proof: offsets at the slots `1` only, `probe_product` with the other positions frozen, then independence of the coarse marks. -/
theorem probe_disjoint (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ Q Q' : (Fin (n + 2) → Phase) → Prop, MeasurableSet {w | Q' w} → (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          {w | Q' w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧ ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
            ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal m →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
        productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry M) ∧
          ∀ e, Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧ Q fun r => Z (M e r)} ≤ ENNReal.ofReal ((C * (z / scRf N) ^ 2 * m) ^ k / k.factorial) :=
  ChaosF.Proofs.arr_probe_disjoint P hP Bs T pad Cf cf κ hκ n

/-- **Visits to two given paths on the two sides of an end of the step** (L7690-7760): for `v ≤ h w` and `y ≤ τ u`, the mark `k` passes a given path `w₁` within `v` at relative speed `≤ w` during the step and a given path `w₂` within `y`
at relative speed `≤ u` during the rest of `[α, θ]` with probability `≤ C min(y,v)² max(y,v) w² u`. -/
theorem two_sided_visit (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (s α a b θ : ℝ), 0 ≤ α → α ≤ a → a ≤ b → b ≤ θ → θ ≤ T → θ - α ≤ 1 / C → (s = a ∨ s = b) → ∀ (w₁ w₂ : Phase) (v w y u : ℝ), 0 < v → 0 < y → v ≤ (b - a) * w → y ≤ (θ - α) * u → w ≤ 1 → u ≤ 1 →
      RepulsiveChaos.markLaw E.f s {ζ | (∃ t ∈ Icc a b, ‖(E.φ t s ζ - E.φ t s w₁).1‖ ≤ v ∧ ‖(E.φ t s ζ - E.φ t s w₁).2‖ ≤ w) ∧ ∃ t ∈ Icc α a ∪ Icc b θ, ‖(E.φ t s ζ - E.φ t s w₂).1‖ ≤ y ∧ ‖(E.φ t s ζ - E.φ t s w₂).2‖ ≤ u} ≤
        ENNReal.ofReal (C * (min y v ^ 2 * max y v * w ^ 2 * u)) := by
  exact two_sided_visit_proof T pad Cf cf

/-- **The overlapping past entry** (L7779-7792): both visits during the step.  The past edge spends a time `v/w` in an enlarged ball; the entry of `Θ` has no duration denominator and is integrated over its time `t'`.
With `∫∫ min(w³, max(y,v)³/|t-t'|³) = O(h w² max(y,v))` over the two times. -/
theorem overlap_visit (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (s a b : ℝ), 0 ≤ a → a < b → b ≤ T → b - a ≤ 1 / C → (s = a ∨ s = b) → ∀ (w₁ w₂ : Phase) (v w y : ℝ), 0 < v → 0 < y → v ≤ (b - a) * w → w ≤ 1 →
      ∫⁻ t' in Icc a b, RepulsiveChaos.markLaw E.f s {ζ | (∃ t ∈ Icc a b, ‖(E.φ t s ζ - E.φ t s w₁).1‖ ≤ v ∧ ‖(E.φ t s ζ - E.φ t s w₁).2‖ ≤ w) ∧ ‖(E.φ t' s ζ - E.φ t' s w₂).1‖ ≤ y} ≤
        ENNReal.ofReal (C * (w / v * min y v ^ 3 * ((b - a) * w ^ 2 * max y v))) := by
  exact overlap_visit_proof T pad Cf cf

/-- **The weighted impulse estimate** (`new:weightedA`, L6700-6800), conditional on the receivers: receivers with paths `x_r` and weights `w_r` of total mass `W₀` and mass `≤ W₀ y³ + B` in balls of radius `y ≥ r₀`; independent sources `Z_l`, `l ∈ J`.
Proof: `E sup ≤ C L √(q h)` for each receiver (two-time estimate, dyadic partial intervals); replacement of one source changes the sum by `≤ D(z) + D(z')`, `sup D ≤ C L q h (W₀ + B/r₀²)`, `N E D² ≤ C L q h² W₀ (W₀ + B/r₀)`; Bernstein for martingales. -/
theorem weighted_impulse (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cw : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → ∀ (s a b h r₀ : ℝ), 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h → s ∈ Icc a b → (N : ℝ)⁻¹ ≤ h → h ≤ 1 → charge N ≤ r₀ → r₀ ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → ℝ → Pos) (w : Fin n → ℝ) (W₀ B : ℝ), (∀ r, Continuous (x r)) → (∀ r, 0 ≤ w r) → 0 ≤ B → ∑ r, w r ≤ W₀ → (∀ u ∈ Icc a b, ∀ y ≥ r₀, ∀ X : Pos, ∑ r ∈ Finset.univ.filter (fun r => ‖x r u - X‖ ≤ y), w r ≤ W₀ * y ^ 3 + B) →
        (∀ r, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, ‖x r u - x r u'‖ ≤ Cw * logScale N ^ 2 * |u - u'|) → ∀ (J : Finset (Fin N)) (t : ℝ), 1 ≤ t →
          productLaw E.f s N {Z | C * logScale N ^ m * (W₀ * Real.sqrt (charge N * h) + Real.sqrt (t * (charge N * h ^ 2 * W₀ * (W₀ + B / r₀))) + t * (charge N * h * (W₀ + B / r₀ ^ 2))) <
            ∑ r, w r * sSup ((fun τ' => ‖∫ u in a..τ', ∑ l ∈ J, (charge N • outForce χ E.ζ (E.ε N) r₀ (x r u - (E.φ u s (Z l)).1) - ∫ ζ, charge N • outForce χ E.ζ (E.ε N) r₀ (x r u - (E.φ u s ζ).1) ∂(RepulsiveChaos.markLaw E.f s))‖) '' Icc a b)} ≤
          ENNReal.ofReal (2 * Real.exp (-t)) :=
  ChaosF.Proofs.arr_weighted_impulse χ hχ T pad Cf cf Cw

/-! ## The groups of tests -/

theorem visits_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => Visits F L back Z (ypos F L back Z) κ Λ₁ S :=
  ChaosF.Proofs.arr_visits_test P hP Bs T pad Cf cf κ a hκ ha

/-- The tubes: overfull tubes supply disjoint witness pairs; union over a polynomial family of test paths relative to the labels. -/
theorem tubes_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => Tubes F L back Z (ypos F L back Z) κ Λ₁ S :=
  ChaosF.Proofs.arr_tubes_test P hP Bs T pad Cf cf κ a hκ ha

/-- `new:Along` (L6657-6860): from `weighted_impulse` with two colours, `W₀ = N τ³`, `B = Λ p q/R²`, the repeated sources, and the transfer from coarse to fine visits. -/
theorem ext_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ _ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k * (extA F L χ back Z i + extA F L χ back Z k) ≤ Λ₁ * (L.nn * scTau L.nn ^ 3 * L.sq) :=
  ChaosF.Proofs.arr_ext_sum P hP Bs T pad Cf cf κ a χ hχ hκ ha

/-- The near edges with a fourth label (L7625-7685): three regimes according to the numbers of targets and of edges in the tubes. -/
theorem near_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn), ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k * ∑ l ∈ ((S₀.erase i).erase j).erase k, (bn F L back Z S₀ i l + bn F L back Z S₀ k l) ≤ Λ₁ * (L.nn * scTau L.nn ^ 3 * L.sq) :=
  ChaosF.Proofs.w1_near_sum_proof P hP Bs T pad Cf cf κ a hκ ha

/-- The coincidences (L7687-7760): the past edge `i j`, by the boundary estimate, and the past edges `i k`, `j k`, by `two_sided_visit`. -/
theorem repeated_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E back (Z i) (Z j)), Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ₁ * scTau L.nn ^ 2 ∧
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k * (bn F L back Z S₀ i k + bn F L back Z S₀ j k) ≤
        Λ₁ * (scTau L.nn * (scTau L.nn + scTau L.nn * L.I.h / scRf L.nn)) :=
  ChaosF.Proofs.arr_repeated_sum P hP Bs T pad Cf cf κ a hκ ha

/-- The matrix terms (L7762-7955), light and heavy entries of the step matrix.  It uses the previous sums, applied to the same `S₀`. -/
theorem matrix_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => PropSums F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S (Icc F.α F.θ) :=
  ChaosF.Proofs.matrix_sum_final P hP Bs T pad Cf cf κ a χ hχ hκ ha

/-- Strong edges, direct visits and the sources of large displacement (L7225-7300, 7342-7440, 8330-8352). -/
theorem strong_edges_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => StrongEdges F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S :=
  ChaosF.Proofs.stg_strong_edges P hP Bs T pad Cf cf κ a hκ ha (fun a' ha' Cl ml Ct mt => by
    obtain ⟨C, c, hC, hc, m, N₀, g⟩ := tubes_test P hP Bs T pad Cf cf κ a' hκ ha' Cl ml Ct mt
    refine ⟨C, c, hC, hc, m, N₀, fun F N L back hN hS hL => ?_⟩
    obtain ⟨G, hG, k⟩ := g F N L back hN hS hL
    refine ⟨G, hG, fun Z hZ S₀ hp hB => ?_⟩
    obtain ⟨O, hO, q⟩ := k Z hZ S₀ hp hB
    exact ⟨O, hO, fun S hS' => (q S hS').weighted⟩)

/-- The sums for the marker (L8130-8260). -/
theorem mark_sums_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => MarkSums F L back Z (ypos F L back Z) κ Λ₁ S₀ S :=
  ChaosF.Proofs.mks_mark_sums P hP Bs T pad Cf cf κ a hκ ha

/-- The sums for the multiplier (L8353-8412). -/
theorem mult_sums_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => MultSums F L back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S :=
  ChaosF.Proofs.mlt_mult_sums_test P hP Bs T pad Cf cf κ a hκ ha

/-- **All tests on one array** (assembly, with `coarse_tests` for the array itself). -/
theorem array_tests (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => ArrTests F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S :=
  ChaosF.Proofs.arr_array_tests visits_test tubes_test matrix_sum strong_edges_test mark_sums_test mult_sums_test P hP Bs T pad Cf cf κ a χ hχ hκ ha

/-- **The annulus** (L7600-7622): on either array, a set of `M` arbitrary labels has at most `Λ (M + p + total scaled length)` other labels within `d_+` of their reference paths on the step. -/
theorem annulus_omission (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ D : Finset (Fin N),
        ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N).card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖)) :=
  ChaosF.Proofs.ann_annulus_omission T pad Cf cf a ha

end S7

end ChaosF
