module

public import ChaosF.Section9.Proofs.OmiSample
public import ChaosF.Section9.Proofs.OmiMesh
public import ChaosF.Section9.Proofs.OmiScales

/-! # Part F, Section 9: integrated absolute rows for omitted labels (L11198–11208) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open S3 (sc eb)

theorem omi_far_rows (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ i, ∀ t₁ ∈ Icc 0 te, ∀ t₂ ∈ Icc t₁ te, let Λ := C * logScale N ^ m
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ min (scd N) (sc eb N) ≤ ‖(Z u i).1 - (Z u i').1‖ ∧ ‖(Z u i).1 - (Z u i').1‖ ≤ 2 * scTau N), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤
            Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) * (scTau N + likelihoodScale N * charge N / (min (scd N) (sc eb N)) ^ 2) ∧
        (∫ u in t₁..t₂, ∑ i' ∈ Finset.univ.filter (fun i' => i' ≠ i ∧ min (scd N) (sc eb N) ≤ ‖(Z u i).1 - (Z u i').1‖), charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖) ≤ Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) := by
  classical
  obtain ⟨C, hC, Ns, hs⟩ := omi_sample Cf cf (a + 1) (by linarith)
  obtain ⟨Nt, ht⟩ := omi_tested T pad Cf cf a ha
  obtain ⟨Nd, hscale⟩ := omi_scales
  refine ⟨12 * C, by positivity, 0, 11, Ns + Nt + Nd, ?_⟩
  intro E hE hT N hNlarge hN
  let d := min (scd N) (sc eb N)
  let D := 12 * scTau N
  let B := likelihoodScale N * charge N / d ^ 2
  let M := scTau N + B
  let δ := (N : ℝ) ^ (-10 : ℝ)
  obtain ⟨hd, _, hδd, hεd, hdD, hD1, hdpq, hX⟩ :=
    hscale N (by omega) hN E.β hE.beta d D (Or.inl ⟨rfl, rfl⟩)
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hB : 0 ≤ B := by unfold B charge likelihoodScale; positivity
  have hM : 0 ≤ M := add_nonneg (Real.rpow_nonneg hn.le _) hB
  have hδ : 0 ≤ δ := Real.rpow_nonneg hn.le _
  let r := fun (Y : Config N) i j => ‖(Y i).1 - (Y j).1‖
  let F := fun (Y : Config N) i j => charge N * ‖E.K N ((Y i).1 - (Y j).1)‖
  let S := fun (Y : Config N) i => Finset.univ.filter (fun j => j ≠ i ∧ d ≤ r Y i j)
  let A := fun (Y : Config N) i => Finset.univ.filter
    (fun j => j ≠ i ∧ d ≤ r Y i j ∧ r Y i j ≤ 2 * scTau N)
  let Q := fun (_ : ℝ) (Y : Config N) => ∀ i : Fin N,
    (∑ j ∈ A Y i, F Y i j) ≤ (12 * C) * M ∧ (∑ j ∈ S Y i, F Y i j) ≤ 12 * C
  have hstatic (s : ℝ) (hsT : s ∈ Icc 0 E.T) :
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f s N) G ∧
        ∀ X ∈ G, ∀ t ∈ Icc s E.T, t - s ≤ δ →
          ∀ Y : Config N, (∀ i, ‖(Y i).1 - (X i).1‖ ≤ charge N ^ 5) → Q t Y := by
    obtain ⟨G, hG, hg⟩ := hs hE (by omega) hN d D hd hδd hεd hdD hD1 hdpq hX s hsT
    refine ⟨G, hG, ?_⟩
    intro X hXG t _ _ Y hY i
    have hS (j : Fin N) (hj : j ∈ S Y i) :
        j ≠ i ∧ d ≤ ‖(Y i).1 - (Y j).1‖ := (Finset.mem_filter.mp hj).2
    have hA (j : Fin N) (hj : j ∈ A Y i) :
        j ≠ i ∧ d ≤ r Y i j ∧ r Y i j ≤ 2 * scTau N := (Finset.mem_filter.mp hj).2
    obtain ⟨_, hnear⟩ := hg X hXG Y hY i (A Y i) (fun j hj => ⟨(hA j hj).1, (hA j hj).2.1⟩)
    have hfar := (hg X hXG Y hY i (S Y i) hS).1
    constructor
    · refine (hnear fun j hj => ?_).trans ?_
      · exact (hA j hj).2.2.trans_eq (by dsimp [D]; ring)
      · change C * (D + B) ≤ (12 * C) * M
        have hb : D + B ≤ 12 * M := by dsimp [D, M]; linarith
        calc
          _ ≤ C * (12 * M) := mul_le_mul_of_nonneg_left hb hC.le
          _ = _ := by ring
    · exact hfar.trans (by linarith)
  obtain ⟨𝒯, G, hcard, hG, hpass⟩ := ht E hE hT N (by omega) hN Q hstatic
  refine ⟨𝒯, G, hcard, hG, ?_⟩
  intro te hte Z hZ hp i t₁ ht₁ t₂ ht₂
  dsimp only
  simp only [pow_zero, mul_one]
  have hpoint (u : ℝ) (hu : u ∈ Icc t₁ t₂) : Q u (Z u) :=
    hpass te hte Z hZ hp u ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
  constructor
  · change (∫ u in t₁..t₂, ∑ j ∈ A (Z u) i, F (Z u) i j) ≤ (12 * C) * (t₂ - t₁ + δ) * M
    exact omi_integral ht₂.1 (by positivity) hM hδ _ (fun u hu => (hpoint u hu i).1)
  · change (∫ u in t₁..t₂, ∑ j ∈ S (Z u) i, F (Z u) i j) ≤ (12 * C) * (t₂ - t₁ + δ)
    simpa only [mul_one] using
      (omi_integral (C := 12 * C) ht₂.1 (by positivity) zero_le_one hδ
        (fun u => ∑ j ∈ S (Z u) i, F (Z u) i j) (fun u hu => by simpa only [mul_one] using (hpoint u hu i).2))

#print axioms omi_far_rows

end ChaosF.Proofs
