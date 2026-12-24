module

public import ChaosF.Section7.Proofs.OutFarSample
public import ChaosF.Section9.Proofs.OmiMesh
public import ChaosF.Section9.Proofs.OmiScales
public import ChaosF.Section9.Proofs.OmiSample
public import ChaosF.Section9.Proofs.LngAForceSharp

/-! # Uniform force tests before restriction to long intervals -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S3 S9

private lemma lngA_force_budget {A B d p : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d)
    (hp : 0 ≤ p) :
    A * (d + p / d ^ 2) + B * (6 * d + p / (d / 4) ^ 2) ≤
      (A + 16 * B) * (d + Real.sqrt (p / d) + p / d ^ 2) := by
  have he : p / (d / 4) ^ 2 = 16 * (p / d ^ 2) := by field_simp; ring
  rw [he]
  linarith [mul_nonneg (show 0 ≤ A + 16 * B by positivity) (Real.sqrt_nonneg (p / d)),
    mul_pos hB hd]

theorem lngA_force_point (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a 11 fun Z te => ∀ t ∈ Icc 0 te, ∀ j,
        let d := sc xb N
        let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Z t i).1 - (Z t j).1‖)
        ‖charge N • ∑ i ∈ S, E.K N ((Z t j).1 - (Z t i).1) - ChaosF.E E.f t (Z t j).1‖ ≤
          C * (d + Real.sqrt (likelihoodScale N * charge N / d) + likelihoodScale N * charge N / d ^ 2) ∧
        (∑ i ∈ S, Sparse.pairF E.ζ (E.ε N) (Z t) i j) ≤ C := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨A, hA, Na, hrow⟩ := out_far_sample χ hχ T pad Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨B, hB, Nb, habs⟩ := omi_sample Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨Nc, hsc⟩ := omi_scales
  obtain ⟨Nm, htest⟩ := omi_tested T pad Cf cf a ha
  refine ⟨A + 16 * B, by positivity, Na + Nb + Nc + Nm, ?_⟩
  intro E hE hT N hlarge hN
  let d := sc xb N
  obtain ⟨hd, hqd, _, he, _, hD, hc, _⟩ := hsc N (by omega) hN E.β hE.beta d (6*d) (.inr (.inr ⟨rfl,rfl⟩))
  obtain ⟨hl, _, hm, hε, hD₂, hD₁, hcube, hX⟩ :=
    hsc N (by omega) hN E.β hE.beta (d/4) (6*d) (.inr (.inl ⟨rfl,rfl⟩))
  let Q := fun (t : ℝ) (Y : Config N) => ∀ j,
        let d := sc xb N
        let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖)
        ‖charge N • ∑ i ∈ S, E.K N ((Y j).1 - (Y i).1) - ChaosF.E E.f t (Y j).1‖ ≤
          (A + 16 * B) * (d + Real.sqrt (likelihoodScale N * charge N / d) + likelihoodScale N * charge N / d ^ 2) ∧
        (∑ i ∈ S, Sparse.pairF E.ζ (E.ε N) Y i j) ≤ (A + 16 * B)
  refine htest E hE hT N (by omega) hN Q ?_
  intro s hs
  obtain ⟨G, hG, hg⟩ := hrow E hE hT N (by omega) hN d hqd he (by linarith) hc s hs
  obtain ⟨H, hH, hh⟩ := habs hE (by omega : Nb ≤ N) hN (d/4) (6*d) hl hm hε hD₂ hD₁ hcube hX s hs
  refine ⟨G ∩ H, out_grid_inter hN _ _ _ _ hG hH, ?_⟩
  intro X hx t ht hgap Y hY j
  have hp : 0 ≤ likelihoodScale N * charge N := by unfold likelihoodScale charge; positivity
  constructor
  · refine (lngA_force_sharp (ζ := E.ζ) (ε := E.ε N) hχ hd hN E.f t Y j).trans ?_
    refine le_trans (add_le_add (hg _ hx.1 t ht hgap Y hY j) ?_) (lngA_force_budget hA hB hd hp)
    let S := Finset.univ.filter (fun i => i ≠ j ∧ d/4 ≤ ‖(Y j).1 - (Y i).1‖ ∧ ‖(Y j).1 - (Y i).1‖ ≤ d)
    have hs' (i) (hi : i ∈ S) := (Finset.mem_filter.mp hi).2
    exact (hh _ hx.2 Y hY j S (fun i hi => ⟨(hs' i hi).1, (hs' i hi).2.1⟩)).2
      (fun i hi => by linarith [(hs' i hi).2.2])
  · let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖)
    have hs' (i) (hi : i ∈ S) : i ≠ j ∧ d/4 ≤ ‖(Y j).1 - (Y i).1‖ := by
      obtain ⟨hne, hi'⟩ := (Finset.mem_filter.mp hi).2
      rw [norm_sub_rev]
      exact ⟨hne, by linarith⟩
    refine le_trans (le_of_eq ?_) ((hh _ hx.2 Y hY j S hs').1.trans (by linarith))
    refine Finset.sum_congr rfl fun i _ => ?_
    change charge N * ‖coreForce E.ζ (E.ε N) ((Y i).1 - (Y j).1)‖ =
      charge N * ‖coreForce E.ζ (E.ε N) ((Y j).1 - (Y i).1)‖
    rw [← neg_sub (Y j).1 (Y i).1, xt_coreForce_neg, norm_neg]

end ChaosF.Proofs
