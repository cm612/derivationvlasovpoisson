module

public import ChaosF.Section9.Proofs.OmiRegularCrossInner
public import ChaosF.Section9.Proofs.OmiRegularExceptional

/-! # The exceptional pair term on a canonical inner step -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set MeasureTheory Classical

theorem omi_regular_old (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ te : ℝ, ∀ R : Run N,
      R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
      let l := j / (nOuter T N * nInner T N)
      let I := R.inner E Z te j
      let D := R.block E Z te l
      let H := R.H l
      ∀ X ⊆ I.Jᶜ,
        let δ := H.displacedImpulse D (I.b-D.t₀) - H.displacedImpulse D (I.a-D.t₀)
        ∀ A B : ℝ, 0 ≤ A →
        (∀ i, (∫ u in I.a..I.b, ∑ j ∈ Finset.univ.filter
          (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖),
          charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ A) →
        (∫ u in I.a..I.b, ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter
          (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N),
          charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ B →
        let k := (X.card : ℝ) * (r.m₀ : ℝ)
        let G := k * (r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N)) + δ
        let W := k * (C' * logScale N ^ 4 * (charge N/D.ε) * (1+scH N/sc ehs N)) + δ
        (∫ u in I.a..I.b, ∑ i ∈ X, ∑ j ∈ X.filter
          (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j) ≤
          C * logScale N * (2*k*(charge N/E.ε N) + Real.sqrt (charge N/E.ε N)*(k*A+G+B)) + W := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, Ne, hex⟩ := omi_regular_exceptional r.m₀
    obtain ⟨C', hC', Nc, hcross⟩ := omi_regular_cross_inner T pad Cf cf r hr
    obtain ⟨Ng, hg⟩ := omi_regular_grid T hT
    refine ⟨C, C', hC, hC', max Ne (max Nc Ng), ?_⟩
    intro E hE hET N hn hN Z hZ te R hR j hj
    let l := j / (nOuter T N * nInner T N)
    let D := R.block E Z te l
    let H := R.H l
    let I := R.inner E Z te j
    dsimp only
    intro X hX A B hA hfar hmix
    obtain ⟨_, _, _, hab, _, hlen⟩ := hg N (by omega) hN E hET R Z te j hj
    obtain ⟨_, hJ, hm, hc, hδ, hraw, hweight⟩ :=
      hcross E hE hET N (by omega) hN Z te R hR j hj X hX
    let k := (X.card : ℝ) * (r.m₀ : ℝ)
    let δ := H.displacedImpulse D (I.b-D.t₀) - H.displacedImpulse D (I.a-D.t₀)
    let raw := r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N)
    let weighted := C' * logScale N ^ 4 * (charge N / D.ε) * (1+scH N/sc ehs N)
    have hcard : ((X.biUnion D.grp).card : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hc
    have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hH₁ : scH N ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [scH, powScale, eta])
    have hb : I.b ≤ I.a + 1 := by linarith only [hlen, hH₁]
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hε := block_eps_pos D hN
    have hL : 0 ≤ logScale N := zero_le_one.trans (ro_logScale_ge hN)
    have hrc : 0 ≤ r.C := hr.2.2.1.le
    have hraw₀ : 0 ≤ raw := by unfold raw sc scH powScale; positivity
    have hweighted₀ : 0 ≤ weighted := by unfold weighted sc scH powScale; positivity
    have hk : 0 ≤ k := by unfold k; positivity
    have hG : 0 ≤ k * raw + δ := add_nonneg (mul_nonneg hk hraw₀) hδ
    have hW : 0 ≤ k * weighted + δ := add_nonneg (mul_nonneg hk hweighted₀) hδ
    exact hex E hE.cut hE.beta N (by omega) hN Z hZ I hab hb D X hJ hX hm
      A B (k * raw + δ) (k * weighted + δ) hA hG hW hfar hmix
      (hraw.trans (add_le_add (mul_le_mul_of_nonneg_right hcard hraw₀) le_rfl))
      (hweight.trans (add_le_add (mul_le_mul_of_nonneg_right hcard hweighted₀) le_rfl))
  · refine ⟨1, 1, by norm_num, by norm_num, 0, ?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))

end ChaosF.Proofs
