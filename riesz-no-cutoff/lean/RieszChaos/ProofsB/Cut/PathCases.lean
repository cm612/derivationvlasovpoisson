module
public import RieszChaos.ProofsB.Cut.PathRaw

public import RieszChaos.ProofsB.Cut.TriActual

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set

/-- All three geometric constraints for the active terms of the triangle
rows. For the distinct prediction edges the larger offset is (u). -/
theorem cut_path_tri_actual_cases (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
      ∀ (i j k : Fin N) (Z : Config N), i ≠ j → k ∈ predictionIndexSet i j →
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
      ∀ V ≥ 0, (∀ a b : Fin N, ‖velocity (Z a) - velocity (Z b)‖ ≤ V) →
        let m := signm D.row N
        let b := signB D.row N
        let p := predictionP D.row
        let E := signRstar D.row N / m + signH D.row N ^ 2
        let W := velocity (Z j) - velocity (Z k)
        let L := velocity (Z k) - velocity (Z i)
        let B := fun w => predictionRadius D.row N b w
        let F₀ := cut_raw D n N s i j u Z
        let F₁ := cut_raw D n N s i k v Z
        (v ≤ u → F₀ ≠ 0 → F₁ ≠ 0 → switchS D.row N (Z j) (Z k) = 1 →
          ∃ t : ℝ, ‖W + t • L‖ ≤ 4 * (C * (1 + V)) * E + (6 / m) * B W) ∧
        (F₀ ≠ 0 → switchS D.row N (Z i) (Z j) = 1 →
          ‖velocity (Z i) - velocity (Z j)‖ ≤
            4 * (C * (1 + V)) * E + (4 * (3 * (b * (Real.sqrt (1 + V ^ 2)) ^ p)) /
              m) ^ (1 / (1 + p))) ∧
        (F₀ ≠ 0 → switchS D.row N (Z i) (Z k) = 1 → switchS D.row N (Z j) (Z k) = 1 →
          ∃ t : ℝ, ‖W + t • L‖ ≤ 2 * (C * (1 + V)) * E +
            (6 / m) * (B (velocity (Z i) - velocity (Z k)) + B W)) := by
  obtain ⟨C, hC, hball⟩ := cut_path_tri_raw_ballistic_row D hg hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [hball, eventually_ge_atTop (1 : ℕ)] with N hball hN
  intro s hs u hu v hv i j k Z hij hk hgood V hV hsV m b p E W L B F₀ F₁
  have hik := (mem_predictionIndexSet.mp hk).1.symm
  have hR := (signRstar_pos D.row hN).le
  have hH := sq_nonneg (signH D.row N)
  have hCV : 0 ≤ C * (1 + V) := by positivity
  have h₀ (h : F₀ ≠ 0) := hball s hs u hu i j Z hij hgood h V (hsV i j)
  have h₁ (h : F₁ ≠ 0) := hball s hs v hv i k Z hik hgood h V (hsV i k)
  refine ⟨?_, ?_, ?_⟩
  · intro huv ha hb hc
    exact cut_tri_two_predictions_tube hN (Z i) (Z j) (Z k) hR hH hCV hv.1 huv
      (h₀ ha) (h₁ hb) hc
  · intro ha hb
    exact cut_tri_switch_repeated_speed D.hrow hN (Z i) (Z j) hu.1 hR hH hCV
      (hsV i j) (h₀ ha) hb
  · intro ha hb hc
    exact cut_tri_two_visits_tube hN (Z i) (Z j) (Z k) hR hCV hu.1 (h₀ ha) hb hc

end RieszChaos.ProofsB
