module
public import RieszChaos.ProofsB.Cut.PathCases

public import RieszChaos.ProofsB.Cut.TriActualCases

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter

/-- Strict support relations for the measurable velocity tests. A
unit addition to either tube amplitude gives the required strictness. -/
theorem cut_path_tri_support (D : CutTrial) (hg : SgcPath D.α D.T D.g)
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
          ‖W‖ ≤ V ∧ ∃ t : ℝ, ‖W + t • L‖ <
            (4 * (C * (1 + V)) + 1) * E + (6 / m) * B W) ∧
        (F₀ ≠ 0 → switchS D.row N (Z i) (Z j) = 1 →
          ‖velocity (Z i) - velocity (Z j)‖ ≤
            4 * (C * (1 + V)) * E +
              ((12 * (Real.sqrt (1 + V ^ 2)) ^ p) * (b / m)) ^ (1 / (1 + p))) ∧
        (F₀ ≠ 0 → switchS D.row N (Z i) (Z k) ≠ 0 → switchS D.row N (Z j) (Z k) = 1 →
          ‖velocity (Z i) - velocity (Z k)‖ ≤ V ∧ ‖W‖ ≤ V ∧
          ∃ t : ℝ, ‖W + t • L‖ < (2 * (C * (1 + V)) + 1) * E +
            (6 / m) * (B (velocity (Z i) - velocity (Z k)) + B W)) := by
  obtain ⟨C,hC,h⟩ := cut_path_tri_actual_cases D hg hn
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N hN hN₀
  intro s hs u hu v hv i j k Z hij hk hgood V hV htr m b p E W L B F₀ F₁
  have hE : 0 < E := by dsimp [E]; positivity [signRstar_pos D.row hN₀, signm_pos D.row hN₀]
  obtain ⟨h₁,h₂,h₃⟩ := hN s hs u hu v hv i j k Z hij hk hgood V hV htr
  refine ⟨?_,?_,?_⟩
  · intro huv ha hb hc
    obtain ⟨t,ht⟩ := h₁ huv ha hb hc
    exact ⟨htr j k,t,ht.trans_lt (by linarith only [hE])⟩
  · intro ha hb
    refine (h₂ ha hb).trans_eq ?_
    have he : (4 * (3 * (b * (Real.sqrt (1 + V ^ 2)) ^ p)) / m) =
        (12 * (Real.sqrt (1+V^2)) ^ p) * (b/m) := by ring
    rw [he]
  · intro ha hb hc
    have hb' : switchS D.row N (Z i) (Z k) = 1 := by
      unfold switchS at hb
      split at hb
      next H => simp [switchS, H]
      next H => exact (hb rfl).elim
    obtain ⟨t,ht⟩ := h₃ ha hb' hc
    exact ⟨htr i k,htr j k,t,ht.trans_lt (by linarith only [hE])⟩

end RieszChaos.ProofsB
