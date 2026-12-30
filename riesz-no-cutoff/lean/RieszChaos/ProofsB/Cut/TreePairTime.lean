module

public import RieszChaos.ProofsB.Cut.TreePair
public import RieszChaos.ProofsB.Cut.SignTime

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- The three-label pair moment at two independent time offsets. The chart
comparison is checked on the good restriction of the product law. -/
theorem cut_tree_pair_time (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k l : Fin N) (μ : Measure (Config N)) [SFinite μ] (hN : 1 ≤ N)
    (hR : 2 * signRstar D.row N ≤ 1) {C V Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hV : 2 * signRstar D.row N ≤ V)
    (hvel : ∀ (a b : Fin N) (t : ℝ), t ∈ Icc 0 (signH D.row N) → ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b a t Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N a b b t Z)‖ ≤ V) :
    let h := signH D.row N
    let d : ℝ := D.row.d
    let R := signRstar D.row N
    let L := cut_raw D n N s
    (∀ t ∈ Icc 0 h, ∀ z z',
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ C * phaseDist z z') →
    (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h,
      μ.map (fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)) ≤
        ENNReal.ofReal Q • (volume : Measure Pos).prod volume) →
    ∀ w₀ w₁ : ℝ → ℝ, (∀ t ∈ Icc 0 h, |w₀ t| ≤ 1) → (∀ t ∈ Icc 0 h, |w₁ t| ≤ 1) →
      Integrable (fun p : Config N × (Fin 2 → ℝ) =>
        (w₀ (p.2 0) * L i j (p.2 0) p.1) * (w₁ (p.2 1) * L k l (p.2 1) p.1))
        (μ.prod (cut_timeLaw h 2)) →
      let X := fun Z => (∫ u in (0 : ℝ)..h, w₀ u * L i j u Z) *
        (∫ v in (0 : ℝ)..h, w₁ v * L k l v Z)
      Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤
        Q * (2 * C * V * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2 * (h * R ^ (1+d))^2 := by
  intro h d R L hsym hchart w₀ w₁ hw₀ hw₁ hi X
  let F : Fin 2 → ℝ → Config N → ℝ := ![L i j, L k l]
  let w : Fin 2 → ℝ → ℝ := ![w₀, w₁]
  let A := Q * (2 * C * V * (4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)))^2
  let B := A * (R ^ (1+d))^2
  have hB : 0 ≤ B := by dsimp [B, A]; positivity
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hw (a : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 h) : |w a t| ≤ 1 := by
    fin_cases a
    · exact hw₀ t ht
    · exact hw₁ t ht
  have hfixed (u v : ℝ) (hu : u ∈ Icc 0 h) (hv : v ∈ Icc 0 h) :
      |∫ Z, L i j u Z * L k l v Z ∂μ| ≤ B := by
    have hm := cut_tree_raw_pair_chart D n N s i j k l u v μ hN hR hC hQ hV
      (hvel i j u hu) (hvel k l v hv)
      (by intro t ht; simp only [mem_insert_iff, mem_singleton_iff] at ht
          rcases ht with ht | ht
          · exact ht.symm ▸ hsym u hu
          · exact ht.symm ▸ hsym v hv) (hchart u hu v hv)
    calc
      _ ≤ (∫⁻ Z, ENNReal.ofReal (|L i j u Z| * |L k l v Z|) ∂μ).toReal := by
        simpa only [Real.norm_eq_abs, abs_mul] using
          norm_integral_le_lintegral_norm (μ := μ) (fun Z => L i j u Z * L k l v Z)
      _ ≤ _ := by
        have hm' : (∫⁻ Z, ENNReal.ofReal (|L i j u Z| * |L k l v Z|) ∂μ) ≤
            ENNReal.ofReal B := hm
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm').trans_eq (ENNReal.toReal_ofReal hB)
  have H := cut_sign_time_conditional hh F w hw
    (by simpa [Fin.prod_univ_two, F, w] using hi)
    (C := B) (fun t ht => by simpa [Fin.prod_univ_two, F] using hfixed (t 0) (t 1) (ht 0) (ht 1))
  have he : X = fun Z => ∏ a, ∫ t in Ioc 0 h, w a t * F a t Z := by
    funext Z
    simp [X, F, w, Fin.prod_univ_two, intervalIntegral.integral_of_le hh]
  rw [he]
  refine ⟨H.1, H.2.trans_eq ?_⟩
  dsimp [B, A]
  ring

end RieszChaos.ProofsB
