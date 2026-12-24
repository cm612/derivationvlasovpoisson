module
public import ChaosF.Section6.Proofs.CoarseDegree

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

theorem coarse_tree_event (a : ℝ) (ha : 0 < a) {α : Type*} [MeasurableSpace α] :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (E : α → α → Prop),
      MeasurableSet {p : α × α | E p.1 p.2} → (∀ x y, E x y ↔ E y x) →
      (∀ x, μ {y | E x y} ≤ ENNReal.ofReal (coarseEdgeBound N)) →
      ∃ H : Set (Fin N → α), MeasurableSet H ∧
        (Measure.pi fun _ : Fin N => μ) Hᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z ∈ H, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*likelihoodScale N ∧
          ∀ D' ⊇ D, ∀ i ∉ D',
            (coarseGraphComp (coarseGraphCut (SimpleGraph.fromRel fun i j => E (Z i) (Z j)) D') i).card ≤ 2000 := by
  classical
  obtain ⟨N₀,hscale⟩ := coarse_tree_scale
  refine ⟨2001*(a+1),by positivity,N₀,?_⟩
  intro N hN hN2 μ hprob E hE hsym hmean
  letI := hprob
  let p := likelihoodScale N
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow hn1 (by norm_num [eta])
  let r := ⌈a*p⌉₊
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ha (by linarith))).ne'
  have hr' : a*p ≤ (r:ℝ) := Nat.le_ceil _
  have hr'' : (r:ℝ) ≤ (a+1)*p := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ a*p by positivity)
    nlinarith
  obtain ⟨H,hH,hP',hD⟩ := coarseTree_omit μ E hE (coarseEdgeBound N)
    (by unfold coarseEdgeBound powScale; positivity) hmean N 2000 r hr
  refine ⟨H,hH,hP'.trans ?_,?_⟩
  · apply ENNReal.ofReal_le_ofReal
    refine (pow_le_pow_left₀ (by unfold coarseEdgeBound powScale; positivity) (hscale N hN hN2) r).trans ?_
    rw [←Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · intro Z hZ
    obtain ⟨D,hDc,hDw⟩ := hD Z hZ
    refine ⟨D,?_,?_⟩
    · have hh : (D.card:ℝ) ≤ (r:ℝ)*2001 := by exact_mod_cast hDc.le
      exact hh.trans ((mul_le_mul_of_nonneg_right hr'' (by norm_num)).trans_eq (by ring))
    · intro D' hsub
      exact coarseTree_cut E hsym Z D' (fun t ht htw => by
        obtain ⟨j,hj⟩ := hDw t ht htw
        exact ⟨j,hsub hj⟩)
end ChaosF.Proofs
