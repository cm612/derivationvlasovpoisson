module

public import RieszChaos.ProofsB.Cut.TreeShellOffsets

public import RieszChaos.ProofsB.Cut.PathTreeMixedShells

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The integrated joint forest estimate keeps full predictions, retained
seed shells, and visits with their individual masses. -/
theorem cut_path_tree_shell_integrated (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (p : ι → Bool) (W : ι → Option ℝ),
    (∀ a r, W a = some r → 0 < r) →
    ∀ G ⊆ cut_tri_good_marks D s N δ, MeasurableSet G →
    let R := fun a => (W a).elim (signRstar D.row N) (fun r => 2*r)
    (∫⁻ Z in G, ∏ a, cut_tree_integrated_factor D n N s (T.child a)
      (T.parent (T.child a)) (p a) (W a) Z ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞)^Module.finrank ℝ (ι → Pos)) *
        (∏ a, C * ENNReal.ofReal ((N:ℝ)^η) *
          (if p a then ENNReal.ofReal (R a^(1+(D.row.d:ℝ))) else ENNReal.ofReal (signM D.row N))) *
        ENNReal.ofReal (signH D.row N)^Fintype.card {a : ι // p a = true} := by
  obtain ⟨δ,hδ,hδη,K,hK,H⟩ := hloc hη
  obtain ⟨J,hJ,HF⟩ := cut_path_tree_mixed_shells D henv m hη
  let C := J + J*ENNReal.ofReal K
  refine ⟨δ,hδ,C,by unfold C; finiteness,?_⟩
  filter_upwards [H,HF,eventually_ge_atTop (1:ℕ)] with N H HF hN
  intro s hs n hn ι _ T p W hW G hG hg R
  let h := signH D.row N
  let X := (N:ℝ)^η
  let μ := (productLaw (D.F N) s N).restrict G
  let i := T.child
  let j := fun a => T.parent (T.child a)
  have hij (a : ι) : i a ≠ j a :=
    fun he => (T.lower _ (T.active a)).ne (congrArg T.depth he.symm)
  let : IsProbabilityMeasure (oneParticleMeasure (D.F N s)) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  refine cut_tree_shell_offsets D n N s hN hs i j hij p W μ _ ?_
  intro u hu
  let U := fun a => if ha : p a = true then some (u ⟨a,ha⟩) else none
  have hU (a : ι) (t : ℝ) (ht : U a = some t) : t ∈ Icc 0 h := by
    by_cases ha : p a = true
    · have he : u ⟨a,ha⟩ = t := Option.some.inj (by simpa only [U,dite_eq_left ha] using ht)
      exact he ▸ hu ⟨a,ha⟩
    · simp [U,ha] at ht
  refine (HF s hs n hn ι T U W hU hW δ hδη G hG hg (ENNReal.ofReal (K*X))
    (fun Z hz i j hij u hu => H s hs n hn i j Z hij (hG hz) u hu)).trans ?_
  apply mul_le_mul' le_rfl
  refine Finset.prod_le_prod fun a _ => ?_
  cases ha : p a
  · simp only [U,ha,Bool.false_eq_true,dite_false,Bool.false_eq_true,ite_false]
    exact mul_le_mul' (mul_le_mul' (le_add_of_nonneg_right zero_le) le_rfl) le_rfl
  · simp only [U,ha,dite_eq_left rfl,ite_true]
    rw [ENNReal.ofReal_mul hK,← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl) le_rfl

end RieszChaos.ProofsB
