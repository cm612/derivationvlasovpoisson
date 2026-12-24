module
public import RepulsiveChaos.Blocks.Comparison.BlockForm

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Filter Classical
variable {N : ℕ}

/-- Finite sums with measurable time-dependent index sets preserve integrability. -/
theorem lw_dynamic_sum {α : Type*} [Fintype α] [DecidableEq α]
    (I : Set ℝ) (S : ℝ → Finset α) (F : α → ℝ → ℝ)
    (hS : ∀ i, MeasurableSet {u | i ∈ S u}) (hF : ∀ i, IntegrableOn (F i) I) :
    IntegrableOn (fun u => ∑ i ∈ S u, F i u) I := by
  have e : (fun u => ∑ i ∈ S u, F i u) =
      fun u => ∑ i, {v | i ∈ S v}.indicator (F i) u := by
    funext u
    simp only [Set.indicator,Set.mem_setOf_eq,Finset.sum_ite_mem,Finset.univ_inter]
  rw [e]
  exact integrable_finsetSum _ (fun i _ => (hF i).indicator (hS i))

theorem lw_mask_int (I : Set ℝ) (P : ℝ → Prop) [DecidablePred P]
    (F : ℝ → ℝ) (hP : MeasurableSet {u | P u}) (hF : IntegrableOn F I) :
    IntegrableOn (fun u => if P u then F u else 0) I := by
  have e : (fun u => if P u then F u else 0) = {u | P u}.indicator F := by
    funext u
    by_cases hu : P u <;> simp [hu, Set.indicator]
  rw [e]
  exact hF.indicator hP

set_option maxHeartbeats 1000000 in
/-- The seven slice integrands are integrable on a step inside `[0, len]`. -/
theorem lw_integrable (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cdata cdata : ℝ)
    (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ)
    (hN : 1 ≤ N) (hf : RepulsiveData T pad Cdata cdata b.f) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hgood : b.initial ∈ goodInitial b.δ b.σ) (ht0 : b.t₀ ∈ Icc 0 T) (ht1 : b.t₀+b.len ≤ T)
    (hsub : Icc (ab.1-b.t₀) (ab.2-b.t₀) ⊆ Icc 0 b.len) :
    IntegrableOn (fun u => largeSlice χ b ab (b.t₀+u)) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (signedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (farSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (mixedSlice b es) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (smallSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (crossSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) ∧
    IntegrableOn (groupSlice b es ab) (Icc (ab.1-b.t₀) (ab.2-b.t₀)) := by
  let I := Icc (ab.1-b.t₀) (ab.2-b.t₀)
  have hwin (u : ℝ) (hu : u ∈ I) : b.t₀+u ∈ paddedWindow T pad := by
    have hh := hsub hu
    change b.t₀+u ∈ Ioo (-pad) (T+pad)
    exact ⟨by linarith [ht0.1,hh.1,hf.pad_pos],by linarith [ht1,hh.2,hf.pad_pos]⟩
  have hc : Continuous (blockPath b) := (blockPath_regular b hgood).1
  have hp (i : Fin N) : Continuous (fun u => blockPath b u i) := (continuous_apply i).comp hc
  have hx (i j : Fin N) : Continuous (fun u => (blockPath b u i).1-(blockPath b u j).1) :=
    (continuous_fst.comp (hp i)).sub (continuous_fst.comp (hp j))
  have hs (i : Fin N) : ContinuousOn (fun u => score b.f (b.t₀+u) (blockPath b u i)) I :=
    (tp_score_continuousOn hf).comp ((continuous_const.add continuous_id).prodMk (hp i)).continuousOn
      (fun u hu => ⟨hwin u hu,mem_univ _⟩)
  have hK : Continuous (coreForce (coreRadius b.δ N) b.σ) :=
    (RepulsiveChaos.coreForce_bound (coreRadius_pos hN b.δ) hσ hσ').1
  have hnear : Continuous (nearForce χ b.δ b.σ N) := by
    unfold nearForce radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  let P (i j : Fin N) (u : ℝ) := inner ℝ
    (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
    (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))
  have hP (i j : Fin N) : ContinuousOn (P i j) I :=
    (((hK.comp (hx i j)).const_smul (charge N)).continuousOn).inner ((hs i).sub (hs j))
  have hAb (i j : Fin N) : IntegrableOn (fun u => pairAbs b u i j) I := by
    change IntegrableOn (fun u => |P i j u|) I
    simpa only [Real.norm_eq_abs] using (hP i j).norm.integrableOn_Icc
  have hF (i j : Fin N) : Continuous (fun u => physicalPairForce b.δ b.σ (blockPath b u) i j) :=
    continuous_const.mul ((hK.comp (hx i j)).norm)
  have hA (i : Fin N) : MeasurableSet {u | i ∈ blockActive b es u} := measurableSet_mem_blockActive b es i
  have hdLE (i j : Fin N) : MeasurableSet {u | pairDist (blockPath b u) i j ≤ groupRadius N} :=
    measurableSet_le (measurable_pairDist b hN hσ hσ' i j) measurable_const
  have hdGE (i j : Fin N) : MeasurableSet {u | stepSide b.tuning N ≤ pairDist (blockPath b u) i j} :=
    measurableSet_le measurable_const (measurable_pairDist b hN hσ hσ' i j)
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold largeSlice
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    change IntegrableOn (fun u => inner ℝ
      (score b.f (b.t₀+u) (blockPath b u i)-score b.f (b.t₀+u) (blockPath b u j))
      (nearForce χ b.δ b.σ N ((blockPath b u i).1-(blockPath b u j).1))) I
    exact (((hs i).sub (hs j)).inner ((hnear.comp (hx i j)).continuousOn)).integrableOn_Icc
  · unfold signedSlice
    apply lw_dynamic_sum I (blockActive b es) _ hA
    intro i
    apply lw_dynamic_sum I (fun u => (blockActive b es u).filter (fun j => i<j))
    · intro j
      convert (hA j).inter (MeasurableSet.const (i<j)) using 1
      ext u
      simp
    · intro j
      exact (hP i j).integrableOn_Icc
  · unfold farSlice
    have hU (i : Fin N) : MeasurableSet {u | i ∈ stepL b ab ∪ blockActive b es u} := by
      convert (MeasurableSet.const (i ∈ stepL b ab)).union (hA i) using 1
      ext u
      simp
    apply lw_dynamic_sum I (fun u => stepL b ab ∪ blockActive b es u) _ hU
    intro i
    apply lw_dynamic_sum I (fun u => (stepL b ab ∪ blockActive b es u).filter (fun j => i<j))
    · intro j
      convert (hU j).inter (MeasurableSet.const (i<j)) using 1
      ext u
      simp
    · intro j
      apply lw_mask_int I _ _ (hdGE i j)
      exact (((hF i j).continuousOn).mul ((hs i).sub (hs j)).norm).integrableOn_Icc
  · unfold mixedSlice
    apply lw_dynamic_sum I (blockActive b es) _ hA
    intro i
    apply lw_dynamic_sum I (fun u => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N))
    · intro j
      convert (hA j).compl.inter (hdLE i j) using 1
      ext u
      simp
    · intro j
      exact (hF i j).continuousOn.integrableOn_Icc
  · unfold smallSlice
    apply lw_dynamic_sum I (fun u => blockActive b es u \ stepL b ab)
    · intro i
      convert (hA i).inter (MeasurableSet.const (i ∉ stepL b ab)) using 1
      ext u
      simp
    · intro i
      exact integrable_finsetSum _ (fun j _ => hAb i j)
  · unfold crossSlice
    apply integrable_finsetSum
    intro i _
    rw [show (fun u => (if i ∈ blockActive b es u then 0 else ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j)) = (fun u => if i ∉ blockActive b es u then ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j else 0) by funext u; simp only [ite_not]]
    apply lw_mask_int I (fun u => i ∉ blockActive b es u) _
    · exact (hA i).compl
    · apply lw_dynamic_sum I (fun u => Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ pairDist (blockPath b u) i j ≤ groupRadius N))
      · intro j
        convert (hA j).compl.inter ((MeasurableSet.const (¬ sameLaunchGroup b.δ (blockInitial b) i j)).inter (hdLE i j)) using 1
        ext u
        simp
      · intro j
        exact hAb i j
  · unfold groupSlice
    apply integrable_finsetSum
    intro i _
    have e : (fun u => if i ∈ blockActive b es u then (0:ℝ) else
        ∑ j ∈ (launchGroup b.δ (blockInitial b) i).erase i, pairAbs b u i j) =
        (fun u => if i ∉ blockActive b es u then ∑ j ∈ (launchGroup b.δ (blockInitial b) i).erase i, pairAbs b u i j else 0) := by
      funext u
      by_cases hu : i ∈ blockActive b es u <;> simp [hu]
    rw [e]
    exact lw_mask_int I (fun u => i ∉ blockActive b es u) _ (hA i).compl
      (integrable_finsetSum (μ := volume.restrict I) ((launchGroup b.δ (blockInitial b) i).erase i) (fun j _ => hAb i j))

end RepulsiveChaos.BlockTestSplit
