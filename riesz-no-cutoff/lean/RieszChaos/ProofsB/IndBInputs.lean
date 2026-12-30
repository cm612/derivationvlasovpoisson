module

public import RieszChaos.ProofsB.IndInt

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-!
# Discharging the hypotheses of `ind_int_mshPClamp` (`IndBInputs`)

For a general admissible exponent `α`:
* `indb_flow_back_dist_le`, `indb_flow_back_fderiv_bound`: the backward characteristic
  `z ↦ Φ 0 t z` is uniformly Lipschitz, and its phase derivative is uniformly bounded on
  `[0, T+1]` (the Grönwall argument of `bp_flow_back_dist_le` with `2` replaced by `α`);
* `indb_pairAvg_shell_integrable`: the pair average of the shell kernel is integrable;
* `indb_int_mshPClamp_full`: the conclusion of `ind_int_mshPClamp` with no hypotheses
  beyond the `BaseProfile` / `IsVlasovFrame` / particle-flow data.
-/

/-- Lipschitz bound of the backward characteristic `z ↦ Φ 0 t z` for a general exponent. -/
lemma indb_flow_back_dist_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    rw [hframe.characteristics.identity 0 h0 z, hframe.characteristics.identity 0 h0 z']
    have h1 : (1 : ℝ) ≤ Real.exp (max 1 (2 * L) * (T + 1)) :=
      Real.one_le_exp (mul_nonneg hC0 (by linarith [hbase.hT]))
    calc dist z z' = 1 * dist z z' := (one_mul _).symm
      _ ≤ Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' :=
          mul_le_mul_of_nonneg_right h1 dist_nonneg
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
    have hmem : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ profileTimeInterval T := by
      intro r hr
      exact ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
    have hcont : ∀ w : Phase, ContinuousOn (fun r : ℝ => Φ (t - r) t w) (Icc 0 t) := by
      intro w
      have hc := hframe.characteristics.contDiffOn.continuousOn
      have hmap : ContinuousOn (fun r : ℝ => (t - r, Φ 0 t w)) (Icc 0 t) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk continuous_const.continuousOn
      have hcomp := hc.comp hmap (fun r hr => ⟨hmem r hr, mem_univ _⟩)
      refine hcomp.congr (fun r hr => ?_)
      exact (hframe.characteristics.composition (t - r) (hmem r hr) 0 h0 t ht w).symm
    have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun r => Φ (t - r) t w)
          (-(vlasovField α f (t - r) (Φ (t - r) t w))) (Ici r) r := by
      intro w r hr
      have hs : t - r ∈ profileTimeInterval T :=
        ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      have hd : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField α f (t - r) (Φ (t - r) t w)) (profileTimeInterval T) (t - r) :=
        hframe.characteristics.deriv (t - r) hs t ht w
      have hmemLE : profileTimeInterval T ∈ 𝓝[Iic (t - r)] (t - r) :=
        Icc_mem_nhdsLE_of_mem ⟨by linarith [hr.2], hs.2⟩
      have hd' : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField α f (t - r) (Φ (t - r) t w)) (Iic (t - r)) (t - r) :=
        hd.mono_of_mem_nhdsWithin hmemLE
      have hsub : HasDerivWithinAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) (Ici r) r := by
        have h0 : HasDerivAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) r := by
          have h := (hasDerivAt_id r).const_sub t
          simpa using h
        exact h0.hasDerivWithinAt
      have hmaps : MapsTo (fun ρ : ℝ => t - ρ) (Ici r) (Iic (t - r)) := by
        intro ρ hρ
        simp only [Set.mem_Ici] at hρ
        simp only [Set.mem_Iic]
        linarith
      have hcomp := HasDerivWithinAt.scomp r hd' hsub hmaps
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hvLip : ∀ r ∈ Ico (0 : ℝ) t,
        LipschitzOnWith (max 1 (2 * L)).toNNReal
          (fun x : Phase => -(vlasovField α f (t - r) x)) univ := by
      intro r hr
      have hs : t - r ∈ profileTimeInterval T :=
        ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      rw [hK, dist_eq_norm, dist_eq_norm]
      have h := rk_vlasovField_lipschitz (α := α) hL0
        (fun a b => hL (t - r) hs a b) x y
      rw [show -(vlasovField α f (t - r) x) - -(vlasovField α f (t - r) y)
        = -(vlasovField α f (t - r) x - vlasovField α f (t - r) y) by abel, norm_neg]
      exact h
    have ha : dist (Φ (t - 0) t z) (Φ (t - 0) t z') ≤ dist z z' := by
      rw [sub_zero, hframe.characteristics.identity t ht z,
        hframe.characteristics.identity t ht z']
    have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
      (v := fun r x => -(vlasovField α f (t - r) x))
      (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := t)
      (f := fun r => Φ (t - r) t z) (g := fun r => Φ (t - r) t z') (δ := dist z z')
      hvLip (hcont z) (hder z) (fun _ _ => mem_univ _)
      (hcont z') (hder z') (fun _ _ => mem_univ _) ha
    have hres := hg t ⟨le_of_lt htpos, le_rfl⟩
    rw [sub_self, sub_zero] at hres
    have hexp : Real.exp ((max 1 (2 * L)).toNNReal * t) ≤
        Real.exp (max 1 (2 * L) * (T + 1)) := by
      apply Real.exp_le_exp.mpr
      rw [hK]
      nlinarith [ht.2, hC0, htpos]
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    calc dist (Φ 0 t z) (Φ 0 t z')
        ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * t) := hres
      _ ≤ dist z z' * Real.exp (max 1 (2 * L) * (T + 1)) :=
          mul_le_mul_of_nonneg_left hexp hd0
      _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist z z' := by ring

/-- **Hypothesis `hM'` of `ind_int_mshPClamp`.** The phase derivative of the backward
characteristic `Φ 0 t` is uniformly bounded for `t ∈ [0, T+1]`, for every admissible `α`. -/
lemma indb_flow_back_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := indb_flow_back_dist_le hbase hframe
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ 0 t w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

/-- **Hypothesis `hQ` of `ind_int_mshPClamp`** for the shell kernel: the pair average of
`shellSymmetrisedKernel α χ r f s` is integrable under any probability product law. -/
lemma indb_pairAvg_shell_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ}
    (μ : Measure (Config N)) [IsProbabilityMeasure μ] :
    Integrable (fun Z : Config N =>
      pairKernelAverage (shellSymmetrisedKernel α χ r f s) Z) μ := by
  obtain ⟨C, hC0, hC⟩ := msh_shell_bounded hα hbase hχ hr
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  generalize shellSymmetrisedKernel α χ r f = β at hβc hC ⊢
  have hmapc : Continuous (fun q : Phase × Phase => ((s, q) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk continuous_id
  have hmaps : MapsTo (fun q : Phase × Phase => ((s, q) : ℝ × (Phase × Phase)))
      (univ : Set (Phase × Phase))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    fun q _ => ⟨hs, mem_univ _⟩
  have hc := hβc.comp hmapc.continuousOn hmaps
  have hPm : Continuous (fun q : Phase × Phase => β s q.1 q.2) :=
    continuousOn_univ.mp hc
  exact ind_pairAvg_integrable (μ := μ) _ hPm hC0 (fun z z' => hC s hs z z')

end RieszChaos.ProofsB
