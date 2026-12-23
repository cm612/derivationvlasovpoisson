module

public import VPFPChaos.Endgame.CompPaths

/-!
# Exchangeability of the comparison paths (ENDGAME FILE 3, `comp_exchangeable`)

Relabelling of the particles: solutions, lifetimes, stopping times, the drift `δ` and the driving
paths commute with `permSp σ`, and the law `ℙ` is invariant under `permSp σ`.
The solution-level lemmas are copies of the private lemmas of `Endgame/Transfer.lean`.
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Girsanov
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- Relabelling the force: `F_i(z ∘ π) = F_{π i}(z)`. -/
theorem perm_force (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N)) (z : Config N) (i : Fin N) :
    force I N (fun j => z (π j)) i = force I N z (π i) := by
  classical
  let g := fun j : Fin N => I.K ((z (π i)).1 - (z j).1)
  have hl := Finset.sum_erase_add Finset.univ (fun j => g (π j)) (Finset.mem_univ i)
  have hr := Finset.sum_erase_add Finset.univ g (Finset.mem_univ (π i))
  have hfull : ∑ j, g (π j) = ∑ j, g j := Equiv.sum_comp π g
  exact congrArg (fun w : Pos => ((N : ℝ)⁻¹) • w)
    (add_right_cancel (hl.trans (hfull.trans hr.symm)))

/-- Relabelling of a pathwise solution is a pathwise solution. -/
theorem perm_particleSol {I : Interaction} {N : ℕ} {z : Config N}
    {w : Fin N → C(ℝ≥0, Pos)} {T : ℝ≥0} {Z : ℝ → Config N}
    (h : IsParticleSol I w z T Z) (π : Equiv.Perm (Fin N)) :
    IsParticleSol I (fun j => w (π j)) (fun j => z (π j)) T (fun t j => Z t (π j)) := by
  refine ⟨continuousOn_pi.mpr (fun i => continuousOn_pi.mp h.continuousOn (π i)),
    congrArg (fun z' : Config N => fun i => z' (π i)) h.start,
    ?_, ?_, fun i t ht => h.position (π i) t ht, ?_⟩
  · intro t ht i j hij
    exact h.mem_collisionFree t ht (π i) (π j) (fun he => hij (π.injective he))
  · intro i
    simpa only [perm_force] using h.intervalIntegrable_force (π i)
  · intro i t ht
    simpa only [perm_force] using h.velocity (π i) t ht

/-- The lifetime is invariant under relabelling. -/
theorem lifetime_perm_le (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N))
    (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    lifetime I w z ≤ lifetime I (fun j => w (π j)) (fun j => z (π j)) := by
  unfold lifetime
  refine iSup_le fun T => iSup_le fun ⟨Z, hZ⟩ => ?_
  exact le_iSup_of_le T (le_iSup_of_le ⟨_, perm_particleSol hZ π⟩ le_rfl)

theorem lifetime_perm_eq (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N))
    (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    lifetime I (fun j => w (π j)) (fun j => z (π j)) = lifetime I w z := by
  apply le_antisymm _ (lifetime_perm_le I π z w)
  simpa using lifetime_perm_le I π.symm (fun j => z (π j)) (fun j => w (π j))

/-- The stopped solution at a time commutes with relabelling. -/
theorem solAt_perm (I : Interaction) {N : ℕ} (π : Equiv.Perm (Fin N)) (z : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ≥0) :
    solAt I (fun j => w (π j)) (fun j => z (π j)) t = fun j => solAt I w z t (π j) := by
  have hl := lifetime_perm_eq I π z w
  unfold solAt
  by_cases h : (t : ℝ≥0∞) < lifetime I w z
  · have h' : (t : ℝ≥0∞) < lifetime I (fun j => w (π j)) (fun j => z (π j)) := by
      rwa [hl]
    rw [dif_pos h', dif_pos h]
    have hz := isParticleSol_unique I (solOf_spec I h') (perm_particleSol (solOf_spec I h) π)
    exact hz (t : ℝ) ⟨t.2, le_rfl⟩
  · have h' : ¬ ((t : ℝ≥0∞) < lifetime I (fun j => w (π j)) (fun j => z (π j))) := by
      rwa [hl]
    rw [dif_neg h', dif_neg h]

/-- The driving path at time `0` is the noise at `0`. -/
theorem driftPath_zero {N : ℕ} {U : Type*} [MeasurableSpace U]
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (i : Fin N) :
    driftPath δ p i 0 = p.2 i 0 := by
  unfold driftPath
  split_ifs with h
  · simp
  · rfl

/-- `compPaths` and `compPathsM` agree where the noise starts at zero. -/
theorem compPaths_eq_compPathsM {N : ℕ} {U : Type*} [MeasurableSpace U] (I : Interaction)
    (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (hp : ∀ i, p.2 i 0 = 0) :
    compPaths I T E z0 δ p = compPathsM I T E z0 δ p := by
  funext i
  unfold compPaths compPathsM
  rw [shiftZero_of_zero]
  exact (driftPath_zero δ p i).trans (hp i)

/-- Measurability of the relabelling of samples. -/
theorem measurable_permSp (N : ℕ) (σ : Equiv.Perm (Fin N)) : Measurable (permSp (N := N) σ) := by
  unfold permSp
  refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp (measurable_fst.comp measurable_fst)
  · exact measurable_snd.comp measurable_fst
  · exact measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp measurable_snd

/-- The sample law is invariant under relabelling of the initial configuration. -/
theorem Pr_permSp_map (N : ℕ) {ν : Measure (Config N × ℝ)} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W] (σ : Equiv.Perm (Fin N))
    (hν : ν.map (fun u : Config N × ℝ => ((fun i => u.1 (σ i)), u.2)) = ν) :
    (Pr ν W : Measure (Samp (Config N × ℝ) N)).map (permSp σ) = Pr ν W := by
  have hf : Measurable (fun u : Config N × ℝ => ((fun i => u.1 (σ i)), u.2)) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (fun w : Fin N → C(ℝ≥0, Pos) => fun i => w (σ i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  have hmap : (Pr ν W : Measure (Samp (Config N × ℝ) N)).map (permSp σ) =
      (ν.map (fun u : Config N × ℝ => ((fun i => u.1 (σ i)), u.2))).prod
        ((Measure.pi fun _ : Fin N => W).map (fun w : Fin N → C(ℝ≥0, Pos) => fun i => w (σ i))) := by
    rw [Measure.map_prod_map_of_aemeasurable _ _ hf.aemeasurable hg.aemeasurable]
    rfl
  rw [hmap, hν]
  congr 1
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => C(ℝ≥0, Pos)) σ.symm :
      (Fin N → C(ℝ≥0, Pos)) → (Fin N → C(ℝ≥0, Pos))) = fun w i => w (σ i) := by
    funext w i
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin N => C(ℝ≥0, Pos)) w (σ i)
    simpa using h
  rw [← e]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ : Fin N => W)

namespace CompSetting

/-- The stopped configuration commutes with relabelling. -/
theorem Z_perm (S : CompSetting I α Mα Λ T c Cρ Cℓ) (σ : Equiv.Perm (Fin S.N)) (p : Sp S.N)
    (u : ℝ≥0) : S.Z u (permSp σ p) = fun j => S.Z u p (σ j) := by
  funext j
  unfold CompSetting.Z
  rw [S.hstop.symm σ p]
  exact congrFun (solAt_perm I σ p.1.1 p.2 _) j

/-- The stopping time `τ_i` commutes with relabelling. -/
theorem tau_perm (S : CompSetting I α Mα Λ T c Cρ Cℓ) (σ : Equiv.Perm (Fin S.N)) (p : Sp S.N)
    (i : Fin S.N) : S.tau i (permSp σ p) = S.tau (σ i) p := by
  unfold CompSetting.tau
  rw [S.hstop.symm σ p]
  congr 1
  have hP : ∀ t : ℝ≥0,
      (∃ j, j ≠ i ∧ Hierarchy.rd I.geom (S.Z t (permSp σ p) i).1 (S.Z t (permSp σ p) j).1 ≤ bR S.N) ↔
        (∃ k, k ≠ σ i ∧ Hierarchy.rd I.geom (S.Z t p (σ i)).1 (S.Z t p k).1 ≤ bR S.N) := by
    intro t
    simp only [S.Z_perm σ p t]
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨σ j, fun he => hj (σ.injective he), h⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨σ.symm k, fun he => hk ?_, ?_⟩
      · rw [← σ.apply_symm_apply k, he]
      · simpa using h
  simp only [hP]

/-- The `δ`-field commutes with relabelling: `δ_i(z ∘ σ) = δ_{σ i}(z)`. -/
theorem delta_perm (S : CompSetting I α Mα Λ T c Cρ Cℓ) (σ : Equiv.Perm (Fin S.N)) (p : Sp S.N)
    (u : ℝ≥0) (i : Fin S.N) : S.delta u (permSp σ p) i = S.delta u p (σ i) := by
  unfold CompSetting.delta
  rw [S.tau_perm σ p i, S.Z_perm σ p u, perm_force I σ (S.Z u p) i]

end CompSetting

/-- The drift `compPathsM` commutes with relabelling. -/
theorem comp_perm (S : CompSetting I α Mα Λ T c Cρ Cℓ) (σ : Equiv.Perm (Fin S.N)) (p : Sp S.N)
    (i : Fin S.N) :
    compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta (permSp σ p) i
      = compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p (σ i) := by
  have hd : driftPath S.delta (permSp σ p) i = driftPath S.delta p (σ i) := by
    unfold driftPath
    have hf : (fun s : ℝ≥0 => (permSp σ p).2 i s
        + ∫ u in (0 : ℝ)..(s : ℝ), S.delta u.toNNReal (permSp σ p) i)
        = (fun s : ℝ≥0 => p.2 (σ i) s + ∫ u in (0 : ℝ)..(s : ℝ), S.delta u.toNNReal p (σ i)) := by
      funext s
      simp only [CompSetting.delta_perm]
      rfl
    rw [hf]
    try rfl
  unfold compPathsM
  rw [hd]
  rfl

/-- The law `ℙ` is invariant under relabelling. -/
theorem P_permSp_map (S : CompSetting I α Mα Λ T c Cρ Cℓ) (σ : Equiv.Perm (Fin S.N)) :
    S.P.map (permSp σ) = S.P := by
  have hW := S.hW.isProbabilityMeasure
  have hmarg : IsProbabilityMeasure (margin S.fIn S.N) := by
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    unfold margin
    infer_instance
  have hν : (margin S.fIn S.N).map (fun u : Config S.N × ℝ => ((fun i => u.1 (σ i)), u.2))
      = margin S.fIn S.N := by
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    unfold margin
    have hf : Measurable (fun z : Config S.N => fun i => z (σ i)) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
    have e : (fun u : Config S.N × ℝ => ((fun i => u.1 (σ i)), u.2))
        = Prod.map (fun z : Config S.N => fun i => z (σ i)) id := rfl
    rw [e, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
    congr 1
    have e2 : (MeasurableEquiv.piCongrLeft (fun _ : Fin S.N => Phase) σ.symm :
        (Fin S.N → Phase) → (Fin S.N → Phase)) = fun z i => z (σ i) := by
      funext z i
      have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin S.N => Phase) z (σ i)
      simpa using h
    rw [← e2]
    exact Measure.pi_map_piCongrLeft σ.symm (fun _ : Fin S.N => initialMeasure S.fIn)
  unfold CompSetting.P PP
  exact Pr_permSp_map S.N σ hν

end VPFPChaos.Endgame
