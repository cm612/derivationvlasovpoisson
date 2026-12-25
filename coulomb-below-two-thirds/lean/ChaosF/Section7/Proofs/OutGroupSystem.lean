module

public import ChaosF.Section7.Proofs.OutGroupMany
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section2.Proofs.ExtKernel

/-! # Group tube covers for the physical Newton system -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7 MeasureTheory

private lemma out_group_system_split {N : ℕ} (S : Finset (Fin N)) {i : Fin N}
    (hi : i ∈ S) (g : Fin N → Pos) :
    (∑ k ∈ Finset.univ.erase i, g k) = (∑ k ∈ S.erase i, g k) + ∑ k ∈ Sᶜ, g k := by
  apply add_right_cancel (b := g i)
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), add_right_comm,
    Finset.sum_erase_add _ _ hi, Finset.sum_add_sum_compl]

private lemma out_group_system_radial {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, coreForce ζ ε x = g ‖x‖ • x := by
  let g := fun r : ℝ => if 0 < r then ε ^ (-2 : ℝ) * coreProfile ζ (r / ε) * r⁻¹ else 0
  refine ⟨g, ?_, ?_⟩
  · intro r
    by_cases hr : 0 < r
    · simp only [g, if_pos hr]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
        (xt_profile_bounds hζ (div_pos hr hε)).1) (inv_nonneg.mpr hr.le)
    · simp [g, hr]
  · intro x
    by_cases hx : x = 0
    · simp [hx, coreForce]
    · simp [g, coreForce, hx, norm_pos_iff.mpr hx, smul_smul]

/-- The group tube budget for the Newton system is bounded by the sum of
pair-force integrals across the selected group boundaries. -/
theorem out_group_system (n : ℕ) :
    ∃ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (Z : ℝ → Config N), Cutoff E.ζ → E.Solution Z →
        ∀ (d h M a b : ℝ), 0 < d → 0 < h →
          a ≤ b → b - a ≤ h → charge N * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M →
          ∀ (J : Finset (Fin N)) (S : Fin N → Finset (Fin N)),
          (∀ j ∈ J, (S j).card ≤ n ∧ j ∈ S j) →
            (∀ j ∈ J, ∀ u ∈ Icc a b, ∀ i ∈ S j, ∀ l ∈ S j,
              ‖(Z u i).1 - (Z u l).1‖ ≤ M * d) →
            ∀ V₀ : ℝ, 0 ≤ V₀ →
              (∀ j ∈ J, ∀ i ∈ S j, ∀ u ∈ Icc a b, ‖(Z u i).2‖ ≤ V₀) →
            ∃ 𝒮 : Finset Seg, (∑ σ ∈ 𝒮, (1 + ‖σ.v‖)) ≤
              ((J.card : ℝ) + h * (∑ j ∈ J, ∫ u in a..b, ∑ i ∈ S j, ∑ k ∈ (S j)ᶜ,
                Sparse.pairF E.ζ (E.ε N) (Z u) i k) / d) *
                (C * Real.log M ^ m * (1 + C * d / h) * ((n : ℝ) * (1 + V₀))) ∧
              ∀ j ∈ J, ∀ u ∈ Icc a b, ∃ σ ∈ 𝒮, σ.Near (C * d) u (Z u j).1 := by
  classical
  obtain ⟨m, hmany⟩ := out_group_many n
  obtain ⟨C, c, hC, hc, hmany⟩ := hmany 1 one_pos
  refine ⟨m, C, c, hC, hc, ?_⟩
  intro N hN E Z hζ hZ d h M a b hd hh hab hlen hsmall hM J S hS hdiam V₀ hV₀ hV
  have hq : 0 < charge N := by unfold charge; positivity
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  let K := E.K N
  have hK : Continuous K := pi_core_continuous hζ hε
  have hforce (x : Pos) (_ : x ≠ 0) : ‖K x‖ ≤ 1 / ‖x‖ ^ 2 := by
    change ‖coreForce E.ζ (E.ε N) x‖ ≤ 1 / ‖x‖ ^ 2
    simpa only [one_div] using xt_coreForce_norm hζ hε x
  let X := fun t i => (Z t i).1
  let V := fun t i => (Z t i).2
  let F := fun j t i => charge N • ∑ k ∈ (S j)ᶜ, K (X t i - X t k)
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hX (i : Fin N) : Continuous (fun t => X t i) :=
    continuous_fst.comp ((continuous_apply i).comp hZc)
  have hpair (i k : Fin N) : Continuous (fun t => K (X t i - X t k)) :=
    hK.comp ((hX i).sub (hX k))
  have hF (j i : Fin N) : Continuous (fun t => F j t i) :=
    (continuous_finsetSum _ fun k _ => hpair i k).const_smul (charge N)
  obtain ⟨𝒮, hbudget, hcov⟩ := hmany K hK (out_group_system_radial hζ hε) hforce
    (charge N) d h M a b hq hd hh hab hlen hsmall hM J S hS X V F
    (by
      intro j _ i hi u _
      have hconf : HasDerivAt (fun t => Z t i) (newtonField E.ζ E.β (Z u) i) u :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt
          u (hZ.2 u)
      have hdx : HasDerivAt (fun t => X t i) (V u i) u :=
        (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u hconf
      have hdv : HasDerivAt (fun t => V t i)
          (charge N • ∑ k ∈ Finset.univ.erase i, K (X u i - X u k)) u :=
        (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u hconf
      rw [out_group_system_split (S j) hi (fun k => K (X u i - X u k)), smul_add] at hdv
      exact ⟨hdx.hasDerivWithinAt, hdv.hasDerivWithinAt⟩)
    (fun j _ i _ => (hF j i).continuousOn) hdiam V₀ hV₀ hV
  have hint (j : Fin N) :
      (∫ u in a..b, ∑ i ∈ S j, ‖F j u i‖) ≤
      ∫ u in a..b, ∑ i ∈ S j, ∑ k ∈ (S j)ᶜ, Sparse.pairF E.ζ (E.ε N) (Z u) i k := by
    have hpairF (i k : Fin N) :
        Continuous (fun u => Sparse.pairF E.ζ (E.ε N) (Z u) i k) :=
      continuous_const.mul ((hpair i k).norm)
    refine intervalIntegral.integral_mono_on hab
      ((continuous_finsetSum _ fun i _ => (hF j i).norm).intervalIntegrable a b)
      ((continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun k _ => hpairF i k).intervalIntegrable a b) ?_
    intro u _
    apply Finset.sum_le_sum
    intro i _
    simp only [F, norm_smul, Real.norm_of_nonneg hq.le, Sparse.pairF, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq.le
  refine ⟨𝒮, hbudget.trans ?_, hcov⟩
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hint j) hh.le) hd.le))
    (by positivity)

end ChaosF.Proofs
