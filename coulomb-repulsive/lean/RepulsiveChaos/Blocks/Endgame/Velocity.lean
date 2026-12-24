module
public import RepulsiveChaos.Step.Virial
public import RepulsiveChaos.Infra.Flow

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- The physical pair force is symmetric in its two labels. -/
theorem ec_pair_symm {N : ℕ} (δ σ : ℝ) (Z : Config N) (i j : Fin N) :
    physicalPairForce δ σ Z i j = physicalPairForce δ σ Z j i := by
  unfold physicalPairForce
  congr 1
  have h : (Z j).1 - (Z i).1 = -((Z i).1 - (Z j).1) := by abel
  rw [h, coreForce_odd, norm_neg]

/-- The vector force on `j` is bounded by the sum of its pair magnitudes. -/
theorem ec_force_le {N : ℕ} (δ σ : ℝ) (Z : Config N) (j : Fin N) :
    ‖force δ σ Z j‖ ≤ ∑ l ∈ Finset.univ.erase j, physicalPairForce δ σ Z j l := by
  unfold force CoulombCutoff.particleForce
  have hn : (0:ℝ) ≤ (N:ℝ)⁻¹ := by positivity
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (N:ℝ)⁻¹ * ‖∑ l ∈ Finset.univ.erase j, coreForce (coreRadius δ N) σ ((Z j).1 - (Z l).1)‖
      ≤ (N:ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase j, ‖coreForce (coreRadius δ N) σ ((Z j).1 - (Z l).1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn
    _ = ∑ l ∈ Finset.univ.erase j, physicalPairForce δ σ Z j l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        unfold physicalPairForce charge
        ring

/-- Row bound for a symmetric nonnegative pair function: the row of `j` inside `G` is at most twice
the sum over ordered pairs `i < l` in `G`. -/
theorem ec_row_bound {N : ℕ} (f : Fin N → Fin N → ℝ) (hsymm : ∀ a b, f a b = f b a)
    (hnn : ∀ a b, 0 ≤ f a b) (G : Finset (Fin N)) (j : Fin N) (hj : j ∈ G) :
    ∑ l ∈ G.erase j, f j l ≤ 2 * ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l), f i l := by
  set S := ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l), f i l with hS
  have hswap : S = ∑ l ∈ G, ∑ i ∈ G.filter (fun i => i < l), f i l := by
    rw [hS]
    apply Finset.sum_comm'
    intro x y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hy, hxy⟩; exact ⟨⟨hx, hxy⟩, hy⟩
    · rintro ⟨⟨hx, hxy⟩, hy⟩; exact ⟨hx, hy, hxy⟩
  have hA : ∑ l ∈ G.filter (fun l => j < l), f j l ≤ S := by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => ∑ l ∈ G.filter (fun l => i < l), f i l)
      (fun i _ => Finset.sum_nonneg (fun l _ => hnn i l)) hj
  have hB : ∑ l ∈ G.filter (fun l => l < j), f l j ≤ S := by
    rw [hswap]
    exact Finset.single_le_sum (f := fun l => ∑ i ∈ G.filter (fun i => i < l), f i l)
      (fun l _ => Finset.sum_nonneg (fun i _ => hnn i l)) hj
  have hsplit : ∑ l ∈ G.erase j, f j l ≤
      ∑ l ∈ G.filter (fun l => j < l), f j l + ∑ l ∈ G.filter (fun l => l < j), f l j := by
    rw [← Finset.sum_filter_add_sum_filter_not (G.erase j) (fun l => j < l)]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_erase] at hl ⊢
        exact ⟨hl.1.2, hl.2⟩
      · intro l _ _; exact hnn j l
    · have e : ∑ l ∈ (G.erase j).filter (fun l => ¬ j < l), f j l
          = ∑ l ∈ (G.erase j).filter (fun l => ¬ j < l), f l j :=
        Finset.sum_congr rfl (fun l _ => hsymm j l)
      rw [e]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_erase, not_lt] at hl ⊢
        exact ⟨hl.1.2, lt_of_le_of_ne hl.2 hl.1.1⟩
      · intro l _ _; exact hnn l j
  linarith

theorem ec_pair_nonneg {N : ℕ} (δ σ : ℝ) (Y : Config N) (i j : Fin N) :
    0 ≤ physicalPairForce δ σ Y i j := by
  unfold physicalPairForce charge
  positivity

theorem ec_pair_cont {N : ℕ} (δ σ : ℝ) (hK : Continuous (coreForce (coreRadius δ N) σ))
    (γ : ℝ → Config N) (hγ : Continuous γ) (i l : Fin N) :
    Continuous (fun u => physicalPairForce δ σ (γ u) i l) := by
  unfold physicalPairForce charge
  apply Continuous.mul continuous_const
  apply continuous_norm.comp
  apply hK.comp
  exact (continuous_fst.comp ((continuous_apply i).comp hγ)).sub
    (continuous_fst.comp ((continuous_apply l).comp hγ))

theorem ec_speed_cont {N : ℕ} (γ : ℝ → Config N) (hγ : Continuous γ) (i l : Fin N) :
    Continuous (fun u => pairSpeed (γ u) i l) := by
  unfold pairSpeed
  apply continuous_norm.comp
  exact (continuous_snd.comp ((continuous_apply i).comp hγ)).sub
    (continuous_snd.comp ((continuous_apply l).comp hγ))

theorem ec_force_cont {N : ℕ} (δ σ : ℝ) (hK : Continuous (coreForce (coreRadius δ N) σ))
    (γ : ℝ → Config N) (hγ : Continuous γ) (j : Fin N) :
    Continuous (fun u => force δ σ (γ u) j) := by
  unfold force CoulombCutoff.particleForce
  refine Continuous.smul (f := fun _ : ℝ => (N:ℝ)⁻¹) continuous_const ?_
  refine continuous_finsetSum _ (fun l _ => ?_)
  apply hK.comp
  exact (continuous_fst.comp ((continuous_apply j).comp hγ)).sub
    (continuous_fst.comp ((continuous_apply l).comp hγ))

theorem ec_W_cont {N : ℕ} (δ σ : ℝ) (hK : Continuous (coreForce (coreRadius δ N) σ))
    (γ : ℝ → Config N) (hγ : Continuous γ) (G : Finset (Fin N)) :
    Continuous (fun u => ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
      physicalPairForce δ σ (γ u) i l * (1 + pairSpeed (γ u) i l / scatterS δ N)) := by
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine continuous_finsetSum _ (fun l _ => ?_)
  apply Continuous.mul (ec_pair_cont δ σ hK γ hγ i l)
  apply Continuous.add continuous_const
  apply Continuous.div_const
  exact ec_speed_cont γ hγ i l

theorem ec_E_cont {N : ℕ} (δ σ : ℝ) (hK : Continuous (coreForce (coreRadius δ N) σ))
    (γ : ℝ → Config N) (hγ : Continuous γ) (G : Finset (Fin N)) :
    Continuous (fun u => ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
      physicalPairForce δ σ (γ u) i l) := by
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine continuous_finsetSum _ (fun l _ => ?_)
  exact ec_pair_cont δ σ hK γ hγ i l

/-- Pointwise bound on the vector force of `j ∈ G`: its internal part is at most twice the
weighted ordered-pair work, its external part at most the full exterior sum. -/
theorem ec_pointwise {N : ℕ} (δ σ : ℝ) (Y : Config N) (G : Finset (Fin N)) (j : Fin N) (hj : j ∈ G) :
    ‖force δ σ Y j‖ ≤ 2 * (∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
        physicalPairForce δ σ Y i l * (1 + pairSpeed Y i l / scatterS δ N)) +
      ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y i l := by
  have hS0 : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  have hwt : ∀ i l, physicalPairForce δ σ Y i l ≤
      physicalPairForce δ σ Y i l * (1 + pairSpeed Y i l / scatterS δ N) := by
    intro i l
    apply le_mul_of_one_le_right (ec_pair_nonneg δ σ Y i l)
    have : 0 ≤ pairSpeed Y i l / scatterS δ N := div_nonneg (norm_nonneg _) hS0
    linarith
  have hrow : ∑ l ∈ G.erase j, physicalPairForce δ σ Y j l ≤
      2 * ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l), physicalPairForce δ σ Y i l :=
    ec_row_bound (fun a b => physicalPairForce δ σ Y a b) (fun a b => ec_pair_symm δ σ Y a b)
      (fun a b => ec_pair_nonneg δ σ Y a b) G j hj
  have hW : ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l), physicalPairForce δ σ Y i l ≤
      ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
        physicalPairForce δ σ Y i l * (1 + pairSpeed Y i l / scatterS δ N) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun l _ => hwt i l))
  have hext : ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y j l ≤
      ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y i l :=
    Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
        physicalPairForce δ σ Y i l)
      (fun i _ => Finset.sum_nonneg (fun l _ => ec_pair_nonneg δ σ Y i l)) hj
  have hsplit : ∑ l ∈ Finset.univ.erase j, physicalPairForce δ σ Y j l ≤
      ∑ l ∈ G.erase j, physicalPairForce δ σ Y j l +
        ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ Y j l := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun l => l ∈ G)]
    apply add_le_add
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_erase] at hl ⊢
        exact ⟨hl.1.1, hl.2⟩
      · intro l _ _; exact ec_pair_nonneg δ σ Y j l
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_erase] at hl ⊢
        exact ⟨hl.1.2, hl.2⟩
      · intro l _ _; exact ec_pair_nonneg δ σ Y j l
  have h1 := ec_force_le δ σ Y j
  linarith

/-- Velocity change as the integral of the vector force along a path (FTC plus norm bound). -/
theorem ec_velocity_ftc {N : ℕ} (δ σ : ℝ) (γ : ℝ → Config N) (hγ : Continuous γ) (j : Fin N)
    (hK : Continuous (coreForce (coreRadius δ N) σ))
    (hder : ∀ u, HasDerivAt (fun t => (γ t j).2) (force δ σ (γ u) j) u) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖(γ τ j).2 - (γ 0 j).2‖ ≤ ∫ u in Icc 0 τ, ‖force δ σ (γ u) j‖ := by
  have hint : IntervalIntegrable (fun u => force δ σ (γ u) j) volume 0 τ :=
    (ec_force_cont δ σ hK γ hγ j).intervalIntegrable 0 τ
  have hFTC : ∫ u in (0:ℝ)..τ, force δ σ (γ u) j = (γ τ j).2 - (γ 0 j).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) hint
  have hnorm : ‖∫ u in (0:ℝ)..τ, force δ σ (γ u) j‖ ≤ ∫ u in (0:ℝ)..τ, ‖force δ σ (γ u) j‖ :=
    intervalIntegral.norm_integral_le_integral_norm hτ
  have hIoc : ∫ u in (0:ℝ)..τ, ‖force δ σ (γ u) j‖ = ∫ u in Icc 0 τ, ‖force δ σ (γ u) j‖ := by
    rw [intervalIntegral.integral_of_le hτ, integral_Icc_eq_integral_Ioc]
  rw [hIoc, hFTC] at hnorm
  exact hnorm

/-- (EC1) Group virial (deterministic, `projected_virial` applied to the launch group `G` entering at time `0`,
all other labels entering at `τ+1`): for `G` with `|G| ≤ m₀`, `m₀ ≥ 1`,
`∫_0^τ ∑_{i<j ∈ G} F_ij (1 + |w_ij|/s) ≤ C (m₀³ s + m₀ · Ext_G(τ))`, `Ext_G(τ) = ∫_0^τ ∑_{i ∈ G} ∑_{j ∉ G} F_ij`.
Consequently every `j ∈ G` has `‖v_j(τ) - v_j(0)‖ ≤ C (m₀³ s + (1+m₀) Ext_G(τ))`. -/
theorem group_velocity_change (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ τ : ℝ, 0 ≤ τ → ∀ G : Finset (Fin N), ∀ m₀ : ℕ, 1 ≤ m₀ → G.card ≤ m₀ →
      ∀ j ∈ G, ‖(particleFlow δ σ τ Z j).2-(Z j).2‖ ≤
        C*((m₀:ℝ)^3*scatterS δ N+(1+m₀)*∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l) := by
  obtain ⟨Cp, hCp, hpv⟩ := projected_virial δ σ hδ hδ' hσ hσ'
  refine ⟨2*Cp+1, by linarith, ?_⟩
  intro N hN Z hZ τ hτ G m₀ hm₀ hcard j hj
  have hN1 : 1 ≤ N := by omega
  have hfacts := particleFlow_facts (δ := δ) hN1 hσ hσ'
  have hpath := hfacts.2.1 Z hZ
  have hγ : Continuous (fun t => particleFlow δ σ t Z) :=
    continuous_iff_continuousAt.2 fun u => (hpath.2.2 u).continuousAt
  have hK : Continuous (coreForce (coreRadius δ N) σ) :=
    (coreForce_bound (coreRadius_pos hN1 δ) hσ hσ').1
  have hder : ∀ u, HasDerivAt (fun t => (particleFlow δ σ t Z j).2)
      (force δ σ (particleFlow δ σ u Z) j) u := by
    intro u
    have h := hasDerivAt_pi.mp (hpath.2.2 u) j
    exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u h
  have hftc : ‖(particleFlow δ σ τ Z j).2 - (particleFlow δ σ 0 Z j).2‖ ≤
      ∫ u in Icc 0 τ, ‖force δ σ (particleFlow δ σ u Z) j‖ :=
    ec_velocity_ftc δ σ (fun t => particleFlow δ σ t Z) hγ j hK hder τ hτ
  rw [hfacts.2.2.1 Z] at hftc
  -- the active set: `G` on `[0, τ]`
  obtain ⟨entry, hentry⟩ : ∃ e : Fin N → ℝ, e = fun i => if i ∈ G then 0 else τ + 1 := ⟨_, rfl⟩
  have hact : ∀ t ∈ Icc 0 τ, activeLabels entry t = G := by
    intro t ht
    ext i
    simp only [activeLabels, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i ∈ G
    · simp only [hentry, if_pos h]
      exact iff_of_true ht.1 h
    · simp only [hentry, if_neg h]
      exact iff_of_false (fun h' => by linarith [ht.2, h']) h
  have hcardk : ∀ t ∈ Icc 0 τ, (activeLabels entry t).card ≤ m₀ :=
    fun t ht => by rw [hact t ht]; exact hcard
  have hpv' := hpv N hN1 Z hZ 0 τ hτ m₀ hm₀ entry hcardk
  have hWeq : physicalWeightedWork δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) 0 τ
      = ∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l * (1 + pairSpeed (particleFlow δ σ u Z) i l / scatterS δ N) := by
    unfold physicalWeightedWork
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [hact t ht]
  have hEeq : physicalExterior δ σ (fun t => particleFlow δ σ t Z) (activeLabels entry) 0 τ
      = ∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l := by
    unfold physicalExterior
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [hact t ht]
  rw [hWeq, hEeq] at hpv'
  -- integrability and pointwise comparison
  have hFc : Continuous (fun u => ‖force δ σ (particleFlow δ σ u Z) j‖) :=
    (ec_force_cont δ σ hK (fun t => particleFlow δ σ t Z) hγ j).norm
  have hWc := ec_W_cont δ σ hK (fun t => particleFlow δ σ t Z) hγ G
  have hEc := ec_E_cont δ σ hK (fun t => particleFlow δ σ t Z) hγ G
  have hEnn : 0 ≤ ∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
      physicalPairForce δ σ (particleFlow δ σ u Z) i l :=
    setIntegral_nonneg measurableSet_Icc (fun u _ =>
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => ec_pair_nonneg δ σ _ i l)))
  have hmono : ∫ u in Icc 0 τ, ‖force δ σ (particleFlow δ σ u Z) j‖ ≤
      ∫ u in Icc 0 τ, (2 * (∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l * (1 + pairSpeed (particleFlow δ σ u Z) i l / scatterS δ N)) +
        ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ (particleFlow δ σ u Z) i l) :=
    setIntegral_mono_on (hFc.integrableOn_Icc) (((hWc.const_mul 2).add hEc).integrableOn_Icc)
      measurableSet_Icc (fun u _ => ec_pointwise δ σ _ G j hj)
  have hsplitInt : ∫ u in Icc 0 τ, (2 * (∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l * (1 + pairSpeed (particleFlow δ σ u Z) i l / scatterS δ N)) +
        ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G), physicalPairForce δ σ (particleFlow δ σ u Z) i l)
      = 2 * (∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ G.filter (fun l => i < l),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l * (1 + pairSpeed (particleFlow δ σ u Z) i l / scatterS δ N))
        + ∫ u in Icc 0 τ, ∑ i ∈ G, ∑ l ∈ Finset.univ.filter (fun l => l ∉ G),
          physicalPairForce δ σ (particleFlow δ σ u Z) i l := by
    rw [integral_add ((hWc.const_mul 2).integrableOn_Icc) (hEc.integrableOn_Icc), integral_const_mul]
  have hA : 0 ≤ (m₀:ℝ)^3 * scatterS δ N := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hm0 : (0:ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have hCp' : 0 ≤ Cp := hCp.le
  have hmono2 := le_of_le_of_eq hmono hsplitInt
  have hfin := le_trans hftc hmono2
  nlinarith [mul_nonneg hCp' hEnn, mul_nonneg hm0 hEnn, mul_nonneg hCp' hA, mul_nonneg hCp' hm0]

end RepulsiveChaos
