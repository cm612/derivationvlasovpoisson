module
public import RepulsiveChaos.Blocks.Defs
public import RepulsiveChaos.Infra.Flow

/-! Deterministic polynomial a priori bound on a block (GB4): the force on each particle is at most `N²`
along any configuration (`coreForce ≤ ε⁻²`, `ε = coreRadius ≥ N⁻¹`), so velocities and positions grow at most
linearly in time on a block of length `≤ 1`, and stay `≤ N³` (`N ≥ 3`). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set

/-- Force on any particle is at most `N²`. -/
theorem gb_force_le {N : ℕ} (δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) :
    ‖CoulombCutoff.particleForce (coreForce (coreRadius δ N) σ) Z i‖ ≤ (N:ℝ)^2 := by
  have hNpos : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hεN : (N:ℝ)⁻¹ ≤ coreRadius δ N := by
    unfold coreRadius
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hε : 0 < coreRadius δ N := lt_of_lt_of_le (inv_pos.mpr hNpos) hεN
  have hA : (coreRadius δ N) ^ (-2:ℝ) ≤ (N:ℝ)^2 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hNpos) hεN (by norm_num : (-2:ℝ) ≤ 0)
    have h2 : ((N:ℝ)⁻¹) ^ (-2:ℝ) = (N:ℝ)^2 := by
      rw [Real.rpow_neg (inv_nonneg.mpr hNpos.le), Real.rpow_two, inv_pow, inv_inv]
    linarith
  have hS : ‖∑ j ∈ Finset.univ.erase i, coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖
      ≤ (N:ℝ) * (N:ℝ)^2 := by
    have hsum : ∑ j ∈ Finset.univ.erase i, ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖
        ≤ (Finset.univ.erase i).card • (N:ℝ)^2 :=
      Finset.sum_le_card_nsmul _ _ _ (fun j _ => ((coreForce_bound hε hσ hσ').2 _).trans hA)
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc ‖∑ j ∈ Finset.univ.erase i, coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖coreForce (coreRadius δ N) σ ((Z i).1 - (Z j).1)‖ :=
          norm_sum_le _ _
      _ ≤ ((Finset.univ.erase i).card : ℝ) * (N:ℝ)^2 := by
          rw [← nsmul_eq_mul]; exact hsum
      _ ≤ (N:ℝ) * (N:ℝ)^2 := mul_le_mul_of_nonneg_right hcard (by positivity)
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
  have hfac : (N:ℝ)⁻¹ * ((N:ℝ) * (N:ℝ)^2) = (N:ℝ)^2 := by field_simp
  have := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hNpos.le)
  linarith

/-- Velocities and positions of a configuration in `goodInitial` stay `≤ N³` for times in `[0, len]`, `len ≤ 1`. -/
theorem gb_path_bound {N : ℕ} (δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) (hN : 3 ≤ N)
    (Y : Config N) (hY : Y ∈ goodInitial δ σ) (len : ℝ) (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1)
    (hsum : ∀ i, ‖(Y i).1‖ + ‖(Y i).2‖ ≤ N) :
    ∀ u ∈ Icc 0 len, ∀ i, ‖(particleFlow δ σ u Y i).1‖ + ‖(particleFlow δ σ u Y i).2‖ ≤ (N:ℝ)^3 := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hfacts := particleFlow_facts (δ := δ) hN1 hσ hσ'
  have hT := hfacts.2.1 Y hY
  have hzero := hfacts.2.2.1 Y
  have hd : ∀ t, HasDerivAt (fun s => particleFlow δ σ s Y) (field δ σ (particleFlow δ σ t Y)) t :=
    fun t => hT.2.2 t
  intro u hu i
  have hvel_d : ∀ t, HasDerivAt (fun s => (particleFlow δ σ s Y i).2)
      (CoulombCutoff.particleForce (coreForce (coreRadius δ N) σ) (particleFlow δ σ t Y) i) t :=
    fun t => (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hd t) i)
  have hpos_d : ∀ t, HasDerivAt (fun s => (particleFlow δ σ s Y i).1) (particleFlow δ σ t Y i).2 t :=
    fun t => (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hd t) i)
  have hF : ∀ t, ‖CoulombCutoff.particleForce (coreForce (coreRadius δ N) σ) (particleFlow δ σ t Y) i‖
      ≤ (N:ℝ)^2 := fun t => gb_force_le δ σ hδ hσ hσ' hN1 _ i
  have hvel : ∀ s ∈ Icc 0 len, ‖(particleFlow δ σ s Y i).2 - (particleFlow δ σ 0 Y i).2‖ ≤ (N:ℝ)^2 * (s - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun x => CoulombCutoff.particleForce (coreForce (coreRadius δ N) σ) (particleFlow δ σ x Y) i)
      (fun x _ => (hvel_d x).hasDerivWithinAt) (fun x _ => hF x)
  rw [hzero] at hvel
  have hpos : ∀ s ∈ Icc 0 len, ‖(particleFlow δ σ s Y i).1 - (particleFlow δ σ 0 Y i).1‖
      ≤ (‖(Y i).2‖ + (N:ℝ)^2 * len) * (s - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun x => (particleFlow δ σ x Y i).2) (fun x _ => (hpos_d x).hasDerivWithinAt) ?_
    intro x hx
    have h2 := norm_sub_norm_le (particleFlow δ σ x Y i).2 (Y i).2
    have h3 : (N:ℝ)^2 * (x - 0) ≤ (N:ℝ)^2 * len :=
      mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
    have h4 := hvel x ⟨hx.1, hx.2.le⟩
    linarith
  rw [hzero] at hpos
  have hu0 : 0 ≤ u := hu.1
  have hul : u ≤ len := hu.2
  have hu1 : u ≤ 1 := hul.trans hlen1
  have hvu := hvel u ⟨hu0, hul⟩
  have hpu := hpos u ⟨hu0, hul⟩
  have ha : 0 ≤ ‖(Y i).2‖ := norm_nonneg _
  have hA : (0:ℝ) ≤ (N:ℝ)^2 := by positivity
  have hs := hsum i
  have hv' := norm_sub_le ((particleFlow δ σ u Y i).2) ((Y i).2)
  have hx' := norm_sub_le ((particleFlow δ σ u Y i).1) ((Y i).1)
  have hvn : ‖(particleFlow δ σ u Y i).2‖ ≤ ‖(Y i).2‖ + (N:ℝ)^2 := by
    have : (N:ℝ)^2 * (u - 0) ≤ (N:ℝ)^2 := by nlinarith
    linarith [norm_sub_norm_le (particleFlow δ σ u Y i).2 (Y i).2]
  have hkey : (‖(Y i).2‖ + (N:ℝ)^2 * len) * (u - 0) ≤ ‖(Y i).2‖ + (N:ℝ)^2 := by
    have hl0 : 0 ≤ len := hlen0
    nlinarith [mul_nonneg ha (sub_nonneg.2 hu1), mul_nonneg hA (mul_nonneg hl0 hu0),
      mul_nonneg hA (sub_nonneg.2 hu1), mul_nonneg hA (sub_nonneg.2 hlen1)]
  have hpn : ‖(particleFlow δ σ u Y i).1‖ ≤ ‖(Y i).1‖ + (‖(Y i).2‖ + (N:ℝ)^2) := by
    linarith [norm_sub_norm_le (particleFlow δ σ u Y i).1 (Y i).1]
  have hfinal : 2 * (N:ℝ) + 2 * (N:ℝ)^2 ≤ (N:ℝ)^3 := by nlinarith
  nlinarith [norm_nonneg (Y i).1]

/-- (GB4) `block_polynomial_bound`: on a block of length `≤ H`, positions and speeds stay `≤ N³` if they are `≤ N` at the start.
Proof: `blockPath b u = particleFlow u (blockInitial b)` (group law), then `gb_path_bound` with `N₀ = 3`. -/
theorem block_polynomial_bound (δ σ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3 := by
  refine ⟨3, fun N hN b hbδ hbσ hgood hlen0 hlenH hinit u hu i => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hH1 : blockH N ≤ 1 := by
    unfold blockH spacingD
    apply Real.sqrt_le_one.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num)
  have hlen1 : b.len ≤ 1 := hlenH.trans hH1
  have hbδ0 : 0 < b.δ := hbδ ▸ hδ
  have hbσ0 : 0 < b.σ := hbσ ▸ hσ
  have hbσ1 : b.σ < 1 := hbσ ▸ hσ'
  have hY : blockInitial b ∈ goodInitial b.δ b.σ := by
    have hg : b.initial ∈ goodInitial b.δ b.σ := by rw [hbδ, hbσ]; exact hgood
    exact ((particleFlow_facts (δ := b.δ) hN1 hbσ0 hbσ1).2.2.2.2.1 (b.t₀+0) b.initial).mpr hg
  have hpath : blockPath b u = particleFlow b.δ b.σ u (blockInitial b) := by
    show particleFlow b.δ b.σ (b.t₀+u) b.initial = particleFlow b.δ b.σ u (particleFlow b.δ b.σ (b.t₀+0) b.initial)
    rw [(particleFlow_facts (δ := b.δ) hN1 hbσ0 hbσ1).2.2.2.1 u (b.t₀+0) b.initial]
    congr 1
    ring
  have key := gb_path_bound b.δ b.σ hbδ0 hbσ0 hbσ1 hN (blockInitial b) hY b.len hlen0 hlen1 hinit u hu i
  rw [hpath]
  exact key

end RepulsiveChaos.BlockTestSplit
