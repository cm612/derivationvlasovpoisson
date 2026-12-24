module
public import RepulsiveChaos.Blocks.Bumps.SumIdentity
public import RepulsiveChaos.Blocks.Bumps.Count
public import RepulsiveChaos.Blocks.Bumps.VelocityCount

/-! # Part BE, assembly: `block_entry_count` (BE5). The frozen statement is in `Blocks/EntryCount.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

/-- The mixed impulse is nonnegative. -/
theorem mixedImpulse_nonneg' {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    0 ≤ mixedImpulse b es t := by
  have hmixeq : mixedImpulse b es t = ∫ u in Icc 0 t, mixedIntegrandOn b es (Finset.univ : Finset (Fin N)) u := rfl
  rw [hmixeq]
  exact setIntegral_nonneg measurableSet_Icc (fun u _ => mixedIntegrandOn_nonneg b es (Finset.univ : Finset (Fin N)) u)

/-- The block exterior is nonnegative. -/
theorem blockExterior_nonneg' {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    0 ≤ blockExterior b es t := by
  unfold blockExterior
  have h1 := phys_ext_nonneg' b.δ b.σ (blockPath b) (blockActive b es) 0 t
  have h2 := phys_ext_nonneg' b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t
  linarith

/-- (BE5) Assembly of `block_entry_count` (statement copied verbatim from `Blocks/EntryCount.lean`). -/
theorem block_entry_count_assembly (δ σ Cstar C₀ Cext : ℝ)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hext : 0 < Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es →
      (initialBlockSet b).card ≤ (1+b.m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
    ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b →
      blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) →
      (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time,
          ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce δ σ (blockPath b u) i l)) →
      ((blockActive b es t).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale δ N +
        C*(b.m₀:ℝ)*(mixedImpulse b es t/blockH N+
          |blockSigned b es t (fun u z => gradient
            (fun v => encounterBump ψ b es u (z.1,v)) z.2)|/(bumpW δ N)^2+
          blockExterior b es t/bumpW δ N) := by
  obtain ⟨Cψ, hCψ, N₁, hbs⟩ := bump_sum_identity δ σ C₀ ψ hψ hδ hδ' hσ (by linarith) hC₀
  refine ⟨max (max Cext Cψ) 1, lt_of_lt_of_le one_pos (le_max_right _ _), N₁,
    fun N hN hN2 b hδb hσb hCb hC0b hg hl0 hlH es hes hinit hgrp t ht _hbud _hexb hcharge => ?_⟩
  set C0 := max (max Cext Cψ) 1 with hC0def
  have hC1 : Cext ≤ C0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : Cψ ≤ C0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC3 : 1 ≤ C0 := le_max_right _ _
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hWH := bump_scales_pos b hN1
  have hW : 0 < bumpW δ N := by have h := hWH.1; rw [hδb] at h; exact h
  have hH : 0 < blockH N := hWH.2
  have hσ0 : 0 < b.σ := by rw [hσb]; exact hσ
  have hσ1 : b.σ < 1 := by rw [hσb]; linarith
  have hsb := hbs N hN hN2 b hδb hσb hC0b hg hl0 hlH es hes t ht
  have hcharge' : ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
      blockH N ≤ Cext*(∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce b.δ b.σ (blockPath b u) i l) := by
    rw [hδb, hσb]; exact hcharge
  have hvel := velocity_count_bound b es hes hσ0 hσ1 t Cext hext hcharge'
  have hgrp' : ∀ i ∉ initialBlockSet b, (launchGroup b.δ (blockInitial b) i).card ≤ b.m₀ := by
    rw [hδb]; exact hgrp
  have hcard := active_card_decomposition b es hes hgrp' t
  -- BE2: velocity entries
  have hvel' : (velocityCount es t:ℝ) ≤ Cext * (mixedImpulse b es t / blockH N) := by
    rw [mul_div_assoc', le_div_iff₀ hH]; linarith
  -- BE4: encounter entries
  have hW2 : 0 < (bumpW δ N)^2 := by positivity
  have henc0 : (encounterCount es t:ℝ) ≤
      (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| +
        Cψ*bumpW δ N*blockExterior b es t) / (bumpW δ N)^2 := by
    rw [le_div_iff₀ hW2]; linarith [hsb]
  have e2 : (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| +
        Cψ*bumpW δ N*blockExterior b es t) / (bumpW δ N)^2 =
      |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2 +
        Cψ*(blockExterior b es t / bumpW δ N) := by
    field_simp
  have henc : (encounterCount es t:ℝ) ≤
      |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2 +
        Cψ*(blockExterior b es t / bumpW δ N) := e2 ▸ henc0
  -- nonnegativity of the normalised terms
  have hM0 : 0 ≤ mixedImpulse b es t / blockH N := div_nonneg (mixedImpulse_nonneg' b es t) hH.le
  have hS0 : 0 ≤ |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| /
      (bumpW δ N)^2 := div_nonneg (abs_nonneg _) hW2.le
  have hE0 : 0 ≤ blockExterior b es t / bumpW δ N := div_nonneg (blockExterior_nonneg' b es t) hW.le
  have hm0 : (0:ℝ) ≤ (b.m₀:ℝ) := Nat.cast_nonneg _
  -- the bound on the encounter and velocity contributions
  have h1 : (encounterCount es t:ℝ) + (velocityCount es t:ℝ) ≤
      C0 * (mixedImpulse b es t / blockH N) + C0 *
        (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2) +
        C0 * (blockExterior b es t / bumpW δ N) := by
    have hA : Cψ*(blockExterior b es t / bumpW δ N) ≤ C0 * (blockExterior b es t / bumpW δ N) :=
      mul_le_mul_of_nonneg_right hC2 hE0
    have hB : Cext * (mixedImpulse b es t / blockH N) ≤ C0 * (mixedImpulse b es t / blockH N) :=
      mul_le_mul_of_nonneg_right hC1 hM0
    have hS : |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2 ≤
        C0 * (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2) :=
      le_mul_of_one_le_left hS0 hC3
    linarith
  have hfin : (b.m₀:ℝ) * ((encounterCount es t:ℝ) + (velocityCount es t:ℝ)) ≤
      (b.m₀:ℝ) * (C0 * (mixedImpulse b es t / blockH N) + C0 *
        (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2) +
        C0 * (blockExterior b es t / bumpW δ N)) :=
    mul_le_mul_of_nonneg_left h1 hm0
  have hrw : (b.m₀:ℝ) * (C0 * (mixedImpulse b es t / blockH N) + C0 *
        (|blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2) +
        C0 * (blockExterior b es t / bumpW δ N)) =
      C0 * (b.m₀:ℝ) * (mixedImpulse b es t / blockH N + |blockSigned b es t (fun u z => gradient
        (fun v => encounterBump ψ b es u (z.1,v)) z.2)| / (bumpW δ N)^2 + blockExterior b es t / bumpW δ N) := by
    ring
  linarith [hcard, hinit, hfin, hrw]

end RepulsiveChaos.BlockTestSplit
