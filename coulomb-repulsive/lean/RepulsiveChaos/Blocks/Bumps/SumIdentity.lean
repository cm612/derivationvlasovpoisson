module
public import RepulsiveChaos.Blocks.Bumps.SumIntegrable

/-! # Part BE, identity: the bump sum identity (BE4). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- The bump value is nonnegative. -/
theorem encounterBump_nonneg' (ψ : Pos → ℝ) (hψ : EntryBump ψ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (z : Phase) : 0 ≤ encounterBump ψ b es u z := by
  rw [encounterBump_eq_sum]
  apply mul_nonneg (sq_nonneg _)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact bumpAt_nonneg' ψ hψ _ _ _ _
  · exact le_rfl

/-- The exterior part of the block is nonnegative. -/
theorem phys_ext_nonneg' (δ σ : ℝ) (Z : ℝ → Config N) (m : ℝ → Finset (Fin N)) (a c : ℝ) :
    0 ≤ RepulsiveChaos.physicalExterior δ σ Z m a c := by
  unfold RepulsiveChaos.physicalExterior
  exact setIntegral_nonneg measurableSet_Icc (fun u _ => Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => RepulsiveChaos.physicalPairForce_nonneg _ _ _ _ _)))

/-- (BE4) `bump_sum_identity` (statement as in the plan, with `0 < C₀` after `hσ'`). -/
theorem bump_sum_identity (δ σ C₀ : ℝ) (ψ : Pos → ℝ) (hψ : EntryBump ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) (hC₀ : 0 < C₀) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (bumpW δ N)^2*(encounterCount es t:ℝ) ≤
        |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| + Cψ*bumpW δ N*blockExterior b es t := by
  obtain ⟨Cψ12, hCψ12, hG12⟩ := bump_gradient_bound ψ hψ
  obtain ⟨Cψ, hCψ, hE⟩ := exterior_term_le ψ hψ σ hσ hσ'
  obtain ⟨N₁, hm⟩ := mass_balance δ C₀ hδ hδ' σ hσ hσ' hC₀ ψ hψ
  obtain ⟨N₂, hr⟩ := removal_loss δ C₀ hδ hδ' ψ hψ
  refine ⟨Cψ, hCψ, max N₁ N₂, fun N hN hN2 b hδb hσb hC0b hg hl0 hlH es hes t ht => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hNm : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hσp : 0 < b.σ := hσb ▸ hσ
  have hσl : b.σ < 1 := hσb ▸ hσ'
  have hgb : b.initial ∈ goodInitial b.δ b.σ := by rw [hδb, hσb]; exact hg
  have hW := (bump_scales_pos b hN1).1
  have ht' : t ∈ Icc 0 b.len := ht
  -- the two bump-level facts
  have h8 := hm N hNm hN1 b hδb hσb hC0b hgb hl0 hlH es hes t ht'
  have hrl := hr N hNr b hδb hC0b hgb hl0 hlH es hes t ht'
  have hphi : 0 ≤ bumpPhi ψ b es t := Finset.sum_nonneg (fun i _ => encounterBump_nonneg' ψ hψ b es t _)
  -- the integral split (BS14), with the integrability proved above
  have hint := integral_split b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2)
    (hint1_integrable ψ hψ b hgb hσp hσl hN1 hl0 hlH es t ht' Cψ12 hCψ12.le (hG12 N hN1 b hl0 hlH es hes))
    (hint2_integrable ψ hψ b hgb hσp hσl hN1 hl0 hlH es t ht' Cψ12 hCψ12.le (hG12 N hN1 b hl0 hlH es hes))
    (hint3_integrable ψ hψ b hgb hσp hσl hN1 hl0 hlH es t ht' Cψ12 hCψ12.le (hG12 N hN1 b hl0 hlH es hes))
  have hsplit := h8.trans hint
  have hext := hE N hN1 b hσb hl0 hlH es hes t ht'
  have hphys : RepulsiveChaos.physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t ≤ blockExterior b es t := by
    unfold blockExterior
    have := phys_ext_nonneg' b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t
    linarith
  have hCW : 0 ≤ Cψ * bumpW b.δ N := mul_nonneg hCψ.le hW.le
  have hmul := mul_le_mul_of_nonneg_left hphys hCW
  rw [← hδb]
  have habs1 := le_abs_self (blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2))
  have habs2 := le_abs_self (∫ u in Icc 0 t, ∑ i ∈ blockActive b es u,
      inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
        charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1))
        (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2))
  linarith [hsplit, hrl, hphi, habs1, habs2, hext, hmul]

end RepulsiveChaos.BlockTestSplit
