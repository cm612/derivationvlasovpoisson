module
public import RepulsiveChaos.Blocks.Bumps.SumGradient

/-! # Part BE, exterior: the exterior force term against the bump gradient (BS13). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

theorem charge_nonneg' (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  exact inv_nonneg.2 (Nat.cast_nonneg N)

/-- The exterior integrand is measurable in the time. -/
theorem phys_ext_measurable (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1)
    (es : List (GroupEntry N)) :
    Measurable (fun u : ℝ => ∑ i ∈ blockActive b es u,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j) := by
  have h := ec2_meas_mixed (blockActive b es) (fun i => measurableSet_mem_blockActive b es i)
    Finset.univ (fun _ _ _ => True) (fun _ _ => MeasurableSet.univ)
    (fun a c u => physicalPairForce b.δ b.σ (blockPath b u) a c)
    (fun a c => physicalPairForce_measurable b hN hσ0 hσ1 a c)
  simpa using h

/-- The exterior integrand is bounded. -/
theorem phys_ext_bdd (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1)
    (es : List (GroupEntry N)) (u : ℝ) :
    0 ≤ (∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j) ∧
    (∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j) ≤
      (N : ℝ) * N * (charge N * (coreRadius b.δ N)^(-2:ℝ)) := by
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hK0 : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) :=
    mul_nonneg (charge_nonneg' N) (Real.rpow_nonneg hε.le _)
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    physicalPairForce_nonneg _ _ _ _ _)), ?_⟩
  calc (∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j)
      ≤ ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        (charge N * (coreRadius b.δ N)^(-2:ℝ)) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          (physicalPairForce_le b.δ b.σ hε hσ0 hσ1 (blockPath b u) i j).2))
    _ = ((blockActive b es u).card : ℝ) * (((Finset.univ.filter (fun j => j ∉ blockActive b es u)).card : ℝ) *
          (charge N * (coreRadius b.δ N)^(-2:ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * ((N : ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ))) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact_mod_cast (Finset.card_le_univ _).trans (by simp)
        · apply mul_le_mul _ le_rfl hK0 (by positivity)
          exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    _ = (N : ℝ) * N * (charge N * (coreRadius b.δ N)^(-2:ℝ)) := by ring

/-- Pointwise bound: the exterior force against the bump gradient is at most `Cψ W` times the exterior pair sum. -/
theorem ext_pointwise (ψ : Pos → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ)
    (Cψ : ℝ) (hG : ∀ z : Phase, ‖gradient (fun v => encounterBump ψ b es u (z.1, v)) z.2‖ ≤ Cψ * bumpW b.δ N) :
    ‖∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)‖ ≤
      Cψ * bumpW b.δ N * ∑ i ∈ blockActive b es u,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
          physicalPairForce b.δ b.σ (blockPath b u) i j := by
  have hF : ∀ i, ‖∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
      charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j := by
    intro i
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [norm_smul, Real.norm_of_nonneg (charge_nonneg' N)]
    rfl
  calc ‖∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)‖
      ≤ ∑ i ∈ blockActive b es u, ‖inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ blockActive b es u, (∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
          physicalPairForce b.δ b.σ (blockPath b u) i j) * (Cψ * bumpW b.δ N) :=
        Finset.sum_le_sum (fun i _ => (norm_inner_le_norm _ _).trans
          (mul_le_mul (hF i) (hG (blockPath b u i)) (norm_nonneg _)
            (Finset.sum_nonneg (fun j _ => physicalPairForce_nonneg _ _ _ _ _))))
    _ = Cψ * bumpW b.δ N * ∑ i ∈ blockActive b es u,
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
          physicalPairForce b.δ b.σ (blockPath b u) i j := by
        rw [← Finset.sum_mul, mul_comm]

/-- (BS13) Exterior term: for `t ∈ [0,len]`,
`|∫_{[0,t]} ∑_{i∈B u} ⟨∑_{l ∉ B u} q • coreForce (x_i - x_l), ∇_v encounterBump⟩| ≤ Cψ W · physicalExterior`. -/
theorem exterior_term_le (ψ : Pos → ℝ) (hψ : EntryBump ψ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ N : ℕ, 1 ≤ N → ∀ b : PhysicalBlock N, b.σ = σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      |∫ u in Icc 0 t, ∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)| ≤
        Cψ * bumpW b.δ N * physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t := by
  obtain ⟨Cψ, hCψ, hG⟩ := bump_gradient_bound ψ hψ
  refine ⟨Cψ, hCψ, fun N hN b hσb hl0 hlH es hes t ht => ?_⟩
  have hσ0 : 0 < b.σ := hσb ▸ hσ
  have hσ1 : b.σ < 1 := hσb ▸ hσ'
  have hmeas := phys_ext_measurable b hN hσ0 hσ1 es
  have hint : IntegrableOn (fun u => ∑ i ∈ blockActive b es u,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
        physicalPairForce b.δ b.σ (blockPath b u) i j) (Icc 0 t) :=
    integrableOn_of_meas_bdd hmeas (fun u => (phys_ext_bdd b hN hσ0 hσ1 es u).1)
      (M := (N : ℝ) * N * (charge N * (coreRadius b.δ N)^(-2:ℝ)))
      (fun u => (phys_ext_bdd b hN hσ0 hσ1 es u).2) t
  have hpt : ∀ u ∈ Icc 0 t, ‖∑ i ∈ blockActive b es u, inner ℝ (∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u),
          charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u l).1))
          (gradient (fun v => encounterBump ψ b es u ((blockPath b u i).1, v)) (blockPath b u i).2)‖ ≤
        Cψ * bumpW b.δ N * ∑ i ∈ blockActive b es u,
          ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
            physicalPairForce b.δ b.σ (blockPath b u) i j := by
    intro u hu
    have huL : u ∈ Icc 0 b.len := ⟨hu.1, hu.2.trans ht.2⟩
    exact ext_pointwise ψ b es u Cψ (fun z => hG N hN b hl0 hlH es hes u huL z)
  have key := norm_integral_le_of_norm_le (hint.const_mul (Cψ * bumpW b.δ N))
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun u hu => hpt u hu)))
  rw [integral_const_mul, Real.norm_eq_abs] at key
  unfold physicalExterior
  exact key

end RepulsiveChaos.BlockTestSplit
