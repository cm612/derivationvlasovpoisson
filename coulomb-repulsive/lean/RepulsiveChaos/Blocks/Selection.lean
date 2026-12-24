module
public import RepulsiveChaos.Blocks.Defs
public import RepulsiveChaos.Blocks.Entries.Construct
public import RepulsiveChaos.Blocks.Launch.Assembly
public import RepulsiveChaos.Blocks.Regular.Assembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B3: product tests at deterministic launch. Forest of large launch groups,
polynomial ball grid and disjoint batch deletion. m₀ depends on δ, not a,N. -/
theorem launch_group_test (δ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∃ omitted : Finset (Fin N),
        (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
        ((initialExceptional δ Z m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
        (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) ∧
        ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
          ((Finset.univ.filter (fun i => i ∉ omitted ∧
            ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3 :=
  launch_group_test_assembly δ T pad Cdata cdata hδ hδ'

/-- B4: first-entry process on compact physical paths, including cascades;
terminal boundary ties resolved one group at a time. -/
theorem construct_entries {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) :=
  construct_entries_proof b hN hg hσ hσ' hC₀ hlen hlen'

/-- B4/B5: occupation and exterior force from regular paths, strict guards.
The launch test B3 supplies free ball bound, not the headline. -/
theorem regular_block_geometry (δ σ Ca : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCa : 0 < Ca) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
    b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos,
      ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Ca*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      RegularOccupation b es t C ∧
      (∀ u ∈ Icc 0 t, ∀ i ∉ blockActive b es u,
        ‖(blockPath b u i).1-freePosition (blockInitial b) u i‖ ≤
          C₀*(blockH N)^2 ∧ C₀*(blockH N)^2 < groupRadius N/10) ∧
      (∀ u ∈ Icc 0 t, ∀ i,
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
          pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ C) := by
  obtain ⟨C₃, hC₃, N₃, hN₃⟩ := occupation_from_ball_counts δ Ca hδ hδ'
  obtain ⟨Cf, hCf, N₄, hN₄⟩ := far_row_from_ball_counts δ σ Ca tuning.c₀ hδ hδ' ht.1
  obtain ⟨N₁, hN₁⟩ := core_le_step_eventually δ tuning.c₀ hδ hδ' ht.1
  obtain ⟨N₂, hN₂⟩ := charge_small_eventually tuning.c₀ ht.1
  refine ⟨C₃ + Cf + 2, by linarith, fun C₀ Cstar hC₀ hCs => ?_⟩
  obtain ⟨N₅, hN₅⟩ := block_scale_facts δ hδ hδ' C₀ Cstar tuning.c₀ ht.1
  refine ⟨N₃ + N₄ + N₁ + N₂ + N₅ + 2, fun N hN hN2 b hbδ hbσ hbC₀ hbCs hbt hg hlen0 hlenH hca
    es hes t ht_mem hbud => ?_⟩
  subst hbδ hbσ hbC₀ hbCs hbt
  have hN3 := hN₃ N (by omega)
  have hN4' := hN₄ N (by omega)
  have hN5 := hN₅ N (by omega)
  have hεN := hN₁ N (by omega)
  have hqN := hN₂ N (by omega)
  obtain ⟨hsc, -, hK3⟩ := hN5
  obtain ⟨hL1, hgR, hεpos, -, -, -⟩ := occ_scales b.δ hδ hδ' (show 2 ≤ N by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hu_len : ∀ u ∈ Icc 0 t, u ∈ Icc 0 b.len := fun u hu => ⟨hu.1, le_trans hu.2 ht_mem.2⟩
  have hdisp : ∀ u ∈ Icc 0 t, ∀ i ∉ blockActive b es u,
      ‖(blockPath b u i).1 - freePosition (blockInitial b) u i‖ ≤ b.C₀ * (blockH N)^2 := by
    intro u hu i hi
    have h1 := regular_displacement b hg es hes u (hu_len u hu) i hi
    have hut : u ≤ blockH N := le_trans hu.2 (le_trans ht_mem.2 hlenH)
    calc _ ≤ b.C₀ * blockH N * u := h1
      _ ≤ b.C₀ * blockH N * blockH N := mul_le_mul_of_nonneg_left hut (mul_nonneg hC₀.le hH0)
      _ = b.C₀ * (blockH N)^2 := by ring
  have hJ : ∀ u ∈ Icc 0 t, ∀ x : Pos,
      (((Finset.univ.filter (fun j => j ∉ blockActive b es u)).filter
        (fun j => ‖(blockPath b u j).1 - x‖ ≤ 2*groupRadius N)).card : ℝ) ≤ Ca*(logScale N)^3 := by
    intro u hu x
    have hsub : (Finset.univ.filter (fun j => j ∉ blockActive b es u)).filter
        (fun j => ‖(blockPath b u j).1 - x‖ ≤ 2*groupRadius N) ⊆
        Finset.univ.filter (fun i => i ∉ b.omitted ∧
          ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      obtain ⟨⟨-, hjA⟩, hjr⟩ := hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hom => hjA (omitted_subset_active b es u j hom), ?_⟩
      have h1 := hdisp u hu j hjA
      have h2 : ‖freePosition (blockInitial b) u j - (blockPath b u j).1‖ ≤
          b.C₀ * (blockH N)^2 := by rw [norm_sub_rev]; exact h1
      have htri : ‖freePosition (blockInitial b) u j - x‖ ≤
          ‖freePosition (blockInitial b) u j - (blockPath b u j).1‖ +
            ‖(blockPath b u j).1 - x‖ := by
        have e : freePosition (blockInitial b) u j - x =
            (freePosition (blockInitial b) u j - (blockPath b u j).1) +
              ((blockPath b u j).1 - x) := by abel
        rw [e]
        exact norm_add_le _ _
      linarith [hsc]
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) (hca u (hu_len u hu) x)
  have hocc : RegularOccupation b es t (C₃ + Cf + 2) := by
    unfold RegularOccupation
    intro u hu x
    have h := hN3 (Finset.univ.filter (fun j => j ∉ blockActive b es u))
      (fun j => (blockPath b u j).1) (hJ u hu) x
    have hL4 : 0 ≤ (logScale N)^4 := by positivity
    exact le_trans h (mul_le_mul_of_nonneg_right (by linarith) hL4)
  have hactU : ∀ u ∈ Icc 0 t,
      ((blockActive b es u).card : ℝ) * (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) ≤ 2 := by
    intro u hu
    have hsubA : blockActive b es u ⊆ blockActive b es t := blockActive_mono b es hu.2
    have hcardA : ((blockActive b es u).card : ℝ) ≤ ((blockBudget b : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_trans (Finset.card_le_card hsubA) hbud)
    have hK0 : 0 ≤ b.Cstar * likelihoodScale b.δ N :=
      mul_nonneg hCs.le (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hbudget : ((blockBudget b : ℕ) : ℝ) ≤ b.Cstar * likelihoodScale b.δ N + 1 := by
      unfold blockBudget
      exact le_of_lt (Nat.ceil_lt_add_one hK0)
    have hq0 : 0 ≤ charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹ :=
      mul_nonneg (by unfold charge; positivity) (inv_nonneg.2 (sq_nonneg _))
    have hK3' : b.Cstar * likelihoodScale b.δ N *
        (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) ≤ 1 := by
      have e : b.Cstar * likelihoodScale b.δ N * charge N / (b.tuning.c₀ * spacingD N)^2 =
          b.Cstar * likelihoodScale b.δ N *
            (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) := by ring
      rw [← e]
      exact hK3
    calc ((blockActive b es u).card : ℝ) * (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹)
        ≤ (b.Cstar * likelihoodScale b.δ N + 1) *
            (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_trans hcardA hbudget) hq0
      _ = b.Cstar * likelihoodScale b.δ N *
            (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) +
            (charge N * ((b.tuning.c₀ * spacingD N)^2)⁻¹) := by ring
      _ ≤ 2 := by linarith [hqN]
  have hfarT : ∀ u ∈ Icc 0 t, ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
        b.tuning.c₀*spacingD N ≤ pairDist (blockPath b u) i j),
        physicalPairForce b.δ b.σ (blockPath b u) i j ≤ Cf + 2 := by
    intro u hu i
    have hfarU : ∀ x : Pos,
        (∑ j ∈ (Finset.univ.filter (fun j => j ∉ blockActive b es u)).filter
          (fun j => b.tuning.c₀*spacingD N ≤ ‖x-(blockPath b u j).1‖),
          charge N*‖coreForce (coreRadius b.δ N) b.σ (x-(blockPath b u j).1)‖) ≤ Cf := by
      intro x
      exact hN4' (Finset.univ.filter (fun j => j ∉ blockActive b es u))
        (fun j => (blockPath b u j).1) (hJ u hu) x
    exact far_row_block_bound b.δ b.σ b.tuning.c₀ Cf ht.1 hN0 hεpos hεN (blockPath b u)
      (blockActive b es u) i hfarU (hactU u hu)
  refine ⟨hocc, fun u hu i hi => ⟨hdisp u hu i hi, hsc⟩, fun u hu i => ?_⟩
  unfold stepSide
  exact le_trans (hfarT u hu i) (by linarith)

end RepulsiveChaos
