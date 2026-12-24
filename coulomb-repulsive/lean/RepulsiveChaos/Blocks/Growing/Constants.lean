module
public import RepulsiveChaos.Blocks.Selection
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Blocks.Endgame.EntryCharge
public import RepulsiveChaos.Blocks.Rescale
public import RepulsiveChaos.Blocks.Growing.Packing
public import RepulsiveChaos.Blocks.Growing.Exponents
public import RepulsiveChaos.Blocks.Truncate

/-! Constant chain of the capped prefix bounds (GB3-3). Upstream of `Blocks/Endgame`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- All the consumer estimates on a capped prefix `(b, es, t)` (constants fixed before `N`).
CORRECTED 2026-12-24: the encounter clause (last conjunct) carries the premise `∀ e ∈ es, e.time ≤ t`;
without it the encounter bumps of later entries (gate `u < e.time`) enter `[0,t]` and `encounter_bump_work_bound`
(at `t = b.len`) does not apply. -/
def PrefixOut (Cext Cwork CM CE : ℝ) (K : ℕ) (ψ : Pos → ℝ) {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : Prop :=
  blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) ∧
  (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
    blockH N ≤ Cext*(∫ u in Icc 0 e.time, ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
      l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i l)) ∧
  (mixedImpulse b es t ≤ blockBudget b*blockH N →
    blockExterior b es t ≤ 2*Cext*blockBudget b*blockH N ∧
    |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤ Cwork*sigBound b.δ N (blockBudget b) ∧
    mixedImpulse b es t ≤ CM*logScale N^K*(blockBudget b:ℝ)*blockH N*mixBracket b.δ N (blockBudget b) ∧
    ((∀ e ∈ es, e.time ≤ t) →
      |blockSigned b es t (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤ CE*sigBound b.δ N (blockBudget b)))

/-- `logScale N ≥ 0` for `N ≥ 2`. -/
theorem gb_logScale_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ logScale N := by
  unfold logScale
  apply Real.log_nonneg
  have : (2:ℝ) ≤ N := by exact_mod_cast hN
  linarith

/-- Monotonicity of the regular occupation bound in its constant. -/
theorem gb_regOcc_mono {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t C C' : ℝ)
    (hL : 0 ≤ logScale N) (hC : C ≤ C') (h : RegularOccupation b es t C) : RegularOccupation b es t C' := by
  intro u hu x
  exact (h u hu x).trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hL 4))

/-- Free ball counts of the inactive labels are bounded by the free ball counts of the omitted labels. -/
theorem gb_active_balls {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (C C' : ℝ)
    (hL : 0 ≤ logScale N) (hCC : C ≤ C') (u : ℝ) (x : Pos)
    (h : ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
      ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3) :
    ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ‖freePosition (blockInitial b) u j - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C'*(logScale N)^3 := by
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right hCC (pow_nonneg hL 3)))
  have hsub : Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ‖freePosition (blockInitial b) u j - x‖ ≤ 10*groupRadius N) ⊆
      Finset.univ.filter (fun i => i ∉ b.omitted ∧
      ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨fun hom => hj.1 ((omitted_subset_active b es u).2 ((omitted_subset_active b es u).1 hom)), hj.2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- The mixed impulse is nonnegative. -/
theorem gb_mixed_nonneg {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    0 ≤ mixedImpulse b es t := by
  unfold mixedImpulse
  exact setIntegral_nonneg measurableSet_Icc fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ _ _

/-- **Constant chain (GB3-3).** Order: `Cstar := m₀+2`; `Cg` from `regular_block_geometry`; `C₀, Cv` from `velocity_entry_charge_assembly`
(constant `max Cfar Cg`); `Ccp` from `continued_packing` (depends on `C₀, Cstar`); `Co := max Cfar (max Cg Ccp)`; `Crc` from `regular_crossing (Co)`;
`Cext := max Crc Cv`; `Cwork` from `block_absolute_and_score (2 Cext, Co)`; `CM, K₂` from `mixed_impulse_bound`; `CE` from the hypothesis `hEB`
(`encounter_bump_work_bound`); `N₀` last. -/
theorem capped_constants (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar)
    (hEB : ∀ Cs Cext Cocc : ℝ, 0 < Cs → 0 ≤ Cext → 0 ≤ Cocc → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cs → RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → (∀ e ∈ es, e.time ≤ b.len) → (blockActive b es b.len).card ≤ blockBudget b →
      blockExterior b es b.len ≤ Cext*blockBudget b*blockH N → RegularOccupation b es b.len Cocc →
      |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤
        C*(N:ℝ)^(δ/4)*(((blockBudget b:ℝ))^(3/2:ℝ)*bumpW δ N*scatterS δ N+((blockBudget b:ℝ))^2*(scatterS δ N)^2)) :
    ∃ C₀ Cstar Cext Cwork CM CE : ℝ, ∃ K : ℕ, 0 < C₀ ∧ (m₀:ℝ)+2 ≤ Cstar ∧ 0 < Cext ∧ 0 < Cwork ∧ 0 < CM ∧ 0 < CE ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t := by
  obtain ⟨Cg, hCg, hgN⟩ := regular_block_geometry δ σ Cfar tuning ht hδ hδ' hσ hσ' hCfar
  obtain ⟨Cs, hCs_eq⟩ : ∃ c : ℝ, c = (m₀:ℝ)+2 := ⟨_, rfl⟩
  have hCs : 0 < Cs := by rw [hCs_eq]; positivity
  have hF : 0 < max Cfar Cg := lt_max_of_lt_left hCfar
  obtain ⟨C₀, Cv, hC₀, hCv, N_v, hvN⟩ :=
    velocity_entry_charge_assembly δ σ T pad Cdata cdata Cs (max Cfar Cg) m₀ hm₀ tuning ht hδ hδ' hσ hσ' hCs hF
  obtain ⟨Ccp, hCcp, N_cp, hcpN⟩ :=
    continued_packing δ σ T pad Cdata cdata Cfar C₀ Cs m₀ tuning hδ hδ' hσ hσ' hCfar hC₀ hCs
  obtain ⟨Co, hCo_def⟩ : ∃ c : ℝ, c = max Cfar (max Cg Ccp) := ⟨_, rfl⟩
  have hCo : 0 < Co := by rw [hCo_def]; exact lt_max_of_lt_left hCfar
  have hCo_F : Cfar ≤ Co := by rw [hCo_def]; exact le_max_left _ _
  have hCo_g : Cg ≤ Co := by rw [hCo_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCo_cp : Ccp ≤ Co := by rw [hCo_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Crc, hCrc, K₁, hrcN⟩ := regular_crossing δ σ T pad Cdata cdata Co tuning ht hδ hδ' hσ hσ' hCo
  obtain ⟨Cext, hCext_def⟩ : ∃ c : ℝ, c = max Crc Cv := ⟨_, rfl⟩
  have hCext : 0 < Cext := by rw [hCext_def]; exact lt_max_of_lt_left hCrc
  have hCext_rc : Crc ≤ Cext := by rw [hCext_def]; exact le_max_left _ _
  have hCext_v : Cv ≤ Cext := by rw [hCext_def]; exact le_max_right _ _
  obtain ⟨Cwork, hCwork, N_bas, hbasN⟩ :=
    block_absolute_and_score δ σ T pad Cdata cdata Cs (2*Cext) Co hδ hδ' hσ hσ' hCs (by linarith) hCo.le
  obtain ⟨CM, hCM, K₂, N_mib, hmibN⟩ :=
    mixed_impulse_bound δ σ Cs C₀ Co (2*Cext) Cwork χ hχ hδ hδ' hσ hσ' hCs hC₀ hCo (by linarith) hCwork
  obtain ⟨CE, hCE, N_eb, hebN⟩ := hEB Cs (2*Cext) Co hCs (by linarith) hCo.le
  obtain ⟨N_g, hgN'⟩ := hgN C₀ Cs hC₀ hCs
  obtain ⟨N_r, hrN⟩ := hrcN C₀ Cs hC₀ hCs
  refine ⟨C₀, Cs, Cext, Cwork, CM, CE, K₂, hC₀, le_of_eq hCs_eq.symm, hCext, hCwork, hCM, hCE, ?_⟩
  refine ⟨N_g + N_r + N_v + N_cp + N_bas + N_mib + N_eb + 2, ?_⟩
  intro N hN hN2 b es hP t ht_mem hcap
  have hP' := hP
  obtain ⟨⟨hbδ, hbσ, hbtun, hbC₀, hbCs, hbm⟩, hdata, hgood, ⟨ht0, htT, hlen0, hlenH⟩, hpoly, htrace,
    hinit, hgroups, hballs⟩ := hP
  subst hbδ hbσ hbC₀ hbCs hbm hbtun
  have hNg : N_g ≤ N := by omega
  have hNr : N_r ≤ N := by omega
  have hNv : N_v ≤ N := by omega
  have hNcp : N_cp ≤ N := by omega
  have hNbas : N_bas ≤ N := by omega
  have hNmib : N_mib ≤ N := by omega
  have hNeb : N_eb ≤ N := by omega
  have hL : 0 ≤ logScale N := gb_logScale_nonneg hN2
  have hH : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hkH : 0 ≤ (blockBudget b:ℝ)*blockH N := mul_nonneg (Nat.cast_nonneg _) hH
  have hY := gb_mixed_nonneg b es t
  have hcapt : (blockActive b es t).card ≤ blockBudget b := hcap t ⟨ht_mem.1, le_rfl⟩
  have htH : t ≤ blockH N := ht_mem.2.trans hlenH
  -- geometry at `Cg`, then at `Co`
  obtain ⟨hRO, -, hfar⟩ := hgN' N hNg hN2 b rfl rfl rfl rfl rfl hgood hlen0 hlenH
    (fun u hu x => hballs u ⟨hu.1, hu.2.trans hlenH⟩ x) es htrace t ht_mem hcapt
  have hROo : RegularOccupation b es t Co := gb_regOcc_mono b es t Cg Co hL hCo_g hRO
  have hfarO : ∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide b.tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce b.δ b.σ (blockPath b u) i j ≤ Co :=
    fun u hu i => (hfar u hu i).trans hCo_g
  have hballsCo : ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Co*(logScale N)^3 :=
    fun u hu x => gb_active_balls b es Cfar Co hL hCo_F u x
      (hballs u ⟨hu.1, hu.2.trans htH⟩ x)
  -- velocity charge with constant `max Cfar Cg`
  have hballsF : ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ max Cfar Cg*(logScale N)^3 :=
    fun u hu x => gb_active_balls b es Cfar (max Cfar Cg) hL (le_max_left _ _) u x
      (hballs u ⟨hu.1, hu.2.trans htH⟩ x)
  have hfarF : ∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide b.tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce b.δ b.σ (blockPath b u) i j ≤ max Cfar Cg :=
    fun u hu i => (hfar u hu i).trans (le_max_right _ _)
  -- continued packing
  have hballsCP : ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
      ‖x - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Co*(logScale N)^3 :=
    fun u hu x => (hcpN N hNcp hN2 b es hP' t ht_mem u hu x).trans
      (mul_le_mul_of_nonneg_right hCo_cp (pow_nonneg hL 3))
  -- (a) exterior bound
  have hA : blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) := by
    obtain ⟨-, hext⟩ := hrN N hNr hN2 b rfl rfl rfl rfl rfl hdata hgood ht0 htT hlen0 hlenH es htrace t ht_mem
      hROo hcapt hballsCo hfarO
    exact hext.trans (mul_le_mul_of_nonneg_right hCext_rc (add_nonneg hkH hY))
  refine ⟨hA, ?_, ?_⟩
  · -- (b) velocity charge
    intro e he hle j hj
    have hv := hvN N hNv hN2 b rfl rfl rfl rfl rfl rfl hdata hgood ht0 htT hlen0 hlenH es htrace t ht_mem
      hcapt hballsF hfarF hgroups e he hle j hj
    exact hv.trans (mul_le_mul_of_nonneg_right hCext_v (setIntegral_nonneg measurableSet_Icc fun u _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => physicalPairForce_nonneg _ _ _ _ _))
  · intro hmix
    have hc1 : blockExterior b es t ≤ 2*Cext*blockBudget b*blockH N := by
      have h2 : Cext*(blockBudget b*blockH N+mixedImpulse b es t) ≤
          Cext*(blockBudget b*blockH N+blockBudget b*blockH N) :=
        mul_le_mul_of_nonneg_left (by linarith) hCext.le
      calc blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) := hA
        _ ≤ Cext*(blockBudget b*blockH N+blockBudget b*blockH N) := h2
        _ = 2*Cext*blockBudget b*blockH N := by ring
    obtain ⟨hI, hS⟩ := hbasN N hNbas hN2 b rfl rfl rfl hdata hgood ht0 htT hlen0 hlenH hpoly es htrace t ht_mem
      hcapt hc1 hROo
    refine ⟨hc1, ?_, ?_, ?_⟩
    · exact hS.trans (le_of_eq (by unfold sigBound; ring))
    · have hI' := hmibN N hNmib hN2 b rfl rfl rfl rfl hgood hlen0 hlenH es htrace t ht_mem hcapt hmix hROo
        hballsCP hc1 hI
      unfold mixBracket
      exact hI'
    · intro hall
      have hcut : EntryTraceValid (b.cut t) es := by
        have hcont : ∀ j, Continuous fun u => (blockPath b u j).2 := fun j =>
          continuous_snd.comp ((continuous_apply j).comp (blockPath_regular b hgood).1)
        have := EntryTraceValid.cut htrace (mul_nonneg hC₀.le hH) es.length ht_mem hcont
          (fun e he => hall e (by simpa using he)) (fun e he => by simp at he)
        rw [List.take_length] at this
        exact this
      have hres := hebN N hNeb hN2 (b.cut t) rfl rfl rfl hdata hgood ht0
        (by show b.t₀ + t ≤ T; linarith [ht_mem.2]) ht_mem.1 htH (fun u hu i => hpoly u ⟨hu.1, hu.2.trans ht_mem.2⟩ i)
        es hcut hall hcapt hc1 hROo
      rw [show blockBudget (b.cut t) = blockBudget b from rfl] at hres
      exact hres.trans (le_of_eq (by unfold sigBound; ring))

end RepulsiveChaos.BlockTestSplit
