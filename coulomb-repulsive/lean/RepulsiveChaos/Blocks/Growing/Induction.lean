module
public import RepulsiveChaos.Blocks.Growing.Constants
public import RepulsiveChaos.Blocks.MixedJumps
public import RepulsiveChaos.Blocks.Growing.Cut
public import RepulsiveChaos.Blocks.Growing.Pure
public import RepulsiveChaos.Blocks.EntryCount

/-! Induction steps of the capped prefix bounds (GB3-8 … GB3-13). Upstream of `Blocks/Endgame`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- (GB3-8) Continuity of the mixed impulse in the length: `u ↦ mixedImpulse b es u` is continuous on `[0, len]` and vanishes at `0`.
The integrand is measurable (`measurable_filter_sum`, `physicalPairForce_measurable`, `blockActive_indicator_measurable`) and bounded by `N · N · charge · core⁻²`
(`physicalPairForce_le`, `sum_le_N_mul`), so it is integrable on `[0, len]`; then `intervalIntegral.continuousOn_primitive_interval`. -/
theorem mixedImpulse_continuousOn {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hlen : 0 ≤ b.len) : ContinuousOn (fun u => mixedImpulse b es u) (Icc 0 b.len) ∧ mixedImpulse b es 0 = 0 := by
  have hε : 0 < coreRadius b.δ N := by
    unfold coreRadius
    have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  set P : ℝ := charge N * (coreRadius b.δ N)^(-2:ℝ) with hP
  have hP0 : 0 ≤ P := by
    rw [hP]
    have : 0 ≤ charge N := by
      unfold charge
      exact inv_nonneg.2 (Nat.cast_nonneg N)
    exact mul_nonneg this (Real.rpow_nonneg hε.le _)
  -- inner sums
  set Hf : Fin N → ℝ → ℝ := fun i u => ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
    pairDist (blockPath b u) i j ≤ groupRadius N), physicalPairForce b.δ b.σ (blockPath b u) i j with hHf
  have hHf_meas : ∀ i : Fin N, Measurable (Hf i) := by
    intro i
    exact measurable_filter_sum (fun u j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)
      (fun j => ((measurableSet_mem_blockActive b es j).compl).inter
        (measurableSet_le (measurable_pairDist b hN hσ hσ' i j) measurable_const))
      (fun j u => physicalPairForce b.δ b.σ (blockPath b u) i j)
      (fun j => physicalPairForce_measurable b hN hσ hσ' i j)
  have hHf_nonneg : ∀ i u, 0 ≤ Hf i u := fun i u =>
    Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ _ _
  have hHf_le : ∀ i u, Hf i u ≤ N*P := fun i u =>
    sum_le_N_mul _ (fun j => physicalPairForce b.δ b.σ (blockPath b u) i j) P
      (fun j => (physicalPairForce_le b.δ b.σ hε hσ hσ' (blockPath b u) i j).2) hP0
  set g : ℝ → ℝ := fun u => ∑ i ∈ blockActive b es u, Hf i u with hg
  have hg_meas : Measurable g := by
    have e : g = fun u => ∑ i, if i ∈ blockActive b es u then Hf i u else 0 := by
      funext u
      exact sum_mem_eq (blockActive b es u) (fun i => Hf i u)
    rw [e]
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite (measurableSet_mem_blockActive b es i)
      (hHf_meas i) measurable_const)
  have hg0 : ∀ u, 0 ≤ g u := fun u => Finset.sum_nonneg fun i _ => hHf_nonneg i u
  have hgM : ∀ u, g u ≤ (N:ℝ)*((N:ℝ)*P) := fun u =>
    sum_le_N_mul _ (fun i => Hf i u) ((N:ℝ)*P) (fun i => hHf_le i u) (mul_nonneg (Nat.cast_nonneg N) hP0)
  have hint : IntegrableOn g (Icc 0 b.len) := integrableOn_of_meas_bdd hg_meas hg0 hgM b.len
  have hcont : ContinuousOn (fun u => ∫ t in (0:ℝ)..u, g t) (Icc 0 b.len) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := b.len) (f := g)
      (by rw [Set.uIcc_of_le hlen]; exact hint)
    rw [Set.uIcc_of_le hlen] at h
    exact h
  refine ⟨?_, ?_⟩
  · refine hcont.congr fun u hu => ?_
    show mixedImpulse b es u = ∫ t in (0:ℝ)..u, g t
    unfold mixedImpulse
    rw [intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  · unfold mixedImpulse
    simp

/-- (GB3-9) Truncation facts at the entry times: for `l < es.length` and `t = es[l].time`: `t ∈ [0,len]`, the take-prefix is a valid trace of `b.cut t`, its active sets are inside `activePrefix`,
and at `t` they equal `activePrefix`. -/
theorem cut_facts {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (hC : 0 ≤ b.C₀ * blockH N)
    (hg : b.initial ∈ goodInitial b.δ b.σ) (l : ℕ) (hl : l < es.length) :
    es[l].time ∈ Icc 0 b.len ∧ EntryTraceValid (b.cut es[l].time) (es.take l) ∧
    (∀ u, blockActive (b.cut es[l].time) (es.take l) u ⊆ activePrefix b (es.take l)) ∧
    blockActive (b.cut es[l].time) (es.take l) es[l].time = activePrefix b (es.take l) := by
  have hmem : es[l].time ∈ Icc 0 b.len := (hes.1 l hl).1
  have hcont : ∀ j, Continuous fun u => (blockPath b u j).2 := fun j =>
    continuous_snd.comp ((continuous_apply j).comp (blockPath_regular b hg).1)
  have h1 : ∀ e ∈ es.take l, e.time ≤ es[l].time := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.getElem_take]
    have hjl : j < l := by rw [List.length_take] at hj; omega
    exact gb_time_mono hes j l (by omega) hl hjl.le
  have h2 : ∀ e ∈ es.drop l, es[l].time ≤ e.time := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.getElem_drop]
    have hlj : l + j < es.length := by rw [List.length_drop] at hj; omega
    exact gb_time_mono hes l (l+j) hl hlj (by omega)
  refine ⟨hmem, EntryTraceValid.cut hes hC l hmem hcont h1 h2, ?_, ?_⟩
  · intro u
    show blockActive b (es.take l) u ⊆ activePrefix b (es.take l)
    unfold blockActive
    exact activePrefix_filter_subset b _ _
  · exact blockActive_take_end b es l _ h1

/-- (GB3-10) `PrefixCtx` passes to the truncated block `b.cut t` (`t ∈ [0,len]`) with any valid trace of it. -/
theorem prefixCtx_cut {N : ℕ} (δ σ T pad Cdata cdata Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (b : PhysicalBlock N)
    (es es' : List (GroupEntry N))
    (h : PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es) (t : ℝ) (ht : t ∈ Icc 0 b.len)
    (hes' : EntryTraceValid (b.cut t) es') :
    PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning (b.cut t) es' := by
  obtain ⟨hf, hdata, hgood, ⟨ht0, htT, hlen0, hlenH⟩, hpoly, -, hinit, hgr, hballs⟩ := h
  refine ⟨hf, hdata, hgood, ⟨ht0, ?_, ht.1, ?_⟩, ?_, hes', hinit, hgr, hballs⟩
  · show b.t₀ + t ≤ T
    linarith [ht.2]
  · show t ≤ blockH N
    exact ht.2.trans hlenH
  · intro u hu i
    exact hpoly u ⟨hu.1, hu.2.trans ht.2⟩ i

/-- (GB3-11) The mixed impulse on a capped prefix is small on all of `[0,t]`: from `hout` (the consumer estimates) and `hmix` (GB3-4), by
`real_bootstrap` with `M = k H`, `θ = N^{-γ}`. -/
theorem mixed_small_on_prefix (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1) (hCs : 0 < Cstar) (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) →
      ∀ u ∈ Icc 0 t, mixedImpulse b es u ≤ (N:ℝ)^(-γ)*blockBudget b*blockH N := by
  intro N hN hN2 b es hP t ht hcap
  have hPc := hP
  obtain ⟨⟨hbδ, hbσ, hbtun, hbC₀, hbCs, hbm⟩, -, -, ⟨ht0, htT, hlen0, hlenH⟩, -, -, -, -, -⟩ := hP
  subst hbδ hbσ hbC₀ hbCs hbm hbtun
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hH : 0 < blockH N := Real.sqrt_pos.2 (by unfold spacingD; exact Real.rpow_pos_of_pos hNpos _)
  have hp : 0 < likelihoodScale b.δ N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hNpos _
  have hk0 : (0:ℝ) < (blockBudget b : ℝ) := by
    have : 0 < blockBudget b := by
      unfold blockBudget
      exact Nat.ceil_pos.2 (mul_pos hCs hp)
    exact_mod_cast this
  have hθ0 : 0 ≤ (N:ℝ)^(-γ) := Real.rpow_nonneg hNpos.le _
  have hθ1 : (N:ℝ)^(-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1r (by linarith)
  have hlen : 0 ≤ b.len := hlen0
  have hcont : ContinuousOn (fun u => mixedImpulse b es u) (Icc 0 t) :=
    (mixedImpulse_continuousOn b es hN1 hσ hσ' hlen).1.mono (Icc_subset_Icc le_rfl ht.2)
  have hMpos : 0 < (blockBudget b:ℝ) * blockH N := mul_pos hk0 hH
  have h0 : mixedImpulse b es 0 ≤ (N:ℝ)^(-γ) * ((blockBudget b:ℝ) * blockH N) := by
    rw [(mixedImpulse_continuousOn b es hN1 hσ hσ' hlen).2]
    exact mul_nonneg hθ0 hMpos.le
  have hstep : ∀ u ∈ Icc 0 t, mixedImpulse b es u ≤ (blockBudget b:ℝ) * blockH N →
      mixedImpulse b es u ≤ (N:ℝ)^(-γ) * ((blockBudget b:ℝ) * blockH N) := by
    intro u hu hle
    have hout_u := hout N hN hN2 b es hPc u ⟨hu.1, hu.2.trans ht.2⟩
      (fun v hv => hcap v ⟨hv.1, hv.2.trans hu.2⟩)
    obtain ⟨-, -, hbr⟩ := hout_u
    obtain ⟨-, -, hmixu, -⟩ := hbr hle
    have hkl : b.Cstar * likelihoodScale b.δ N ≤ (blockBudget b:ℝ) := Nat.le_ceil _
    have hku : (blockBudget b:ℝ) ≤ b.Cstar * likelihoodScale b.δ N + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hCs.le hp.le)).le
    have hmixN := hmix N hN ((blockBudget b:ℝ)) hkl hku
    have e : CM*logScale N^K*(blockBudget b:ℝ)*blockH N*mixBracket b.δ N (blockBudget b) =
        (CM*logScale N^K*mixBracket b.δ N (blockBudget b)) * ((blockBudget b:ℝ) * blockH N) := by ring
    rw [e] at hmixu
    calc mixedImpulse b es u ≤ (CM*logScale N^K*mixBracket b.δ N (blockBudget b)) * ((blockBudget b:ℝ) * blockH N) := hmixu
      _ ≤ (N:ℝ)^(-γ) * ((blockBudget b:ℝ) * blockH N) := mul_le_mul_of_nonneg_right hmixN hMpos.le
  have hall := real_bootstrap (fun u => mixedImpulse b es u) t ((blockBudget b:ℝ) * blockH N) ((N:ℝ)^(-γ))
    hcont hMpos hθ1 h0 hstep
  intro u hu
  have := hall u hu
  simpa only [mul_assoc] using this


/-- Entries before index `l` have times `≤ es[l].time` (sorted trace). -/
theorem gb_take_time_le {N : ℕ} {b : PhysicalBlock N} {es : List (GroupEntry N)} (hes : EntryTraceValid b es) (l : ℕ)
    (hl : l < es.length) : ∀ e ∈ es.take l, e.time ≤ es[l].time := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  have hjl : j < l := by rw [List.length_take] at hj; omega
  exact gb_time_mono hes j l (by omega) hl hjl.le

/-- (GB3-12) Part (i) of the cap induction: for `N ≥ N₁`, a block with `PrefixCtx` and `l < es.length` with
`card (activePrefix (es.take l)) ≤ blockBudget b`, the card plus `m₀` is still `≤ blockBudget b`. -/
theorem step_part_i (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hC₀ : 0 < C₀) (hCs : (m₀:ℝ)+2 ≤ Cstar) (hext : 0 < Cext) (hCE : 0 < CE)
    (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es →
      ∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
        (activePrefix b (es.take l)).card + m₀ ≤ blockBudget b := by
  have hCs0 : 0 < Cstar := by
    have : (0:ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith
  obtain ⟨CBE, hCBE, N_be, hbe⟩ := block_entry_count δ σ Cstar C₀ Cext ψ hψ hδ hδ' hσ hσ' hCs0 hC₀ hext
  obtain ⟨N_exp, hexp⟩ := exponent_entries δ hδ hδ' Cstar CBE Cext CE m₀ γ hγ hCs0 hCBE hext hCE
  refine ⟨N₀ + N_be + N_exp + 2, ?_⟩
  intro N hN hN2 b es hP l hl hcard
  have hNb : N₀ ≤ N := by omega
  have hNbe : N_be ≤ N := by omega
  have hNexp : N_exp ≤ N := by omega
  have hP0 := hP
  obtain ⟨⟨hbδ, hbσ, hbtun, hbC₀, hbCs, hbm⟩, hdata, hgood, ⟨ht0, htT, hlen0, hlenH⟩, hpoly, htrace,
    hinit, hgroups, hballs⟩ := hP
  subst hbδ hbσ hbC₀ hbCs hbm hbtun
  have hσ1 : b.σ < 1 := by linarith
  have hC0 : 0 ≤ b.C₀ * blockH N := mul_nonneg hC₀.le (Real.sqrt_nonneg _)
  obtain ⟨htmem, hvt, hcapsub, hact⟩ := cut_facts b es htrace hC0 hgood l hl
  set t := es[l].time with htdef
  have hP' := prefixCtx_cut _ _ _ _ _ _ _ _ _ _ _ b es (es.take l) hP0 t htmem hvt
  have ht_nn : 0 ≤ t := htmem.1
  have ht_le : t ≤ (b.cut t).len := le_rfl
  have hcapt : ∀ u ∈ Icc 0 t, (blockActive (b.cut t) (es.take l) u).card ≤ blockBudget (b.cut t) :=
    fun u _ => (Finset.card_le_card (hcapsub u)).trans hcard
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hθ1 : (N:ℝ)^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hθ0 : 0 ≤ (N:ℝ)^(-γ) := Real.rpow_nonneg (by linarith) _
  have hkH : 0 ≤ (blockBudget b : ℝ) * blockH N := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hmixed := mixed_small_on_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ hσ1 hCs0 hγ N₀ hout hmix
    N hNb hN2 (b.cut t) (es.take l) hP' t ⟨ht_nn, ht_le⟩ hcapt t ⟨ht_nn, le_rfl⟩
  have hYb : mixedImpulse (b.cut t) (es.take l) t ≤ (blockBudget b:ℝ)*blockH N := by
    have h1 : mixedImpulse (b.cut t) (es.take l) t ≤ (N:ℝ)^(-γ)*((blockBudget b:ℝ)*blockH N) := by
      have := hmixed
      rw [mul_assoc] at this
      exact this
    calc mixedImpulse (b.cut t) (es.take l) t ≤ (N:ℝ)^(-γ)*((blockBudget b:ℝ)*blockH N) := h1
      _ ≤ 1*((blockBudget b:ℝ)*blockH N) := mul_le_mul_of_nonneg_right hθ1 hkH
      _ = (blockBudget b:ℝ)*blockH N := one_mul _
  obtain ⟨hA, hV, hR⟩ := hout N hNb hN2 (b.cut t) (es.take l) hP' t ⟨ht_nn, ht_le⟩ hcapt
  obtain ⟨hExt, -, -, hEnc⟩ := hR hYb
  have hcard_be := hbe N hNbe hN2 (b.cut t) rfl rfl rfl rfl hgood ht_nn (htmem.2.trans hlenH) (es.take l) hvt hinit hgroups
    t ⟨ht_nn, le_rfl⟩ (hcapt t ⟨ht_nn, le_rfl⟩) hA hV
  have hkl : b.Cstar * likelihoodScale b.δ N ≤ (blockBudget b:ℝ) := Nat.le_ceil _
  have hku : (blockBudget b:ℝ) ≤ b.Cstar * likelihoodScale b.δ N + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hCs0.le (by unfold likelihoodScale; exact Real.rpow_nonneg (by linarith) _))).le
  have hexpv := hexp N hNexp (blockBudget b:ℝ) (mixedImpulse (b.cut t) (es.take l) t)
    (blockSigned (b.cut t) (es.take l) t (fun u z => gradient (fun v => encounterBump ψ (b.cut t) (es.take l) u (z.1,v)) z.2))
    (blockExterior (b.cut t) (es.take l) t) hkl hku hmixed (hEnc (gb_take_time_le htrace l hl)) hExt
  have hPpos : 0 ≤ likelihoodScale b.δ N := by
    unfold likelihoodScale; exact Real.rpow_nonneg (by linarith) _
  have hcP : ((b.m₀:ℝ)+2)*likelihoodScale b.δ N ≤ b.Cstar*likelihoodScale b.δ N :=
    mul_le_mul_of_nonneg_right hCs hPpos
  rw [← hact]
  have hfin : ((blockActive (b.cut t) (es.take l) t).card : ℝ) + (b.m₀:ℝ) ≤ (blockBudget b:ℝ) := by
    have h := hcard_be
    rw [show (b.cut t).m₀ = b.m₀ from rfl] at h
    push_cast at h
    linarith
  exact_mod_cast hfin

/-- (GB3-13) Part (ii) of `capped_bounds` (final bounds): for `N ≥ N₁`, a block with `PrefixCtx` and the cap on all of `[0,len]`,
`mixedImpulse b es t + |signed score| ≤ C p H N^{-γ'}` for all `t ∈ [0,len]`, with `γ' = min γ γ₂` (`γ₂` from `exponent_signed`). -/
theorem final_part_ii (δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (ψ : Pos → ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCs : 0 < Cstar) (hCw : 0 < Cwork) (hγ : 0 < γ) (N₀ : ℕ)
    (hout : ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t)
    (hmix : ∀ N : ℕ, N₀ ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ)) :
    ∃ C γ' : ℝ, 0 < C ∧ 0 < γ' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es →
      (∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
      ∀ t ∈ Icc 0 b.len, mixedImpulse b es t+|blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ') := by
  obtain ⟨γ₂, hγ₂, N_s, hs⟩ := exponent_signed δ hδ hδ' Cstar Cwork hCs hCw
  refine ⟨Cstar + 3, min γ γ₂, by linarith, lt_min hγ hγ₂, N₀ + N_s + 2, ?_⟩
  intro N hN hN2 b es hP hcap t ht
  have hNN₀ : N₀ ≤ N := by omega
  have hNs : N_s ≤ N := by omega
  have hPc := hP
  obtain ⟨⟨hbδ, hbσ, hbtun, hbC₀, hbCs, hbm⟩, hdata, hgood, ⟨ht0, htT, hlen0, hlenH⟩, hpoly, htrace,
    hinit, hgroups, hballs⟩ := hP
  subst hbδ hbσ hbC₀ hbCs hbm hbtun
  have hσ1 : b.σ < 1 := by linarith
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN1' : (1:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hH : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hp1 : 1 ≤ likelihoodScale b.δ N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hN1 (by linarith)
  have hp0 : 0 ≤ likelihoodScale b.δ N := by linarith
  have hkl : b.Cstar * likelihoodScale b.δ N ≤ (blockBudget b:ℝ) := Nat.le_ceil _
  have hku : (blockBudget b:ℝ) ≤ b.Cstar * likelihoodScale b.δ N + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hCs.le hp0)).le
  have hk0 : 0 ≤ (blockBudget b:ℝ) := Nat.cast_nonneg _
  have hkH : 0 ≤ (blockBudget b:ℝ) * blockH N := mul_nonneg hk0 hH
  have hcapT : ∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b :=
    fun u hu => hcap u ⟨hu.1, hu.2.trans ht.2⟩
  have hθ1 : (N:ℝ)^(-min γ γ₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
    have := lt_min hγ hγ₂; linarith)
  have hθ_le : (N:ℝ)^(-γ) ≤ (N:ℝ)^(-min γ γ₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_left _ _))
  have hpow₂ : (N:ℝ)^(-γ₂) ≥ 0 := Real.rpow_nonneg hNpos.le _
  have hpow₂' : (N:ℝ)^(-γ₂) ≤ (N:ℝ)^(-min γ γ₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_right _ _))
  have hmixed := mixed_small_on_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσ hσ1 hCs hγ N₀ hout hmix
    N hNN₀ hN2 b es hPc t ht hcapT t ⟨ht.1, le_rfl⟩
  have hθg : (N:ℝ)^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hYb : mixedImpulse b es t ≤ (blockBudget b:ℝ)*blockH N :=
    hmixed.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hk0 hθg) hH)
  obtain ⟨-, -, hR⟩ := hout N hNN₀ hN2 b es hPc t ht hcapT
  obtain ⟨-, hScore, -, -⟩ := hR hYb
  have hsk := hs N hNs (blockBudget b:ℝ) hkl hku
  have hscore := hScore.trans hsk
  have hmixfin0 : mixedImpulse b es t ≤ (N:ℝ)^(-min γ γ₂)*(blockBudget b:ℝ)*blockH N :=
    hmixed.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_le hk0) hH)
  have h2p : ((b.Cstar:ℝ)+2)*likelihoodScale b.δ N = b.Cstar*likelihoodScale b.δ N + 2*likelihoodScale b.δ N := by ring
  have hkP : (blockBudget b:ℝ) ≤ ((b.Cstar:ℝ)+2)*likelihoodScale b.δ N := by linarith
  have hmixfin : (N:ℝ)^(-min γ γ₂)*(blockBudget b:ℝ)*blockH N
      ≤ (N:ℝ)^(-min γ γ₂)*(((b.Cstar:ℝ)+2)*likelihoodScale b.δ N)*blockH N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkP (Real.rpow_nonneg hNpos.le _)) hH
  have hpowfin : likelihoodScale b.δ N*blockH N*(N:ℝ)^(-γ₂) ≤ likelihoodScale b.δ N*blockH N*(N:ℝ)^(-min γ γ₂) :=
    mul_le_mul_of_nonneg_left hpow₂' (mul_nonneg hp0 hH)
  have hid : ((b.Cstar:ℝ)+3)*likelihoodScale b.δ N*blockH N*(N:ℝ)^(-min γ γ₂)
      = (N:ℝ)^(-min γ γ₂)*(((b.Cstar:ℝ)+2)*likelihoodScale b.δ N)*blockH N
        + likelihoodScale b.δ N*blockH N*(N:ℝ)^(-min γ γ₂) := by ring
  linarith [hid, hmixfin0, hmixfin, hscore, hpowfin]

/-- (GB3) `capped_bounds`.  Extra hypotheses (flagged to main): `hEB` is the EB2 encounter bound of `capped_constants`, quantified over the bump `ψ`
(`ψ` is produced inside by `entryBump_exists`); `hPB` is the polynomial bound GB4 (`block_polynomial_bound`) for the fixed `δ, σ`, which has no library version yet. -/
theorem capped_bounds (δ σ T pad Cdata cdata B : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) (Cfar : ℝ) (hCfar : 0 < Cfar)
    (hEB : ∀ ψ : Pos → ℝ, EntryBump ψ → ∀ Cs Cext Cocc : ℝ, 0 < Cs → 0 ≤ Cext → 0 ≤ Cocc → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.Cstar = Cs → RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → (∀ e ∈ es, e.time ≤ b.len) → (blockActive b es b.len).card ≤ blockBudget b →
      blockExterior b es b.len ≤ Cext*blockBudget b*blockH N → RegularOccupation b es b.len Cocc →
      |blockSigned b es b.len (fun u z => gradient (fun v => encounterBump ψ b es u (z.1,v)) z.2)| ≤
        C*(N:ℝ)^(δ/4)*(((blockBudget b:ℝ))^(3/2:ℝ)*bumpW δ N*scatterS δ N+((blockBudget b:ℝ))^2*(scatterS δ N)^2))
    (hPB : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      ∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) :
    ∃ C γ C₀ Cstar : ℝ, 0 < C ∧ 0 < γ ∧ 0 < C₀ ∧ (m₀:ℝ)+2 ≤ Cstar ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.f = f → b.tuning = tuning → b.C₀ = C₀ → b.Cstar = Cstar → b.m₀ = m₀ →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
      ((initialBlockSet b).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀) →
      (∀ i, ‖(blockInitial b i).1‖+‖(blockInitial b i).2‖ ≤ N) →
      (∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
         ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
      ∀ es, EntryTraceValid b es →
        (∀ l, l < es.length → (activePrefix b (es.take l)).card ≤ blockBudget b →
          (activePrefix b (es.take l)).card+m₀ ≤ blockBudget b) ∧
        ((∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b) →
          ∀ t ∈ Icc 0 b.len, mixedImpulse b es t+|blockSigned b es t (fun u => score f (b.t₀+u))| ≤
            C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) := by
  obtain ⟨ψ, hψ⟩ := entryBump_exists
  obtain ⟨C₀, Cstar, Cext, Cwork, CM, CE, K, hC₀, hCs, hext, hCw, hCM, hCE, N_c, hout_c⟩ :=
    capped_constants δ σ T pad Cdata cdata χ hχ tuning ht ψ hψ hδ hδ' hσ hσ' m₀ hm₀ Cfar hCfar (hEB ψ hψ)
  have hCs0 : 0 < Cstar := by
    have : (0:ℝ) ≤ m₀ := Nat.cast_nonneg m₀
    linarith
  obtain ⟨γ, hγ, N_m, hmix_all⟩ := exponent_mixed δ hδ hδ' Cstar CM hCs0 hCM K
  obtain ⟨N_pb, hpb⟩ := hPB
  have hout' : ∀ N : ℕ, N_c + N_m ≤ N → 2 ≤ N → ∀ (b : PhysicalBlock N) (es : List (GroupEntry N)),
      PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es → ∀ t ∈ Icc 0 b.len,
      (∀ u ∈ Icc 0 t, (blockActive b es u).card ≤ blockBudget b) → PrefixOut Cext Cwork CM CE K ψ b es t :=
    fun N hN hN2 => hout_c N (by omega) hN2
  have hmix' : ∀ N : ℕ, N_c + N_m ≤ N → ∀ k : ℝ, Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N + 1 →
      CM*logScale N^K*mixBracket δ N k ≤ (N:ℝ)^(-γ) :=
    fun N hN k h1 h2 => hmix_all N (by omega) k h1 h2
  obtain ⟨N₁, hstep⟩ := step_part_i δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ K m₀ tuning ψ hψ
    hδ hδ' hσ hσ' hC₀ hCs hext hCE hγ (N_c + N_m) hout' hmix'
  obtain ⟨C, γ', hC, hγ', N₂, hfin⟩ := final_part_ii δ σ T pad Cdata cdata Cfar C₀ Cstar Cext Cwork CM CE γ K m₀ tuning ψ
    hδ hδ' hσ hσ' hCs0 hCw hγ (N_c + N_m) hout' hmix'
  refine ⟨C, γ', C₀, Cstar, hC, hγ', hC₀, hCs, N₁ + N₂ + N_pb + N_c + N_m + 2, ?_⟩
  intro f hdata N hN hN2 b hδb hσb hfb htunb hC₀b hCsb hm₀b hgood ht0 htT hlen0 hlenH hinitcard hgroups hinitpos hballs es htrace
  have hPC : PrefixCtx δ σ T pad Cdata cdata Cfar C₀ Cstar m₀ tuning b es :=
    ⟨⟨hδb, hσb, htunb, hC₀b, hCsb, hm₀b⟩, by rw [hfb]; exact hdata, hgood, ⟨ht0, htT, hlen0, hlenH⟩,
      hpb N (by omega) b hδb hσb hgood hlen0 hlenH hinitpos, htrace, hinitcard, hgroups, hballs⟩
  constructor
  · intro l hl hc
    exact hstep N (by omega) hN2 b es hPC l hl hc
  · intro hcap t ht'
    have h := hfin N (by omega) hN2 b es hPC hcap t ht'
    rw [hfb] at h
    exact h

end RepulsiveChaos.BlockTestSplit
