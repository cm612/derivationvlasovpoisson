module
public import RepulsiveChaos.Blocks.Endgame.Velocity
public import RepulsiveChaos.Blocks.Endgame.EntryImpulse
public import RepulsiveChaos.Blocks.Endgame.Charge
public import RepulsiveChaos.Blocks.CrossingAssembly
public import RepulsiveChaos.Blocks.CrossingScale
public import RepulsiveChaos.Blocks.Regular.Occupation
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Blocks.Regular.Scale
public import RepulsiveChaos.Infra.Flow.Density

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical

/-! EC4: assembly of `velocity_entry_charge` from EC1, EC2, EC3 and the regular crossing
bounds, with scale facts `s/H → 0` and `ε → 0`. -/

/-- Scale ratio `A * s ≤ H/4` eventually, with `s = scatterS` and `H = blockH`. -/
lemma ec4_s_small (δ A : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → A * scatterS δ N ≤ blockH N / 4 := by
  obtain ⟨N₁, hN₁⟩ := poly_log_small 0 δ (16*A^2) hδ (by positivity)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have h1 := hN₁ N hN hN2
  rw [pow_zero, mul_one] at h1
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH2 : blockH N ^ 2 = spacingD N := (spacingD_eq_sq N hN1).symm
  have hsp : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos hNpos _
  have hs2 : scatterS δ N ^ 2 = spacingD N * (N:ℝ)^(-δ) := by
    rw [scatterS_sq_eq δ N hN1]
    unfold spacingD
    rw [← Real.rpow_add hNpos]
    congr 1
  have hH0 : 0 ≤ blockH N := by unfold blockH; exact Real.sqrt_nonneg _
  have hs0 : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  have hsq : (A * scatterS δ N)^2 ≤ (blockH N / 4)^2 := by
    rw [mul_pow, hs2, div_pow, hH2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hsp.le]
  have hAs : 0 ≤ A * scatterS δ N := mul_nonneg hA hs0
  nlinarith [hsq, hAs, hH0]

/-- The crossing constant ratio `ε = C L^K s² (W⁻¹ + H/gR) / H` is eventually at most one. -/
lemma ec4_eps_small (δ Cr : ℝ) (K : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hCr : 0 ≤ Cr) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      Cr * logScale N ^ K * scatterS δ N ^ 2 * ((bumpW δ N)⁻¹ + blockH N / groupRadius N)
        ≤ blockH N := by
  obtain ⟨N₁, hN₁⟩ := poly_log_small K δ (2*Cr) hδ (by linarith)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have h1 := hN₁ N hN hN2
  have hN1 : 1 ≤ N := by omega
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < N := by linarith
  have hL1 := logScale_ge_one N hN2
  have hL0 : 0 < logScale N := by linarith
  have hH0 : 0 < blockH N := by
    rw [blockH_eq N hN1]; exact Real.rpow_pos_of_pos hNpos _
  have hH2 : blockH N ^ 2 = spacingD N := (spacingD_eq_sq N hN1).symm
  have hs2 : scatterS δ N ^ 2 = blockH N ^ 2 * (N:ℝ)^(-δ) := by
    rw [scatterS_sq_eq δ N hN1, hH2]
    unfold spacingD
    rw [← Real.rpow_add hNpos]
    congr 1
  have hgR : groupRadius N = logScale N * blockH N ^ 2 := by
    unfold groupRadius; rw [hH2]
  have hHW : blockH N * (bumpW δ N)⁻¹ ≤ 1 := by
    rw [blockH_eq N hN1, bumpW_inv_eq δ N hN1, ← Real.rpow_add hNpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hNR (by linarith)
  have hq0 : 0 ≤ (N:ℝ)^(-δ) := Real.rpow_nonneg hNpos.le _
  have hW : 0 < bumpW δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hLne : logScale N ≠ 0 := hL0.ne'
  have hHne : blockH N ≠ 0 := hH0.ne'
  have hWne : bumpW δ N ≠ 0 := hW.ne'
  have hkey : Cr * logScale N ^ K * (blockH N ^ 2 * (N:ℝ)^(-δ)) *
      ((bumpW δ N)⁻¹ + blockH N / (logScale N * blockH N ^ 2))
      = (Cr * logScale N ^ K * (N:ℝ)^(-δ)) *
        (blockH N * (blockH N * (bumpW δ N)⁻¹) + blockH N / logScale N) := by
    field_simp
  have hP0 : 0 ≤ Cr * logScale N ^ K * (N:ℝ)^(-δ) :=
    mul_nonneg (mul_nonneg hCr (pow_nonneg hL0.le K)) hq0
  have h2P : 2 * (Cr * logScale N ^ K * (N:ℝ)^(-δ)) ≤ 1 := by
    have e : 2 * (Cr * logScale N ^ K * (N:ℝ)^(-δ)) = 2 * Cr * logScale N ^ K * (N:ℝ)^(-δ) := by
      ring
    rw [e]; exact h1
  have hA1 : blockH N * (blockH N * (bumpW δ N)⁻¹) ≤ blockH N :=
    mul_le_of_le_one_right hH0.le hHW
  have hA2 : blockH N / logScale N ≤ blockH N := div_le_self hH0.le hL1
  rw [hs2, hgR, hkey]
  calc (Cr * logScale N ^ K * (N:ℝ)^(-δ)) *
        (blockH N * (blockH N * (bumpW δ N)⁻¹) + blockH N / logScale N)
      ≤ (Cr * logScale N ^ K * (N:ℝ)^(-δ)) * (blockH N + blockH N) :=
        mul_le_mul_of_nonneg_left (add_le_add hA1 hA2) hP0
    _ = (2 * (Cr * logScale N ^ K * (N:ℝ)^(-δ))) * blockH N := by ring
    _ ≤ 1 * blockH N := mul_le_mul_of_nonneg_right h2P hH0.le
    _ = blockH N := one_mul _

/-- The group radius dominates the step side eventually. -/
lemma ec4_step (c₀ : ℝ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → c₀ * spacingD N ≤ groupRadius N := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp c₀ / 2)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hNR : Real.exp c₀ / 2 ≤ (N:ℝ) := le_trans hN₁ (by exact_mod_cast hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : c₀ ≤ logScale N := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hsp : 0 ≤ spacingD N := by unfold spacingD; exact Real.rpow_nonneg hNpos.le _
  unfold groupRadius
  exact mul_le_mul_of_nonneg_right hlog hsp

/-- Ball counts in the inactive set transfer from the free-position ball counts
(the displacement is at most `C₀ H² < gR/10`). -/
lemma ec4_ball {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (es : List (GroupEntry N)) (hes : EntryTraceValid b es) (t : ℝ) (ht : t ∈ Icc 0 b.len)
    (hN2 : 2 ≤ N) (hlen : b.len ≤ blockH N) (hC₀ : 0 ≤ b.C₀)
    (hsm : b.C₀ * (blockH N)^2 < groupRadius N / 10)
    (Cf : ℝ)
    (hball : ∀ u ∈ Icc 0 t, ∀ x : Pos,
      ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cf*(logScale N)^3)
    (u : ℝ) (hu : u ∈ Icc 0 t) (x : Pos) :
    (((Finset.univ.filter (fun j => j ∉ blockActive b es u)).filter
      (fun j => ‖(blockPath b u j).1 - x‖ ≤ 2*groupRadius N)).card : ℝ) ≤ Cf*(logScale N)^3 := by
  have hgR0 : 0 ≤ groupRadius N := by
    have hL1 := logScale_ge_one N hN2
    unfold groupRadius spacingD
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hH0 : 0 ≤ blockH N := by unfold blockH; exact Real.sqrt_nonneg _
  have hu' : u ∈ Icc 0 b.len := ⟨hu.1, le_trans hu.2 ht.2⟩
  have hsub : (Finset.univ.filter (fun j => j ∉ blockActive b es u)).filter
      (fun j => ‖(blockPath b u j).1 - x‖ ≤ 2*groupRadius N) ⊆
      Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_filter] at hj
    obtain ⟨⟨-, hjA⟩, hjr⟩ := hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hjA, ?_⟩
    have h1 := regular_displacement b hg es hes u hu' j hjA
    have hu_le : u ≤ blockH N := le_trans hu'.2 hlen
    have h2 : ‖(blockPath b u j).1 - freePosition (blockInitial b) u j‖
        ≤ b.C₀ * (blockH N)^2 := by
      calc _ ≤ b.C₀ * blockH N * u := h1
        _ ≤ b.C₀ * blockH N * blockH N :=
            mul_le_mul_of_nonneg_left hu_le (mul_nonneg hC₀ hH0)
        _ = b.C₀ * (blockH N)^2 := by ring
    have h3 : ‖freePosition (blockInitial b) u j - (blockPath b u j).1‖
        ≤ b.C₀ * (blockH N)^2 := by
      rw [norm_sub_rev]; exact h2
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (freePosition (blockInitial b) u j) ((blockPath b u j).1) x
    linarith
  exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) (hball u hu x)

/-- Real-arithmetic combination of EC1 and EC2 into the hypothesis of EC3. -/
lemma ec4_combine (C₁ m c Cfar s H Y V E Xv ε : ℝ) (hC₁ : 0 ≤ C₁) (hm : 0 ≤ m)
    (hc : c ≤ m) (hCf : 0 ≤ Cfar) (hH : 0 ≤ H) (hXnn : 0 ≤ Xv)
    (hXε : Xv = ε * H) (hV0 : V ≤ C₁ * (m^3 * s + (1 + m) * E))
    (hE : E ≤ c * Cfar * H + Y + c * Xv) :
    V ≤ C₁ * (m^3 * s + (1 + m) * (m * Cfar * H + Y + m * ε * H)) := by
  have h1 : c * Cfar * H ≤ m * Cfar * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hCf) hH
  have h2 : c * Xv ≤ m * Xv := mul_le_mul_of_nonneg_right hc hXnn
  have hE' : E ≤ m * Cfar * H + Y + m * Xv := by linarith
  have h3 : m * ε * H = m * Xv := by rw [hXε]; ring
  have h4 : (1 + m) * E ≤ (1 + m) * (m * Cfar * H + Y + m * ε * H) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [h3]; exact hE'
  have h5 : m^3 * s + (1 + m) * E ≤ m^3 * s + (1 + m) * (m * Cfar * H + Y + m * ε * H) := by
    linarith
  calc V ≤ C₁ * (m^3 * s + (1 + m) * E) := hV0
    _ ≤ C₁ * (m^3 * s + (1 + m) * (m * Cfar * H + Y + m * ε * H)) :=
        mul_le_mul_of_nonneg_left h5 hC₁

/-- (EC4) Assembly of `velocity_entry_charge`. The velocity trigger gives `C₀ H ≤ V`,
EC1 bounds `V`, EC2 bounds the external impulse, and EC3 closes the algebra; the
crossing constant `Cr` and exponent `K` come from `regular_crossing_assembly` and do not
depend on `C₀`. `C₀` and `C` are independent of `N`. -/
theorem velocity_entry_charge_assembly (δ σ T pad Cdata cdata Cstar Cfar : ℝ) (m₀ : ℕ)
    (hm₀ : 1 ≤ m₀) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hfC : 0 < Cfar) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ → b.m₀=m₀ →
        b.tuning=tuning → RepulsiveData T pad Cdata cdata b.f →
        b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
        0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        (∀ u ∈ Icc 0 t, ∀ x : Pos,
          ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
          stepSide tuning N ≤ pairDist (blockPath b u) i j),
           physicalPairForce δ σ (blockPath b u) i j ≤ Cfar) →
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
        ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
          blockH N ≤ C*(∫ u in Icc 0 e.time,
            ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
              l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
              physicalPairForce δ σ (blockPath b u) i l) := by
  obtain ⟨C₁, hC₁, hEC1⟩ := group_velocity_change δ σ hδ hδ' hσ (by linarith)
  have hM1 : (1:ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hM0 : (0:ℝ) ≤ m₀ := by linarith
  have hX0 : 0 ≤ (m₀:ℝ)*Cfar+(m₀:ℝ)+1 := by
    have := mul_nonneg hM0 hfC.le; linarith
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ,
      C₀ = 4*C₁*(1+(m₀:ℝ))*((m₀:ℝ)*Cfar+(m₀:ℝ)+1)+1 := ⟨_, rfl⟩
  have hC₀pos : 0 < C₀ := by
    rw [hC₀def]
    have : 0 ≤ 4*C₁*(1+(m₀:ℝ))*((m₀:ℝ)*Cfar+(m₀:ℝ)+1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁.le) (by linarith)) hX0
    linarith
  have hCpos : 0 < 4*C₁*(1+(m₀:ℝ)) :=
    mul_pos (mul_pos (by norm_num) hC₁) (by linarith)
  obtain ⟨Co, hCo, Nocc, hNocc⟩ := occupation_from_ball_counts δ Cfar hδ hδ'
  obtain ⟨Cr, hCr, K, hK⟩ := regular_crossing_assembly δ σ T pad Cdata cdata (Cfar + Co)
    tuning ht hδ hδ' hσ hσ' (by linarith)
  obtain ⟨Nbs, hbs⟩ := block_scale_facts δ hδ hδ' C₀ Cstar tuning.c₀ ht.1
  obtain ⟨Nrc, hrc⟩ := hK C₀ Cstar hC₀pos hCs
  obtain ⟨Ns, hsN⟩ := ec4_s_small δ (C₁*(m₀:ℝ)^3) hδ (mul_nonneg hC₁.le (pow_nonneg hM0 3))
  obtain ⟨Ne, hXle⟩ := ec4_eps_small δ Cr K hδ hδ' hCr.le
  obtain ⟨Nst, hst⟩ := ec4_step tuning.c₀
  refine ⟨C₀, 4*C₁*(1+(m₀:ℝ)), hC₀pos, hCpos,
    max (max (max (max (max Nbs Nrc) Ns) Ne) Nst) (max Nocc 2), ?_⟩
  intro N hN hN2 b hbδ hbσ hbCs hbC₀ hbm hbtun hRD hg ht₀ htT hlen0 hlenH es hes t ht'
    hbud hball hpair hgrp e he hetime j hcause
  have hNbs : Nbs ≤ N := by omega
  have hNrc : Nrc ≤ N := by omega
  have hNs : Ns ≤ N := by omega
  have hNe : Ne ≤ N := by omega
  have hNst : Nst ≤ N := by omega
  have hNo : Nocc ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := logScale_ge_one N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hH0 : 0 < blockH N := by rw [blockH_eq N hN1]; exact Real.rpow_pos_of_pos hNpos _
  have hsp0 : 0 ≤ spacingD N := by unfold spacingD; exact Real.rpow_nonneg hNpos.le _
  have hgR0 : 0 ≤ groupRadius N := by unfold groupRadius; exact mul_nonneg hL0 hsp0
  have hs0 : 0 ≤ scatterS δ N := Real.sqrt_nonneg _
  have hW0 : 0 ≤ (bumpW δ N)⁻¹ := by
    apply inv_nonneg.2; unfold bumpW; exact Real.rpow_nonneg hNpos.le _
  have hgb : b.initial ∈ goodInitial b.δ b.σ := by rw [hbδ, hbσ]; exact hg
  have hbC0 : 0 ≤ b.C₀ := by rw [hbC₀]; exact hC₀pos.le
  have hsm : b.C₀ * (blockH N)^2 < groupRadius N / 10 := by
    rw [hbC₀]; exact (hbs N hNbs).1
  -- regular occupation of the inactive set
  have hRO : RegularOccupation b es t (Cfar + Co) := by
    intro u hu x
    have hO := hNocc N hNo (Finset.univ.filter (fun j => j ∉ blockActive b es u))
      (fun j => (blockPath b u j).1)
      (fun x' => ec4_ball b hgb es hes t ht' hN2 hlenH hbC0 hsm Cfar hball u hu x') x
    rw [hbδ, add_mul]
    have := mul_nonneg hfC.le (pow_nonneg hL0 4)
    linarith
  have hballC : ∀ u ∈ Icc 0 t, ∀ x : Pos,
      ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ)
        ≤ (Cfar + Co)*(logScale N)^3 :=
    fun u hu x => le_trans (hball u hu x)
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL0 3))
  have hpairC : ∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfar + Co :=
    fun u hu i => le_trans (hpair u hu i) (by linarith)
  -- regular crossing bound
  have hcr := (hrc N hNrc hN2 b hbδ hbσ hbC₀ hbCs hbtun hRD hg ht₀ htT hlen0 hlenH es hes t ht'
    hRO hbud hballC hpairC).1
  -- the entry
  obtain ⟨l0, hl0, hel⟩ := List.mem_iff_getElem.1 he
  have hEv : e.time ∈ Icc 0 b.len := by rw [← hel]; exact (hes.1 l0 hl0).1
  have hdis : Disjoint (activePrefix b (es.take l0)) e.labels := by
    rw [← hel]; exact (hes.1 l0 hl0).2.1
  have hlab : e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) := by
    rw [← hel]; exact (hes.1 l0 hl0).2.2.1
  have htrig : entryTriggered b (activePrefix b (es.take l0)) e.time e.cause := by
    rw [← hel]; exact (hes.1 l0 hl0).2.2.2.1
  have hcl : causeLabel e.cause = j := by rw [hcause]; rfl
  have hjG : j ∈ e.labels := by
    rw [hlab, hcl]
    simp only [launchGroup, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hjI : j ∉ initialBlockSet b := fun hjI =>
    Finset.disjoint_left.1 hdis ((mem_activePrefix_iff b (es.take l0) j).2 (Or.inl hjI)) hjG
  have hcardN : e.labels.card ≤ m₀ := by
    have hc := hgrp j hjI
    rw [hbm] at hc
    rw [hlab, hcl, hbδ]; exact hc
  have hcR : (e.labels.card : ℝ) ≤ m₀ := by exact_mod_cast hcardN
  have hVe : C₀ * blockH N ≤ ‖(blockPath b e.time j).2 - (blockInitial b j).2‖ := by
    have h := htrig
    rw [hcause] at h
    simp only [entryTriggered] at h
    rw [hbC₀] at h
    exact h.2
  -- EC1: velocity change of `j`
  have hgf := particleFlow_grp (δ := δ) (σ := σ) hN1 hσ (by linarith)
  have hgoodBI : blockInitial b ∈ goodInitial δ σ := by
    simp only [blockInitial, blockPath]
    rw [hbδ, hbσ]
    exact (hgf.2.2 (b.t₀ + 0) b.initial).2 hg
  have hpath : ∀ u : ℝ, blockPath b u = particleFlow δ σ u (blockInitial b) := by
    intro u
    simp only [blockPath, blockInitial]
    rw [hbδ, hbσ, hgf.2.1 u (b.t₀ + 0) b.initial, show u + (b.t₀ + 0) = b.t₀ + u by ring]
  have hEC := hEC1 N hN2 (blockInitial b) hgoodBI e.time hEv.1 e.labels m₀ hm₀ hcardN j hjG
  simp only [← hpath] at hEC
  -- EC2: external impulse of the entering group
  have hfar' : ∀ u ∈ Icc 0 e.time, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide b.tuning N ≤ pairDist (blockPath b u) i j),
      physicalPairForce δ σ (blockPath b u) i j ≤ Cfar := by
    intro u hu i
    rw [hbtun]
    exact hpair u ⟨hu.1, le_trans hu.2 hetime⟩ i
  have hd : stepSide b.tuning N ≤ groupRadius N := by
    rw [hbtun]; exact hst N hNst hN2
  have hHe : e.time ≤ blockH N := le_trans hEv.2 hlenH
  have hcrossE : ∀ i, regularCrossImpulse b es 0 e.time i ≤
      Cr * logScale N ^ K * (scatterS δ N)^2 * ((bumpW δ N)⁻¹ + e.time / groupRadius N) := by
    intro i
    have h := (hcr 0 e.time ⟨le_refl 0, ht'.1⟩ ⟨hEv.1, hetime⟩ i).1
    rw [sub_zero] at h
    exact h
  have hEC2 := entering_group_external_impulse δ σ Cfar Cr (Cfar + Co) K b es hes e he
    ⟨hbδ, hbσ⟩ hσ (by linarith) hfar' hcrossE hd hHe
  -- abbreviations for the crossing quantity
  have hXnn : 0 ≤ Cr * logScale N ^ K * scatterS δ N ^ 2 *
      ((bumpW δ N)⁻¹ + blockH N / groupRadius N) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCr.le (pow_nonneg hL0 K)) (sq_nonneg _))
      (add_nonneg hW0 (div_nonneg hH0.le hgR0))
  have hXbd : Cr * logScale N ^ K * scatterS δ N ^ 2 *
      ((bumpW δ N)⁻¹ + blockH N / groupRadius N) ≤ blockH N := hXle N hNe hN2
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (Cr * logScale N ^ K * scatterS δ N ^ 2 *
      ((bumpW δ N)⁻¹ + blockH N / groupRadius N)) / blockH N := ⟨_, rfl⟩
  have hXε : Cr * logScale N ^ K * scatterS δ N ^ 2 *
      ((bumpW δ N)⁻¹ + blockH N / groupRadius N) = ε * blockH N := by
    rw [hεdef]; field_simp
  have hε0 : 0 ≤ ε := by rw [hεdef]; exact div_nonneg hXnn hH0.le
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact (div_le_one hH0).2 hXbd
  -- rewrite the EC2 right-hand side with the crossing quantity
  have hEC2' : (e.labels.card:ℝ)*Cr*logScale N^K*(scatterS δ N)^2*
      ((bumpW δ N)⁻¹+blockH N/groupRadius N) =
      (e.labels.card:ℝ) * (Cr * logScale N ^ K * scatterS δ N ^ 2 *
        ((bumpW δ N)⁻¹ + blockH N / groupRadius N)) := by ring
  rw [hEC2'] at hEC2
  have hVbound := ec4_combine C₁ (m₀:ℝ) (e.labels.card:ℝ) Cfar (scatterS δ N) (blockH N) _ _ _ _ ε
    hC₁.le hM0 hcR hfC.le hH0.le hXnn hXε hEC hEC2
  have hsN' : C₁ * (m₀:ℝ)^3 * scatterS δ N ≤ blockH N / 4 := hsN N hNs hN2
  have hC₀le : 4*C₁*(1+(m₀:ℝ))*((m₀:ℝ)*Cfar+(m₀:ℝ)+1)+1 ≤ C₀ := le_of_eq hC₀def.symm
  exact charge_arith C₁ (m₀:ℝ) Cfar (scatterS δ N) (blockH N) _ _ ε C₀ hC₁ hM1 hfC hH0
    hs0 hε0 hε1 hsN' hVbound hC₀le hVe

end RepulsiveChaos
