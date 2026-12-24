module
public import RepulsiveChaos.Blocks.Comparison.Partition
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Restart.Pure.Good
public import RepulsiveChaos.Restart.Pure.Canon
public import RepulsiveChaos.Step.Rest.StepTransfer

/-! Glue of `large_work_test` (plan `BlockEndSplit.lean`, Section L): LE5–LE8, LE10, LE11.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- Sum of a map over a flattened list of blocks. -/
theorem sum_map_flatten_eq {α : Type*} (F : α → ℝ) : ∀ blocks : List (List α),
    (blocks.flatten.map F).sum = (blocks.map (fun β => (β.map F).sum)).sum
  | [] => by simp
  | β :: bs => by
      rw [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        sum_map_flatten_eq F bs]

/-- LE5: `largeWork` is the sum over the blocks of a partition of the short intervals. -/
theorem largeWork_eq_blocks {N : ℕ} (χ : ℝ → ℝ) (δ σ t : ℝ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) (blocks : List (List (ℝ × ℝ)))
    (h : blocks.flatten = shortIntervals tuning N t) :
    largeWork χ δ σ t tuning f φ Z =
      (blocks.map (fun β => (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum)).sum := by
  unfold largeWork
  rw [← h, sum_map_flatten_eq]

/-- LE6: the mixed impulse is nonnegative (integrand `≥ 0` by `physicalPairForce_nonneg`). -/
theorem mixedImpulse_nonneg {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) :
    0 ≤ mixedImpulse b es t := by
  unfold mixedImpulse
  exact MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun u _ =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => physicalPairForce_nonneg _ _ _ _ _)

/-- LE7: one block, pure real arithmetic. -/
theorem block_abs_le (x s Y A W R : ℝ) (hW : 0 ≤ W) (hY : 0 ≤ Y) (h1 : Y+|s| ≤ A) (h2 : |x-s| ≤ W*(Y+R)) :
    |x| ≤ A+W*(A+R) := by
  have hs : |s| ≤ A := by linarith
  have hYA : Y ≤ A := by linarith [abs_nonneg s]
  have hx : |x| ≤ |s| + |x-s| := by
    have := abs_add_le s (x-s)
    simpa using this
  have h3 : W*(Y+R) ≤ W*(A+R) := mul_le_mul_of_nonneg_left (by linarith) hW
  linarith

/-- LE8: a sum of reals bounded in absolute value. -/
theorem list_abs_sum_le (l : List ℝ) (A : ℝ) (h : ∀ x ∈ l, |x| ≤ A) : |l.sum| ≤ l.length*A := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha := h a (by simp)
      have hl := ih (fun x hx => h x (by simp [hx]))
      rw [List.sum_cons, List.length_cons]
      push_cast
      have := abs_add_le a l.sum
      nlinarith

/-- `a ≤ N * blockH N` as soon as `a² ≤ N` (`blockH² = spacingD ≥ 1/N`). -/
theorem le_N_mul_blockH {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) (haN : a^2 ≤ N) :
    a ≤ N * blockH N := by
  have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hD : 1/(N:ℝ) ≤ spacingD N := by
    have h1 : (N:ℝ)^(-1:ℝ) ≤ (N:ℝ)^(-1/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hN0 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    unfold spacingD
    rw [one_div]
    exact h1
  have hsq : ((N:ℝ) * blockH N)^2 = (N:ℝ)^2 * spacingD N := by
    rw [mul_pow, blockH_sq_eq]
  have h2 : (N:ℝ) ≤ (N:ℝ)^2 * spacingD N := by
    have h3 := mul_le_mul_of_nonneg_left hD (sq_nonneg (N:ℝ))
    have e : (N:ℝ)^2 * (1/(N:ℝ)) = N := by field_simp
    linarith
  have hH0 : 0 ≤ blockH N := by unfold blockH; exact Real.sqrt_nonneg _
  have hNH0 : 0 ≤ (N:ℝ) * blockH N := mul_nonneg hNpos.le hH0
  by_contra hcon
  push Not at hcon
  have hlt := mul_self_lt_mul_self hNH0 hcon
  nlinarith

/-- LE10: the block endpoints over a polynomial mesh form a polynomial-size set. -/
theorem block_index_card (T : ℝ) (hT : 0 ≤ T) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (mesh : Finset ℝ), mesh.card ≤ N^m →
      ∀ blocks : ℝ → List (List (ℝ × ℝ)), (∀ t ∈ mesh, ((blocks t).length:ℝ) ≤ (2*T+2)/blockH N) →
      ∃ I : Finset (ℝ × ℝ), I.card ≤ N^(m+1) ∧
        ∀ t ∈ mesh, ∀ β ∈ blocks t, ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2) ∈ I := by
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, (2*T+2)^2 ≤ (N₀:ℝ) := ⟨⌈(2*T+2)^2⌉₊, Nat.le_ceil _⟩
  refine ⟨max N₀ 1, fun N hN mesh hmesh blocks hlen => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNr : (2*T+2)^2 ≤ (N:ℝ) := le_trans hN₀ (by exact_mod_cast hNN₀)
  have hHpos : 0 < blockH N := by
    unfold blockH
    exact Real.sqrt_pos.2 (spacingD_pos (by omega))
  have hbound : ∀ t ∈ mesh, (blocks t).length ≤ N := by
    intro t ht
    have h1 := le_N_mul_blockH hN1 (a := 2*T+2) (by linarith) hNr
    have h2 : ((blocks t).length:ℝ) ≤ N := by
      have := hlen t ht
      calc ((blocks t).length:ℝ) ≤ (2*T+2)/blockH N := this
        _ ≤ N := by rw [div_le_iff₀ hHpos]; linarith
    exact_mod_cast h2
  refine ⟨(mesh.biUnion fun t => ((blocks t).map
    (fun β => ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2))).toFinset), ?_, ?_⟩
  · calc _ ≤ ∑ t ∈ mesh, (((blocks t).map
          (fun β => ((β.head?.getD (0,0)).1, (β.getLast?.getD (0,0)).2))).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ mesh, N := by
          apply Finset.sum_le_sum
          intro t ht
          refine (List.toFinset_card_le _).trans ?_
          rw [List.length_map]
          exact hbound t ht
      _ = mesh.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N^m * N := Nat.mul_le_mul_right _ hmesh
      _ = N^(m+1) := (pow_succ _ _).symm
  · intro t ht β hβ
    rw [Finset.mem_biUnion]
    exact ⟨t, ht, List.mem_toFinset.2 (List.mem_map.2 ⟨β, hβ, rfl⟩)⟩

/-- LE11: intersection of the block events over a polynomially large index set. -/
theorem union_block_events (δ σ T pad Cdata cdata c₀ C c : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hC : 0 < C) (hc : 0 < c) (hcc : c < c₀) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (I : Finset (ℝ × ℝ)), I.card ≤ N^m → ∀ Q : ℝ × ℝ → Config N → Prop,
      (∀ k ∈ I, ∃ G : Set (Config N), SampleGood δ c₀ C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, Q k Z) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, ∀ k ∈ I, Q k Z := by
  obtain ⟨N₀, hN₀⟩ := sampleGood_inter δ c₀ C c m hδ hδ' hC hc hcc
  refine ⟨N₀, fun f hf N hN hN2 I hI Q hG => ?_⟩
  choose! G hG' using hG
  have hS : SampleGood δ c C (productLaw f 0 N) (⋂ k ∈ I, G k) :=
    hN₀ N hN (productLaw f 0 N) I G hI (fun k hk => (hG' k hk).1)
  have hfin := StepRest.sampleGood_inter_goodInitial (show 1 ≤ N by omega) hσ (by linarith) hf hS
  refine ⟨(⋂ k ∈ I, G k) ∩ goodInitial δ σ, hfin, inter_subset_right, ?_⟩
  intro Z hZ k hk
  exact (hG' k hk).2.2 Z (mem_iInter₂.1 hZ.1 k hk)

/-- `blockH N = N^{-1/6}`. -/
theorem blockH_rpow_eq (N : ℕ) : blockH N = (N:ℝ)^(-1/6:ℝ) := by
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `scatterS² = spacingD · N^{-δ}`. -/
theorem scatterS_sq_rpow (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    scatterS δ N ^ 2 = spacingD N * (N:ℝ)^(-δ) := by
  have hx : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scatterS
  rw [Real.sq_sqrt (div_nonneg (by unfold charge; exact inv_nonneg.2 (Nat.cast_nonneg N))
    (by unfold coreRadius; exact Real.rpow_nonneg (Nat.cast_nonneg N) _))]
  unfold charge coreRadius spacingD
  rw [← Real.rpow_neg_one, ← Real.rpow_sub hx, ← Real.rpow_add hx]
  congr 1
  ring

/-- LE9 (`block_sum_arith`), exponent arithmetic; the bound is `C p N^{-γ'}` with `γ' = min γ (δ/4) / 2`. -/
theorem block_sum_arith (δ T Cg γ Cw Cstar : ℝ) (K : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hT : 0 ≤ T) (hCg : 0 < Cg) (hγ : 0 < γ)
    (hCw : 0 ≤ Cw) (hCs : 0 < Cstar) :
    ∃ C γ' : ℝ, 0 < C ∧ 0 < γ' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ nb k : ℝ, 0 ≤ nb → nb ≤ (2*T+2)/blockH N →
      Cstar*likelihoodScale δ N ≤ k → k ≤ Cstar*likelihoodScale δ N+1 →
      nb*(Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)+
        Cw*logScale N^K*(Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)+k^2*spacingD N*blockH N+
          (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))) ≤
        C*likelihoodScale δ N*(N:ℝ)^(-γ') := by
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = min γ (δ/4) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact lt_min hγ (by linarith)
  have heγ : e ≤ γ := by rw [he_def]; exact min_le_left _ _
  have heδ : e ≤ δ/4 := by rw [he_def]; exact min_le_right _ _
  have he6 : e ≤ 1/12 - δ/100 := by linarith
  have he6' : e ≤ 1/6 := by linarith
  have hM0 : 0 < 2*T+2 := by linarith
  obtain ⟨N₁, hN₁⟩ := polylog_le_rpow (e/2) 1 (by linarith) K zero_le_one
  have hKc : 0 < Cstar + 1 := by linarith
  have hC₁0 : 0 ≤ (2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)) :=
    mul_nonneg hM0.le (by nlinarith)
  refine ⟨Cg*(2*T+2) + Cw*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1))), e/2,
    by nlinarith [mul_nonneg hCw hC₁0, mul_pos hCg hM0], by linarith, max N₁ 2, ?_⟩
  intro N hN nb k hnb hnb2 hk1 hk2
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hΛ := hN₁ N hNN₁
  rw [one_mul] at hΛ
  have hx1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hxpos : (0:ℝ) < N := by linarith
  have hL0 : 0 ≤ logScale N := by unfold logScale; exact Real.log_nonneg (by linarith)
  have hΛ0 : 0 ≤ logScale N ^ K := pow_nonneg hL0 K
  have hH_eq := blockH_rpow_eq N
  have hH_pos : 0 < blockH N := by rw [hH_eq]; exact Real.rpow_pos_of_pos hxpos _
  have hD_pos : 0 < spacingD N := spacingD_pos (by omega)
  have hHD : blockH N ^ 2 = spacingD N := blockH_sq_eq N
  have hp1 : 1 ≤ likelihoodScale δ N := Real.one_le_rpow hx1 (by linarith)
  have hp0 : 0 ≤ likelihoodScale δ N := by linarith
  have hpD : likelihoodScale δ N ^ 2 * spacingD N = (N:ℝ)^(-δ/4) := by
    unfold likelihoodScale spacingD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, ← Real.rpow_add hxpos]
    congr 1
    push_cast
    ring
  have hS_sq := scatterS_sq_rpow δ N (by omega)
  have hS0 : 0 ≤ scatterS δ N := by unfold scatterS; exact Real.sqrt_nonneg _
  have hW_pos : 0 < bumpW δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hxpos _
  have hg1 : (N:ℝ)^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hg0 : (0:ℝ) ≤ (N:ℝ)^(-δ) := Real.rpow_nonneg hxpos.le _
  have hS_le_D : scatterS δ N ^ 2 ≤ spacingD N := by
    rw [hS_sq]; exact mul_le_of_le_one_right hD_pos.le hg1
  have hS_le_H : scatterS δ N ≤ blockH N := by
    by_contra hc
    push Not at hc
    have h1 := mul_self_lt_mul_self hH_pos.le hc
    nlinarith
  have hxe_le : ∀ a b : ℝ, a ≤ b → (N:ℝ)^a ≤ (N:ℝ)^b :=
    fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hx_e0 : 0 ≤ (N:ℝ)^(-e) := Real.rpow_nonneg hxpos.le _
  have hH_le : blockH N ≤ (N:ℝ)^(-e) := by
    rw [hH_eq]; exact hxe_le _ _ (by linarith)
  have hSW : scatterS δ N / bumpW δ N ≤ (N:ℝ)^(-1/12+δ/100) := by
    have h1 : scatterS δ N / bumpW δ N ≤ blockH N / bumpW δ N :=
      div_le_div_of_nonneg_right hS_le_H hW_pos.le
    have h2 : blockH N / bumpW δ N = (N:ℝ)^(-1/12+δ/100) := by
      rw [hH_eq]; unfold bumpW
      rw [← Real.rpow_sub hxpos]
      congr 1
      ring
    linarith
  have hS3 : scatterS δ N ^ 3 / (spacingD N * bumpW δ N) ≤ scatterS δ N / bumpW δ N := by
    rw [div_le_div_iff₀ (mul_pos hD_pos hW_pos) hW_pos]
    nlinarith [mul_le_mul_of_nonneg_left hS_le_D (mul_nonneg hS0 hW_pos.le)]
  have hQ3 : 0 ≤ scatterS δ N ^ 3 / (spacingD N * bumpW δ N) :=
    div_nonneg (pow_nonneg hS0 3) (mul_nonneg hD_pos.le hW_pos.le)
  have hnbH : nb * blockH N ≤ 2*T+2 := (le_div_iff₀ hH_pos).1 hnb2
  have hk0 : 0 ≤ k := by nlinarith
  have hk_le : k ≤ (Cstar+1) * likelihoodScale δ N := by nlinarith
  have hXY0 : (N:ℝ)^(-e) ≤ (N:ℝ)^(-(e/2)) := hxe_le _ _ (by linarith)
  have hΛe : logScale N ^ K * (N:ℝ)^(-e) ≤ (N:ℝ)^(-(e/2)) := by
    have hprod : (N:ℝ)^(e/2) * (N:ℝ)^(-e) = (N:ℝ)^(-(e/2)) := by
      rw [← Real.rpow_add hxpos]; congr 1; ring
    rw [← hprod]
    exact mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg hxpos.le _)
  -- Term A
  have hA : nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) ≤
      Cg*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have hγe : (N:ℝ)^(-γ) ≤ (N:ℝ)^(-e) := hxe_le _ _ (by linarith)
    have hc0 : 0 ≤ Cg*likelihoodScale δ N := mul_nonneg hCg.le hp0
    calc nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))
        = (Cg*likelihoodScale δ N*(N:ℝ)^(-γ)) * (nb*blockH N) := by ring
      _ ≤ (Cg*likelihoodScale δ N*(N:ℝ)^(-γ)) * (2*T+2) :=
          mul_le_mul_of_nonneg_left hnbH (mul_nonneg hc0 (Real.rpow_nonneg hxpos.le _))
      _ ≤ (Cg*likelihoodScale δ N*(N:ℝ)^(-e)) * (2*T+2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγe hc0) hM0.le
      _ = Cg*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by ring
  -- Term X
  have hX : nb * (k^2*spacingD N*blockH N) ≤
      (Cstar+1)^2*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have hk2 : k^2 ≤ ((Cstar+1)*likelihoodScale δ N)^2 := pow_le_pow_left₀ hk0 hk_le 2
    have hg_e : (N:ℝ)^(-δ/4) ≤ (N:ℝ)^(-e) := hxe_le _ _ (by linarith)
    have hpe : (N:ℝ)^(-e) ≤ likelihoodScale δ N * (N:ℝ)^(-e) := le_mul_of_one_le_left hx_e0 hp1
    calc nb * (k^2*spacingD N*blockH N) = (k^2*spacingD N) * (nb*blockH N) := by ring
      _ ≤ (k^2*spacingD N) * (2*T+2) :=
          mul_le_mul_of_nonneg_left hnbH (mul_nonneg (sq_nonneg k) hD_pos.le)
      _ ≤ (((Cstar+1)*likelihoodScale δ N)^2*spacingD N) * (2*T+2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk2 hD_pos.le) hM0.le
      _ = (Cstar+1)^2*(2*T+2)*(likelihoodScale δ N ^ 2 * spacingD N) := by ring
      _ = (Cstar+1)^2*(2*T+2)*((N:ℝ)^(-δ/4)) := by rw [hpD]
      _ ≤ (Cstar+1)^2*(2*T+2)*((N:ℝ)^(-e)) :=
          mul_le_mul_of_nonneg_left hg_e (mul_nonneg (sq_nonneg _) hM0.le)
      _ ≤ (Cstar+1)^2*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) :=
          mul_le_mul_of_nonneg_left hpe (mul_nonneg (sq_nonneg _) hM0.le)
  -- Term Y1
  have hY1 : nb * ((blockH N/spacingD N)*k*scatterS δ N ^ 2) ≤
      (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have hg_e : (N:ℝ)^(-δ) ≤ (N:ℝ)^(-e) := hxe_le _ _ (by linarith)
    have eq : (blockH N/spacingD N)*k*scatterS δ N ^ 2 = blockH N * k * (N:ℝ)^(-δ) := by
      rw [hS_sq]
      field_simp
    rw [eq]
    have hpe : (N:ℝ)^(-e) ≤ likelihoodScale δ N * (N:ℝ)^(-e) := le_mul_of_one_le_left hx_e0 hp1
    calc nb * (blockH N * k * (N:ℝ)^(-δ)) = (nb*blockH N) * k * (N:ℝ)^(-δ) := by ring
      _ ≤ (2*T+2) * k * (N:ℝ)^(-δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnbH hk0) hg0
      _ ≤ (2*T+2) * k * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_left hg_e (mul_nonneg hM0.le hk0)
      _ ≤ (2*T+2) * ((Cstar+1)*likelihoodScale δ N) * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hM0.le) hx_e0
      _ = (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by ring
  -- Term Y2
  have hY2 : nb * ((blockH N/spacingD N)*k*(scatterS δ N*spacingD N)) ≤
      (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have eq : (blockH N/spacingD N)*k*(scatterS δ N*spacingD N) = blockH N * k * scatterS δ N := by
      field_simp
    rw [eq]
    calc nb * (blockH N * k * scatterS δ N) = (nb*blockH N) * k * scatterS δ N := by ring
      _ ≤ (2*T+2) * k * scatterS δ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnbH hk0) hS0
      _ ≤ (2*T+2) * k * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_left (hS_le_H.trans hH_le) (mul_nonneg hM0.le hk0)
      _ ≤ (2*T+2) * ((Cstar+1)*likelihoodScale δ N) * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hM0.le) hx_e0
      _ = (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by ring
  -- Term Y3
  have hY3 : nb * ((blockH N/spacingD N)*k*(scatterS δ N ^ 3/bumpW δ N)) ≤
      (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have eq : (blockH N/spacingD N)*k*(scatterS δ N ^ 3/bumpW δ N) =
        (blockH N * k) * (scatterS δ N ^ 3/(spacingD N * bumpW δ N)) := by
      field_simp
    rw [eq]
    have he' : (N:ℝ)^(-1/12+δ/100) ≤ (N:ℝ)^(-e) := hxe_le _ _ (by linarith)
    have hpe : (N:ℝ)^(-e) ≤ likelihoodScale δ N * (N:ℝ)^(-e) := le_mul_of_one_le_left hx_e0 hp1
    calc nb * ((blockH N * k) * (scatterS δ N ^ 3/(spacingD N * bumpW δ N)))
        = (nb*blockH N) * k * (scatterS δ N ^ 3/(spacingD N * bumpW δ N)) := by ring
      _ ≤ (2*T+2) * k * (scatterS δ N ^ 3/(spacingD N * bumpW δ N)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnbH hk0) hQ3
      _ ≤ (2*T+2) * k * (scatterS δ N / bumpW δ N) :=
          mul_le_mul_of_nonneg_left hS3 (mul_nonneg hM0.le hk0)
      _ ≤ (2*T+2) * k * (N:ℝ)^(-1/12+δ/100) :=
          mul_le_mul_of_nonneg_left hSW (mul_nonneg hM0.le hk0)
      _ ≤ (2*T+2) * k * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_left he' (mul_nonneg hM0.le hk0)
      _ ≤ (2*T+2) * ((Cstar+1)*likelihoodScale δ N) * (N:ℝ)^(-e) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hM0.le) hx_e0
      _ = (Cstar+1)*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-e)) := by ring
  have hC₁ : 0 ≤ (2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)) := hC₁0
  have hB : nb * ((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+(k^2*spacingD N*blockH N)+
      (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)) ≤
      (2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)) * (likelihoodScale δ N * (N:ℝ)^(-e)) := by
    have hsplit : nb * ((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+(k^2*spacingD N*blockH N)+
        (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))
        = nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) + nb * (k^2*spacingD N*blockH N) +
          (nb * ((blockH N/spacingD N)*k*scatterS δ N ^ 2) + nb * ((blockH N/spacingD N)*k*(scatterS δ N*spacingD N))
            + nb * ((blockH N/spacingD N)*k*(scatterS δ N ^ 3/bumpW δ N))) := by ring
    rw [hsplit]
    linarith [hA, hX, hY1, hY2, hY3]
  have hPart1 : nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) ≤
      Cg*(2*T+2)*(likelihoodScale δ N * (N:ℝ)^(-(e/2))) :=
    le_trans hA (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXY0 hp0) (mul_nonneg hCg.le hM0.le))
  have hPart2 : Cw*logScale N^K*(nb*((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+(k^2*spacingD N*blockH N)+
      (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)))
      ≤ Cw*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)))*(likelihoodScale δ N * (N:ℝ)^(-(e/2))) := by
    calc Cw*logScale N^K*(nb*((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+(k^2*spacingD N*blockH N)+
          (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)))
        ≤ Cw*logScale N^K*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)) * (likelihoodScale δ N * (N:ℝ)^(-e))) :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hCw hΛ0)
      _ = (Cw*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)))*likelihoodScale δ N) * (logScale N^K * (N:ℝ)^(-e)) := by
          ring
      _ ≤ (Cw*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)))*likelihoodScale δ N) * (N:ℝ)^(-(e/2)) :=
          mul_le_mul_of_nonneg_left hΛe (mul_nonneg (mul_nonneg hCw hC₁0) hp0)
      _ = Cw*((2*T+2)*(Cg + (Cstar+1)^2 + 3*(Cstar+1)))*(likelihoodScale δ N * (N:ℝ)^(-(e/2))) := by
          ring
  have hfin : nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)+
        Cw*logScale N^K*((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+k^2*spacingD N*blockH N+
          (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N)))
        = nb * (Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ)) +
          Cw*logScale N^K*(nb*((Cg*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ))+(k^2*spacingD N*blockH N)+
          (blockH N/spacingD N)*k*((scatterS δ N)^2+scatterS δ N*spacingD N+(scatterS δ N)^3/bumpW δ N))) := by
    ring
  rw [hfin]
  linarith [hPart1, hPart2]

end RepulsiveChaos.BlockTestSplit
