module
public import RepulsiveChaos.Blocks.MixedBounds
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Likelihood.Average

/-! Endpoint bound for the mixed test (MI3, first conjunct). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical

lemma coreRadius_inv_bounds (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/100) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (coreRadius δ N)⁻¹ ∧ (coreRadius δ N)⁻¹ ≤ (N:ℝ) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) ≤ N := by linarith
  have e : (coreRadius δ N)⁻¹ = (N:ℝ)^(2/3 - δ) := by
    unfold coreRadius
    rw [← Real.rpow_neg hN0]
    congr 1
    ring
  rw [e]
  constructor
  · exact Real.one_le_rpow hN1 (by linarith)
  · calc (N:ℝ)^(2/3 - δ) ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _

lemma spacingD_le_one' (N : ℕ) (hN : 1 ≤ N) : spacingD N ≤ 1 := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold spacingD
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)

lemma mixed_term_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε W G L : ℝ) (hG : 0 < G) (hW : 0 < W) (hL : 0 ≤ L)
    (x v : Pos) (hrl : ‖x‖ ≤ 2*G → ‖radialLog ε x‖ ≤ 56*L) :
    |χ (‖x‖/G) * inner ℝ (radialLog ε x) (velocityJ W v)| ≤
      (if ‖x‖ ≤ 2*G then 28*L/W else 0) := by
  split_ifs with h
  · have hχ1 : |χ (‖x‖/G)| ≤ 1 := by
      rw [abs_of_nonneg (hχ.range _).1]; exact (hχ.range _).2
    have hJ := velocityJ_norm_le W hW v
    have hI := abs_real_inner_le_norm (radialLog ε x) (velocityJ W v)
    have hI0 : 0 ≤ ‖radialLog ε x‖ * ‖velocityJ W v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hprod : ‖radialLog ε x‖ * ‖velocityJ W v‖ ≤ 56*L * (1/(2*W)) :=
      mul_le_mul (hrl h) hJ (norm_nonneg _) (by linarith)
    rw [abs_mul]
    have h1 : |χ (‖x‖/G)| * |inner ℝ (radialLog ε x) (velocityJ W v)| ≤
        1 * |inner ℝ (radialLog ε x) (velocityJ W v)| :=
      mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
    have h2 : 56*L * (1/(2*W)) = 28*L/W := by field_simp; ring
    linarith
  · have hr : 2 ≤ ‖x‖/G := by
      rw [le_div_iff₀ hG]
      linarith [not_le.1 h]
    rw [hχ.outer _ hr]
    simp

lemma sum_ite_le_card (s : Finset ℕ) (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (M : ℝ) :
    ∑ j ∈ s, (if p j then M else 0) = ((s.filter p).card : ℝ) * M := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The summand of `mixedTest` for the pair `(i, j)` at time `u` (with `let`s unfolded). -/
noncomputable def mixedTerm {N : ℕ} (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ)
    (i j : Fin N) : ℝ :=
  let x := (blockPath b u i).1 - continuedPosition b es u j
  let v := (blockPath b u i).2 - (blockInitial b j).2
  χ (‖x‖/groupRadius N) * inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)

lemma mixedTerm_bound {N : ℕ} (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) (hG : 0 < groupRadius N) (hW : 0 < bumpW b.δ N)
    (hL : 0 ≤ logScale N)
    (hrl : ∀ x : Pos, ‖x‖ ≤ 2*groupRadius N → ‖radialLog (coreRadius b.δ N) x‖ ≤ 56*logScale N) :
    |mixedTerm χ b es u i j| ≤
      (if ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2*groupRadius N
        then 28*logScale N/bumpW b.δ N else 0) :=
  mixed_term_bound χ hχ (coreRadius b.δ N) (bumpW b.δ N) (groupRadius N) (logScale N) hG hW hL
    ((blockPath b u i).1 - continuedPosition b es u j) ((blockPath b u i).2 - (blockInitial b j).2)
    (fun h => hrl _ h)

theorem mixed_endpoint_bound (δ σ Cstar C₀ Cocc : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N,
      b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      ∀ u ∈ Icc 0 t, |mixedTest χ b es u| ≤ C*logScale N^4*(scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N := by
  refine ⟨28*Cocc, by linarith, 2, ?_⟩
  intro N hN hN2 b hbδ hbσ hbC hbCs hgood h0len hlenH es hes t ht hcard hoccN u hu
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  subst hbδ
  have hδ0 : 0 ≤ b.δ := hδ.le
  have hWpos : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos (by linarith) _
  have h2N : (1:ℝ) < 2*N := by linarith
  have hL0 : 0 ≤ logScale N := Real.log_nonneg (by linarith)
  have hLpos : 0 < logScale N := Real.log_pos h2N
  have hLle : logScale N ≤ 2*N := Real.log_le_self (by linarith)
  have hsp0 : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos (by linarith) _
  have hsp1 := spacingD_le_one' N hN1
  have hG0 : 0 < groupRadius N := by unfold groupRadius; exact mul_pos hLpos hsp0
  have hGL : groupRadius N ≤ logScale N := by
    unfold groupRadius; nlinarith
  have hA_ge : (N:ℝ) ≤ 4*(N:ℝ)^2 := by nlinarith
  have hball : ∀ x : Pos, ‖x‖ ≤ 2*groupRadius N → ‖x‖ ≤ 4*(N:ℝ)^2 := fun x hx => by
    nlinarith
  have hεpos : 0 < coreRadius b.δ N := by unfold coreRadius; exact Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hε1, hε2⟩ := coreRadius_inv_bounds b.δ hδ0 hδ' N hN1
  have hepsA : (coreRadius b.δ N)⁻¹ ≤ 4*(N:ℝ)^2 := le_trans hε2 hA_ge
  have hlogA : Real.log (2 + 4*(N:ℝ)^2) ≤ 4*logScale N := by
    have h1 : (2 + 4*(N:ℝ)^2) ≤ (2*(N:ℝ))^4 := by nlinarith
    have h2 := Real.log_le_log (by nlinarith) h1
    rw [Real.log_pow] at h2
    unfold logScale
    norm_num at h2 ⊢
    linarith
  have hrl : ∀ x : Pos, ‖x‖ ≤ 2*groupRadius N → ‖radialLog (coreRadius b.δ N) x‖ ≤ 56*logScale N := by
    intro x hx
    have := (radialLog_size_14 (4*(N:ℝ)^2) (coreRadius b.δ N) x hεpos hε1 hepsA (hball x hx)).1
    linarith
  have hcard_le : ((blockActive b es u).card : ℝ) ≤ (blockBudget b : ℝ) := by
    have hsub := blockActive_mono b es hu.2
    have h1 := Finset.card_le_card hsub
    have h2 : (blockActive b es t).card ≤ blockBudget b := hcard
    exact_mod_cast le_trans h1 h2
  have hMnn : 0 ≤ 28*logScale N/bumpW b.δ N := div_nonneg (by linarith) hWpos.le
  have hinner : ∀ i ∈ blockActive b es u,
      |∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b), mixedTerm χ b es u i j|
        ≤ (Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N) := by
    intro i _
    have hx := hoccN u hu ((blockPath b u i).1)
    have hcardeq : ((Finset.univ.filter (fun j => j ∉ initialBlockSet b)).filter
        (fun j => ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card
        ≤ Cocc*(logScale N)^3 := by
      rw [Finset.filter_filter]
      exact_mod_cast hx
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hle : ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b), |mixedTerm χ b es u i j|
        ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          (if ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2*groupRadius N
            then 28*logScale N/bumpW b.δ N else 0) :=
      Finset.sum_le_sum (fun j _ => mixedTerm_bound χ hχ b es u i j hG0 hWpos hL0 hrl)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_right hcardeq hMnn)
  have hMT : mixedTest χ b es u = (scatterS b.δ N)^2 *
      ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
        mixedTerm χ b es u i j := rfl
  rw [hMT, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsum : |∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
      mixedTerm χ b es u i j| ≤ ((blockActive b es u).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hinner) (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hCnn : 0 ≤ (Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N) :=
    mul_nonneg (mul_nonneg hocc.le (pow_nonneg hL0 3)) hMnn
  calc (scatterS b.δ N)^2 * |∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
        mixedTerm χ b es u i j|
      ≤ (scatterS b.δ N)^2 * (((blockActive b es u).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ (scatterS b.δ N)^2 * ((blockBudget b : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hCnn) (sq_nonneg _)
    _ = (28*Cocc)*logScale N^4*(scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N := by ring


theorem mixed_endpoint_and_rows (δ σ Cstar C₀ Cocc : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ b : PhysicalBlock N,
      b.δ = δ → b.σ = σ → b.Cstar = Cstar → b.C₀ = C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N → ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
            ‖x-continuedPosition b es u j‖ ≤ 2*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, |mixedTest χ b es u| ≤ C*logScale N^4*(scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N) ∧
      ∀ a : Fin N → ℝ, (∀ i, a i ∈ Icc 0 t) →
        (scatterS δ N)^2 * ∑ i ∈ blockActive b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          (let x := (blockPath b (a i) i).1-continuedPosition b es (a i) j
           let v := (blockPath b (a i) i).2-(blockInitial b j).2
           |χ (‖x‖/groupRadius N)*inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)|) ≤
          C*logScale N^4*(scatterS δ N)^2*(blockBudget b:ℝ)/bumpW δ N := by
  refine ⟨28*Cocc, by linarith, 2, ?_⟩
  intro N hN hN2 b hbδ hbσ hbC hbCs hgood h0len hlenH es hes t ht hcard hoccN
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  subst hbδ
  have hδ0 : 0 ≤ b.δ := hδ.le
  have hWpos : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos (by linarith) _
  have h2N : (1:ℝ) < 2*N := by linarith
  have hL0 : 0 ≤ logScale N := Real.log_nonneg (by linarith)
  have hLpos : 0 < logScale N := Real.log_pos h2N
  have hLle : logScale N ≤ 2*N := Real.log_le_self (by linarith)
  have hsp0 : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos (by linarith) _
  have hsp1 := spacingD_le_one' N hN1
  have hG0 : 0 < groupRadius N := by unfold groupRadius; exact mul_pos hLpos hsp0
  have hGL : groupRadius N ≤ logScale N := by
    unfold groupRadius; nlinarith
  have hA_ge : (N:ℝ) ≤ 4*(N:ℝ)^2 := by nlinarith
  have hball : ∀ x : Pos, ‖x‖ ≤ 2*groupRadius N → ‖x‖ ≤ 4*(N:ℝ)^2 := fun x hx => by
    nlinarith
  have hεpos : 0 < coreRadius b.δ N := by unfold coreRadius; exact Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨hε1, hε2⟩ := coreRadius_inv_bounds b.δ hδ0 hδ' N hN1
  have hepsA : (coreRadius b.δ N)⁻¹ ≤ 4*(N:ℝ)^2 := le_trans hε2 hA_ge
  have hlogA : Real.log (2 + 4*(N:ℝ)^2) ≤ 4*logScale N := by
    have h1 : (2 + 4*(N:ℝ)^2) ≤ (2*(N:ℝ))^4 := by nlinarith
    have h2 := Real.log_le_log (by nlinarith) h1
    rw [Real.log_pow] at h2
    unfold logScale
    norm_num at h2 ⊢
    linarith
  have hrl : ∀ x : Pos, ‖x‖ ≤ 2*groupRadius N → ‖radialLog (coreRadius b.δ N) x‖ ≤ 56*logScale N := by
    intro x hx
    have := (radialLog_size_14 (4*(N:ℝ)^2) (coreRadius b.δ N) x hεpos hε1 hepsA (hball x hx)).1
    linarith
  have hMnn : 0 ≤ 28*logScale N/bumpW b.δ N := div_nonneg (by linarith) hWpos.le
  have hrow : ∀ u ∈ Icc 0 t, ∀ i : Fin N,
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b), |mixedTerm χ b es u i j|
        ≤ (Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N) := by
    intro u hu i
    have hx := hoccN u hu ((blockPath b u i).1)
    have hcardeq : ((Finset.univ.filter (fun j => j ∉ initialBlockSet b)).filter
        (fun j => ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2*groupRadius N)).card
        ≤ Cocc*(logScale N)^3 := by
      rw [Finset.filter_filter]
      exact_mod_cast hx
    have hle : ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b), |mixedTerm χ b es u i j|
        ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          (if ‖(blockPath b u i).1 - continuedPosition b es u j‖ ≤ 2*groupRadius N
            then 28*logScale N/bumpW b.δ N else 0) :=
      Finset.sum_le_sum (fun j _ => mixedTerm_bound χ hχ b es u i j hG0 hWpos hL0 hrl)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_right hcardeq hMnn)
  have hCnn : 0 ≤ (Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N) :=
    mul_nonneg (mul_nonneg hocc.le (pow_nonneg hL0 3)) hMnn
  refine ⟨fun u hu => ?_, fun a ha => ?_⟩
  · have hMT : mixedTest χ b es u = (scatterS b.δ N)^2 *
        ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          mixedTerm χ b es u i j := rfl
    have hcard_le : ((blockActive b es u).card : ℝ) ≤ (blockBudget b : ℝ) := by
      have hsub := blockActive_mono b es hu.2
      have h1 := Finset.card_le_card hsub
      have h2 : (blockActive b es t).card ≤ blockBudget b := hcard
      exact_mod_cast le_trans h1 h2
    rw [hMT, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsum : |∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
        mixedTerm χ b es u i j| ≤ ((blockActive b es u).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N)) := by
      have hl := Finset.sum_le_sum (s := blockActive b es u)
        (fun i (_ : i ∈ blockActive b es u) => le_trans (Finset.abs_sum_le_sum_abs
          (fun j => mixedTerm χ b es u i j) (Finset.univ.filter (fun j => j ∉ initialBlockSet b))) (hrow u hu i))
      rw [Finset.sum_const, nsmul_eq_mul] at hl
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) hl
    calc (scatterS b.δ N)^2 * |∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          mixedTerm χ b es u i j|
        ≤ (scatterS b.δ N)^2 * (((blockActive b es u).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ ≤ (scatterS b.δ N)^2 * ((blockBudget b : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hCnn) (sq_nonneg _)
      _ = (28*Cocc)*logScale N^4*(scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N := by ring
  · have hsum : ∑ i ∈ blockActive b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
        |mixedTerm χ b es (a i) i j| ≤ ((blockActive b es t).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N)) := by
      have hl := Finset.sum_le_sum (s := blockActive b es t) (fun i _ => hrow (a i) (ha i) i)
      rw [Finset.sum_const, nsmul_eq_mul] at hl
      exact hl
    have hcard_t : ((blockActive b es t).card : ℝ) ≤ (blockBudget b : ℝ) := by
      exact_mod_cast hcard
    calc (scatterS b.δ N)^2 * ∑ i ∈ blockActive b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          (let x := (blockPath b (a i) i).1-continuedPosition b es (a i) j
           let v := (blockPath b (a i) i).2-(blockInitial b j).2
           |χ (‖x‖/groupRadius N)*inner ℝ (radialLog (coreRadius b.δ N) x) (velocityJ (bumpW b.δ N) v)|)
        = (scatterS b.δ N)^2 * ∑ i ∈ blockActive b es t, ∑ j ∈ Finset.univ.filter (fun j => j ∉ initialBlockSet b),
          |mixedTerm χ b es (a i) i j| := rfl
      _ ≤ (scatterS b.δ N)^2 * (((blockActive b es t).card : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ ≤ (scatterS b.δ N)^2 * ((blockBudget b : ℝ) * ((Cocc*(logScale N)^3) * (28*logScale N/bumpW b.δ N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_t hCnn) (sq_nonneg _)
      _ = (28*Cocc)*logScale N^4*(scatterS b.δ N)^2*(blockBudget b:ℝ)/bumpW b.δ N := by ring

end RepulsiveChaos
