module

public import ChaosF.Section3.Proofs.WkTentRel
public import ChaosF.Section3.Proofs.WkFixed

/-! # Part F, `sel:mu` in the units (prefix `wk_`)

`∫ ∑_i ∑_{j ≠ i} μ(r_ij)² ≤ C L^{18/σ+2} k²/λ`: the row bound above `ρ`, and below `ρ` the integrated tent estimate `sel:local`
(the kernel integration is taken as the hypothesis `wk_KernelP`). -/

@[expose] public section

namespace ChaosF.Proofs

open RepulsiveChaos MeasureTheory Set Finset
open scoped ENNReal
open Classical

/-- The statement of the kernel integration. -/
def wk_KernelP : Prop :=
  ∀ {T H θ B : ℝ} (h f g : ℝ → ℝ), 0 < H → (∀ s t, |h s - h t| ≤ |s - t|) → (∀ t, 0 < h t) → (∀ t, h t ≤ H) → 0 ≤ T → 0 ≤ θ →
    Measurable f → Measurable g → (∀ s, 0 ≤ f s) → (∀ s, f s ≤ B) → (∀ s, 0 ≤ g s) → (∀ s, g s ≤ B) →
    (∀ t, Set.Icc (t - h t) (t + h t) ⊆ Set.Ioo 0 T →
      ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f s ≤ θ * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * g s) →
    ∫ s in (0:ℝ)..T, f s ≤ 5 * B * H + 38 * θ * ∫ s in (0:ℝ)..T, g s

variable [ProfileFamily]

theorem wk_sq (hker : wk_KernelP) (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (Cocc : ℝ) (hC : 0 ≤ Cocc) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → N₀ ≤ p.N →
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full Cocc κ → κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) →
    (∀ i, Continuous (fun t => a.x t i)) → ∀ R : ℝ,
    (∫ t in Icc 0 p.T, ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
        (if RepulsiveChaos.logScale p.N ^ (-(18/sigma)) ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2) ≤ R →
    (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), (1 + relR a t i j)⁻¹ ^ 2) ≤
      3 * R + 18 * (p.k:ℝ) ^ 2 / p.lam := by
  obtain ⟨N₀, hrel⟩ := wk_tent_rel sigma hσ hσ' Cocc hC
  refine ⟨max N₀ 2, ?_⟩
  intro n p a hpσ hN ha full hfull κ Δ hκ hΔ hocc hsmall hcont R hR
  set L := RepulsiveChaos.logScale p.N with hLdef
  have hN0' : N₀ ≤ p.N := (le_max_left _ _).trans hN
  have hL1 : 1 ≤ L := pressure_logScale_one_le p ha.valid
  have hL0 : 0 < L := by linarith
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hk0 : (0:ℝ) < p.k := by linarith
  have hnk : (n:ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have hdelta : 0 < p.delta := ha.valid.2.2.2.2.1
  have hlam1 : p.lam ≤ 1 := by
    have h1 : (p.k:ℝ) * p.lam ≤ 1 := by
      refine ha.valid.2.2.2.2.2.2.2.2.2.2.trans ?_
      have hN2 : 2 ≤ p.N := ha.valid.1
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ p.N by omega)) (by linarith)
    exact (le_mul_of_one_le_left hlam.le hk1).trans h1
  set ρ := L ^ (-(18/sigma)) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
    have : 0 ≤ 18/sigma := by positivity
    linarith)
  have hsp : speedScale p 1 := pressure_speed_one p ha.valid
  have hell : ell p 1 = p.lam := by unfold ell; rw [one_pow, div_one]
  have heta0 : 0 < tentEta p := tentEta_pos ha
  have heta1 : tentEta p ≤ 1 := by
    unfold tentEta
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  set H := Real.sqrt (tentEta p / p.lam) with hH
  have hH0 : 0 < H := Real.sqrt_pos.2 (div_pos heta0 hlam)
  have hHlam : H ≤ 1 / p.lam := by
    rw [hH, Real.sqrt_le_left (by positivity), div_pow, one_pow, div_le_div_iff₀ hlam (by positivity), one_mul]
    have h2 : p.lam ^ 2 ≤ p.lam := by
      rw [sq]; exact mul_le_of_le_one_left hlam.le hlam1
    exact (mul_le_of_le_one_left (sq_nonneg _) heta1).trans h2
  have hr0 : ∀ t (i j : Fin n), 0 ≤ relR a t i j := fun t i j => norm_nonneg _
  have hrc : ∀ i j : Fin n, Continuous (fun t => relR a t i j) := fun i j => ((hcont i).sub (hcont j)).norm
  set S : Fin n → Finset (Fin n) := fun i => univ.filter (fun j => i ≠ j) with hS
  have hcard : ∀ i, ((S i).card : ℝ) ≤ p.k := fun i => by
    refine le_trans ?_ hnk
    exact_mod_cast (Finset.card_le_univ (S i)).trans_eq (Fintype.card_fin n)
  -- the rows
  set M : Fin n → ℝ → ℝ := fun i t => ∑ j ∈ S i, (1 + relR a t i j) ^ (-3 : ℝ) with hM
  set f : Fin n → ℝ → ℝ := fun i t => ∑ j ∈ S i, (if relR a t i j ≤ ρ then (1 + relR a t i j) ^ (-3 : ℝ) else 0) with hf
  set Rw : Fin n → ℝ → ℝ := fun i t => (∑ j ∈ S i, (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2 with hRw
  have h3 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-3 : ℝ) = (1 + x)⁻¹ ^ 3 := by
    intro x hx
    rw [Real.rpow_neg (by linarith), show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hinv1 : ∀ x : ℝ, 0 ≤ x → (1 + x)⁻¹ ≤ 1 := fun x hx => inv_le_one_of_one_le₀ (by linarith)
  have hinv0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x)⁻¹ := fun x hx => by positivity
  have hw1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x) ^ (-3 : ℝ) ∧ (1 + x) ^ (-3 : ℝ) ≤ 1 := by
    intro x hx
    rw [h3 x hx]
    exact ⟨pow_nonneg (hinv0 x hx) _, pow_le_one₀ (hinv0 x hx) (hinv1 x hx)⟩
  have hsum1 : ∀ (i : Fin n) (F : Fin n → ℝ), (∀ j, F j ≤ 1) → ∑ j ∈ S i, F j ≤ p.k := by
    intro i F hF
    refine (Finset.sum_le_sum (fun j _ => hF j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact hcard i
  have hMm : ∀ i, Measurable (M i) := fun i =>
    Finset.measurable_sum _ (fun j _ => ((hrc i j).measurable.const_add 1).pow_const _)
  have hfm : ∀ i, Measurable (f i) := fun i =>
    Finset.measurable_sum _ (fun j _ => Measurable.ite (measurableSet_le (hrc i j).measurable measurable_const)
      (((hrc i j).measurable.const_add 1).pow_const _) measurable_const)
  have hRm : ∀ i, Measurable (Rw i) := fun i =>
    (Finset.measurable_sum _ (fun j _ => Measurable.ite (measurableSet_le measurable_const (hrc i j).measurable)
      (((hrc i j).measurable.const_add 1).inv) measurable_const)).pow_const 2
  have hM0 : ∀ i t, 0 ≤ M i t := fun i t => Finset.sum_nonneg (fun j _ => (hw1 _ (hr0 t i j)).1)
  have hMk : ∀ i t, M i t ≤ p.k := fun i t => hsum1 i _ (fun j => (hw1 _ (hr0 t i j)).2)
  have hf0 : ∀ i t, 0 ≤ f i t := fun i t => Finset.sum_nonneg (fun j _ => by
    split_ifs
    · exact (hw1 _ (hr0 t i j)).1
    · exact le_rfl)
  have hfk : ∀ i t, f i t ≤ p.k := fun i t => hsum1 i _ (fun j => by
    split_ifs
    · exact (hw1 _ (hr0 t i j)).2
    · exact zero_le_one)
  have hR0 : ∀ i t, 0 ≤ Rw i t := fun i t => sq_nonneg _
  have hRk : ∀ i t, Rw i t ≤ (p.k:ℝ)^2 := by
    intro i t
    refine pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => ?_)) (hsum1 i _ (fun j => ?_)) 2
    · split_ifs
      · exact hinv0 _ (hr0 t i j)
      · exact le_rfl
    · split_ifs
      · exact hinv1 _ (hr0 t i j)
      · exact zero_le_one
  have hInt : ∀ (F : ℝ → ℝ) (B : ℝ), Measurable F → (∀ t, 0 ≤ F t) → (∀ t, F t ≤ B) → IntegrableOn F (Icc 0 p.T) := by
    intro F B hF h0 h1
    refine Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_of_nonneg (h0 t)]; exact h1 t
  have hMi : ∀ i, IntegrableOn (M i) (Icc 0 p.T) := fun i => hInt _ _ (hMm i) (hM0 i) (hMk i)
  have hfi : ∀ i, IntegrableOn (f i) (Icc 0 p.T) := fun i => hInt _ _ (hfm i) (hf0 i) (hfk i)
  have hRi : ∀ i, IntegrableOn (Rw i) (Icc 0 p.T) := fun i => hInt _ _ (hRm i) (hR0 i) (hRk i)
  -- pointwise inequalities
  have hptM : ∀ i t, M i t ≤ f i t + Rw i t := by
    intro i t
    set c : Fin n → ℝ := fun j => if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0 with hc
    have hc0 : ∀ j, 0 ≤ c j := fun j => by
      simp only [hc]; split_ifs
      · exact hinv0 _ (hr0 t i j)
      · exact le_rfl
    have h1 : M i t ≤ f i t + ∑ j ∈ S i, c j ^ 2 := by
      simp only [hM, hf]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      split_ifs with h
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [zero_add]
        have hρr : ρ ≤ relR a t i j := (not_le.1 h).le
        simp only [hc, if_pos hρr]
        rw [h3 _ (hr0 t i j)]
        exact pow_le_pow_of_le_one (hinv0 _ (hr0 t i j)) (hinv1 _ (hr0 t i j)) (by norm_num)
    refine h1.trans (add_le_add le_rfl ?_)
    simp only [hRw]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hc0 j)
  have hptQ : ∀ i t, ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2 ≤ Rw i t + 2 * f i t := by
    intro i t
    set c : Fin n → ℝ := fun j => if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0 with hc
    have hc0 : ∀ j, 0 ≤ c j := fun j => by
      simp only [hc]; split_ifs
      · exact hinv0 _ (hr0 t i j)
      · exact le_rfl
    have h1 : ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2 ≤ (∑ j ∈ S i, c j ^ 2) + 2 * f i t := by
      simp only [hf]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hρr : ρ ≤ relR a t i j
      · simp only [hc, if_pos hρr]
        refine le_add_of_nonneg_right (mul_nonneg zero_le_two ?_)
        split_ifs
        · exact (hw1 _ (hr0 t i j)).1
        · exact le_rfl
      · have hlt : relR a t i j ≤ ρ := (not_le.1 hρr).le
        simp only [hc, if_neg hρr, if_pos hlt]
        rw [h3 _ (hr0 t i j), zero_pow two_ne_zero, zero_add]
        have h0 := hinv0 _ (hr0 t i j)
        have hhalf : 1 ≤ 2 * (1 + relR a t i j)⁻¹ := by
          have h4 : (2:ℝ)⁻¹ ≤ (1 + relR a t i j)⁻¹ :=
            inv_anti₀ (by have := hr0 t i j; linarith) (by linarith)
          linarith
        calc (1 + relR a t i j)⁻¹ ^ 2 = (1 + relR a t i j)⁻¹ ^ 2 * 1 := (mul_one _).symm
          _ ≤ (1 + relR a t i j)⁻¹ ^ 2 * (2 * (1 + relR a t i j)⁻¹) := mul_le_mul_of_nonneg_left hhalf (sq_nonneg _)
          _ = _ := by ring
    refine h1.trans (add_le_add ?_ le_rfl)
    simp only [hRw]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hc0 j)
  -- the tent estimate, integrated
  have hIf : ∀ i, (∫ t in Icc 0 p.T, f i t) ≤ 9 * (p.k:ℝ) * H + ∫ t in Icc 0 p.T, Rw i t := by
    intro i
    set h : ℝ → ℝ := fun t => tentHeight p a 1 p.T t i with hh
    have hfacts := tent_height_facts p a ha 1 p.T hsp hTmem i
    have hpos : ∀ t, 0 < h t := fun t => tentHeight_pos p a ha 1 p.T hsp hTmem t i
    have hlip : ∀ s t, |h s - h t| ≤ |s - t| := by
      intro s t
      have := hfacts.1.dist_le_mul s t
      rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at this
    have hle : ∀ t, h t ≤ H := by
      intro t
      have h2 := (hfacts.2 t).2.1
      rw [hell] at h2
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hlam, mul_comm]; exact h2
    have htent : ∀ t, Set.Icc (t - h t) (t + h t) ⊆ Set.Ioo 0 p.T →
        ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * f i s ≤
          (1/100) * ∫ s in (t - h t)..(t + h t), (h t - |t - s|) * M i s := by
      intro t hsub
      have h2 := (hfacts.2 t).2
      rw [hell] at h2
      have hht := hpos t
      -- the whole-line tent integral is the interval integral of the row
      have e : (∫ u, tent t (h t) u * prefixLocalM a 1 p.T u i) = ∫ u in (t - h t)..(t + h t), (h t - |t - u|) * M i u := by
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
        dsimp only
        by_cases hu : u ∈ Icc (t - h t) (t + h t)
        · rw [indicator_of_mem hu]
          have hu' := hsub hu
          have huT : u ∈ Icc 0 (1 * p.T) := by rw [one_mul]; exact Ioo_subset_Icc_self hu'
          have habs : |u - t| ≤ h t := by
            rw [abs_le]; constructor <;> [linarith [hu.1]; linarith [hu.2]]
          have e1 : tent t (h t) u = h t - |t - u| := by
            unfold tent
            rw [max_eq_right (by linarith), abs_sub_comm]
          have e2 : prefixLocalM a 1 p.T u i = M i u := by
            unfold prefixLocalM localCountM
            rw [if_pos huT]
            simp only [hM, hS, scaledR, div_one]
          rw [e1, e2]
        · rw [indicator_of_notMem hu]
          have habs : h t ≤ |u - t| := by
            by_contra hcon
            rw [not_le, abs_lt] at hcon
            exact hu ⟨by linarith, by linarith⟩
          have e1 : tent t (h t) u = 0 := by
            unfold tent
            exact max_eq_left (by linarith)
          rw [e1, zero_mul]
      rw [e] at h2
      have hr := hrel p a hpσ hN0' ha full hfull κ Δ hκ hΔ hocc hsmall 1 p.T hsp hTmem i t (h t) hht
        (by rw [one_mul]; exact hsub)
      simp only [scaledR, div_one, hell] at hr
      exact hr h2.1 h2.2.1 h2.2.2
    have hk := hker h (f i) (M i) (T := p.T) (H := H) (θ := 1/100) (B := p.k) hH0 hlip hpos hle hT (by norm_num)
      (hfm i) (hMm i) (hf0 i) (hfk i) (hM0 i) (hMk i) htent
    have hIcc : ∀ F : ℝ → ℝ, (∫ s in (0:ℝ)..p.T, F s) = ∫ t in Icc 0 p.T, F t := fun F => by
      rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
    rw [hIcc, hIcc] at hk
    have hMR : (∫ t in Icc 0 p.T, M i t) ≤ (∫ t in Icc 0 p.T, f i t) + ∫ t in Icc 0 p.T, Rw i t := by
      rw [← integral_add (hfi i) (hRi i)]
      exact integral_mono (hMi i) ((hfi i).add (hRi i)) (hptM i)
    have hf00 : 0 ≤ ∫ t in Icc 0 p.T, f i t := integral_nonneg (hf0 i)
    have hR00 : 0 ≤ ∫ t in Icc 0 p.T, Rw i t := integral_nonneg (hR0 i)
    have hkH : 0 ≤ (p.k:ℝ) * H := mul_nonneg hk0.le hH0.le
    nlinarith
  -- conclusion
  have hQi : ∀ i, IntegrableOn (fun t => ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2) (Icc 0 p.T) := by
    intro i
    refine hInt _ (p.k) (Finset.measurable_sum _ (fun j _ => (((hrc i j).measurable.const_add 1).inv).pow_const 2))
      (fun t => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (fun t => hsum1 i _ (fun j => ?_))
    exact pow_le_one₀ (hinv0 _ (hr0 t i j)) (hinv1 _ (hr0 t i j))
  change (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2) ≤ _
  change (∫ t in Icc 0 p.T, ∑ i, Rw i t) ≤ R at hR
  rw [integral_finsetSum _ (fun i _ => hQi i)]
  rw [integral_finsetSum _ (fun i _ => hRi i)] at hR
  have hone : ∀ i, (∫ t in Icc 0 p.T, ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2) ≤
      3 * (∫ t in Icc 0 p.T, Rw i t) + 18 * (p.k:ℝ) * H := by
    intro i
    have h1 : (∫ t in Icc 0 p.T, ∑ j ∈ S i, (1 + relR a t i j)⁻¹ ^ 2) ≤
        (∫ t in Icc 0 p.T, Rw i t) + 2 * ∫ t in Icc 0 p.T, f i t := by
      rw [← integral_const_mul, ← integral_add (hRi i) ((hfi i).const_mul 2)]
      exact integral_mono (hQi i) ((hRi i).add ((hfi i).const_mul 2)) (hptQ i)
    have h2 := hIf i
    linarith
  refine (Finset.sum_le_sum (fun i _ => hone i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hR (by norm_num)) ?_
  have hkH : 0 ≤ 18 * (p.k:ℝ) * H := mul_nonneg (mul_nonneg (by norm_num) hk0.le) hH0.le
  calc (n:ℝ) * (18 * (p.k:ℝ) * H) ≤ (p.k:ℝ) * (18 * (p.k:ℝ) * (1 / p.lam)) :=
        mul_le_mul hnk (mul_le_mul_of_nonneg_left hHlam (mul_nonneg (by norm_num) hk0.le)) hkH hk0.le
    _ = 18 * (p.k:ℝ) ^ 2 / p.lam := by ring

end ChaosF.Proofs
