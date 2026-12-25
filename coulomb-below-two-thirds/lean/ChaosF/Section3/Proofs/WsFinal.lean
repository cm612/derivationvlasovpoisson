module

public import ChaosF.Section3.Proofs.WsAux

/-! # Part F, `sel:signed`: assembly from the four intermediate statements (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open scoped ENNReal
open Classical

variable {N : ℕ}

/-- The inequality of `sel:signed` for one datum, with its constant. -/
def ws_Bound (ζ : ℝ → ℝ) (Δ C₀ δ' : ℝ) (D : ℕ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
    Work.Data ζ P Δ C₀ D A entry γ tf → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
      (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
      |Zv ζ P A entry γ tf g| ≤ (N : ℝ) ^ δ' * Cg * gain P N +
        C * (pairs (Sparse.members A entry) tf (fun u i l =>
            s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) +
          ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
            s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖)

/-- The same inequality with a constant `C` also in front of the first term. -/
def ws_Bound' (ζ : ℝ → ℝ) (Δ C₀ δ' : ℝ) (D : ℕ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
    Work.Data ζ P Δ C₀ D A entry γ tf → ∀ (g : ℝ → Phase → ℝ) (J : Finset ℝ) (Cg : ℝ), Test tf g J →
      (∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + P.U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) →
      |Zv ζ P A entry γ tf g| ≤ C * ((N : ℝ) ^ δ' * Cg * gain P N) +
        C * (pairs (Sparse.members A entry) tf (fun u i l =>
            s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) +
          ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
            s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖)

theorem ws_Cg_nonneg {N : ℕ} {D : ℕ} {tf U Cg : ℝ} {g : ℝ → Phase → ℝ} (hU : 0 ≤ U) (htf : 0 ≤ tf)
    (h : ∀ u ∈ Icc 0 tf, ∀ x v, Box N (2 * D) x v → ‖Hg g u x v‖ + U * ‖iteratedFDeriv ℝ 3 (fun v => g u (x, v)) v‖ ≤ Cg) :
    0 ≤ Cg := by
  have h0 : Box N (2 * D) (0 : Pos) (0 : Pos) := by
    unfold Box
    rw [norm_zero]
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
  exact (ContinuousLinearMap.opNorm_nonneg _).trans ((le_add_of_nonneg_right (mul_nonneg hU (norm_nonneg _))).trans (h 0 ⟨le_rfl, htf⟩ 0 0 h0))

/-- The estimate for one sequence of cut-offs, with the constant in front of both terms. -/
theorem ws_core (hker : ∀ [ProfileFamily], ws_kernelStmt) (hjump : ∀ [ProfileFamily], ws_jumpStmt)
    (hred : ws_redStmt) (hhess : ∀ [ProfileFamily], ws_hessStmt)
    (Cz Δ C₀ δ' : ℝ) (hΔ : sigmaStar < Δ) (hC₀ : 0 < C₀) (hδ : sigmaStar / 2 < δ') (D : ℕ)
    (z : ℕ → ℝ → ℝ) (hz : ∀ ν, Cutoff (z ν) ∧ CutoffBound Cz (z ν)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 2 ≤ N → ws_Bound' (z N) Δ C₀ δ' D C N := by
  have hsig : sigmaStar = 1 / 1000000 := wk_sigma.2
  have hsig0 : 0 < sigmaStar := wk_sigma.1
  have hsig2 : sigmaStar < 1 / 2 := by rw [hsig]; norm_num
  have hsig1 : sigmaStar < 1 := by rw [hsig]; norm_num
  have hΔ0 : 0 < Δ := hsig0.trans hΔ
  set delta := min Δ (1 / 100) with hdeltadef
  have hdelta : 0 < delta := lt_min hΔ0 (by norm_num)
  have hsd : sigmaStar < delta := lt_min hΔ (by rw [hsig]; norm_num)
  have hdle : delta ≤ Δ := min_le_left _ _
  set d := min δ' ((sigmaStar + delta) / 4) with hddef
  have hd1 : sigmaStar / 2 < d := lt_min hδ (by linarith)
  have hd2 : d < delta / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hd0 : 0 < d := lt_trans (by linarith) hd1
  have hdδ : d ≤ δ' := min_le_left _ _
  set Dr := 2 * (D : ℝ) + 3 with hDr
  have hDr0 : 0 < Dr := by have : (0:ℝ) ≤ D := Nat.cast_nonneg D; rw [hDr]; linarith
  letI : ProfileFamily := wk_family Cz z hz
  obtain ⟨Ck, hCk, hkernel⟩ := hker sigmaStar (2 * C₀) hsig0 hsig1 (by positivity)
  obtain ⟨K, hK, N₁, hbud⟩ := ws_budgets Dr delta sigmaStar (2 * C₀) C₀ d hDr0 hdelta hsig0 hsig2
    (by positivity) hC₀.le hd1 hd2
  set c₁ := 1 + (2:ℝ) ^ d / d with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set C := (10 + Ck) * K * c₁ + 3 * Ck + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, N₁, fun N hN hN2 P A entry γ tf hd g J Cg hg hbox => ?_⟩
  have hgfam : ProfileFamily.g N sigmaStar = cutG (z N) sigmaStar := wk_family_g Cz z hz N sigmaStar
  have hζ : Cutoff (z N) := (hz N).1
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have htf : 0 ≤ tf := hd.horizon.1
  have hCg : 0 ≤ Cg := ws_Cg_nonneg hU.le htf hbox
  have hsc := wk_scaled (delta := delta) hζ hgfam hd hN2 hC₀ hdelta hdle
  set p := wk_params N P tf D delta C₀ with hp
  set a := wk_apaths (z N) P A γ tf with ha
  set m := ws_m P A entry tf with hmdef
  have hm : GrowingList p m := ws_growing hU hε p
  have hfix : fixedStressParams p Dr delta sigmaStar (2 * C₀) := ⟨rfl, rfl, rfl, rfl⟩
  have hsmall : P.κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) := hd.outside_small
  have hX := hbud p a hfix hN hN2 hsc.data hsc.horizon _ hsc.full P.κ Δ hd.pos.2.2.2 hΔ0.le hsc.occ hsmall
  have hlam : 0 < p.lam := hsc.data.valid.2.2.2.2.2.2.2.1
  obtain ⟨hs, hs0⟩ := wk_s_sq (delta := delta) hd tf
  rw [← hp] at hs
  -- the kernel
  obtain ⟨M', hPK, hjn⟩ := hhess (z N) P Δ C₀ delta D A entry γ tf hζ hgfam hd hN2 g J Cg hg hbox
  rw [← hp, ← ha] at hPK
  set M := ws_M P γ tf g (wk_emb A) with hMdef
  set Q := ws_Q P γ tf g (wk_emb A) with hQdef
  set J' := ws_J P tf J with hJ'def
  have hrc : ∀ τ ∈ J', ∀ᶠ t in 𝓝[>] τ, m t = m τ := by
    intro τ hτ
    simp only [hJ'def, ws_J, Finset.mem_image, Finset.mem_filter] at hτ
    obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hτ
    exact ws_right_cont hU hε ht
  have hW := hjump p a hsc.data m hm Cg Ck J' M M' Q hCk.le hPK hrc
    (fun K0 K0' R hK0 => hkernel p a rfl rfl hsc.data m hm Cg K0 K0' R hK0)
  have hTeq : p.T = tf * (P.U / P.ε) := rfl
  -- `𝒵_ψ` in the units
  have hZ : ws_Zpsi (z N) P A entry γ tf g = P.U ^ 2 * ws_work p a m M := by
    unfold ws_Zpsi pairs ws_work
    rw [wk_int_units hU hε htf, ← hTeq, ← integral_const_mul (P.U ^ 2), ← integral_const_mul (P.ε / P.U)]
    refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
    have hτm := wk_time_mem hU hε (hTeq ▸ hτ)
    dsimp only
    rw [ws_members_eq P A entry tf τ hτm, ws_sum_members, ← hmdef]
    simp only [Finset.mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun l hl => ?_))
    have hil : i < l := (mem_filter.1 hl).2
    have hne : (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).1 ≠ (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A l)).1 :=
      wk_distinct hd _ (fun h => hil.ne ((wk_emb A).injective h))
    have hF := wk_pair_force (D := D) (delta := delta) (C₀ := C₀) (tf := tf) hgfam hU hε (wk_emb A)
      (acc (z N) P.ε A) τ i l hne
    rw [show wk_paths P γ tf (wk_emb A) (acc (z N) P.ε A) = a from rfl, ← hp, wk_cl_eq hτm] at hF
    have hF' : charge N • coreForce (z N) P.ε ((γ (τ * (P.ε / P.U)) (wk_emb A i)).1 -
        (γ (τ * (P.ε / P.U)) (wk_emb A l)).1) = (P.U ^ 2 / P.ε * dimForce p (relR a τ i l)) • relN a τ i l := by
      have e : P.U ^ 2 / P.ε * (P.ε / P.U ^ 2) = 1 := by field_simp
      rw [mul_smul, hF, smul_smul (P.U ^ 2 / P.ε) (P.ε / P.U ^ 2), e, one_smul]
    have hV : relV a τ i l = P.U⁻¹ • ((γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A l)).2) := by
      change P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).2 -
        P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A l)).2 = _
      rw [wk_cl_eq hτm, ← smul_sub]
    have hw : (γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A l)).2 = P.U • relV a τ i l := by
      rw [hV, smul_smul, mul_inv_cancel₀ hU.ne', one_smul]
    have hMi : inner ℝ (relN a τ i l) (M l τ (relV a τ i l)) =
        Hg g (τ * (P.ε / P.U)) (γ (τ * (P.ε / P.U)) (wk_emb A l)).1 (γ (τ * (P.ε / P.U)) (wk_emb A l)).2
          (relV a τ i l) (relN a τ i l) := by
      rw [real_inner_comm, hMdef]
      unfold ws_M
      rw [wk_cl_eq hτm]
      exact InnerProductSpace.toDual_symm_apply
    rw [← hV, hF', hw, hMi]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    field_simp
  -- the reduction error
  have hR := hred (z N) P Δ C₀ D A entry γ tf hζ hd hN2 g J Cg hg hbox
  have hWint : pairs (fun _ => A) tf (fun u i l => Sparse.pairF (z N) P.ε (γ u) i l * ‖(γ u i).2 - (γ u l).2‖ *
      min 1 (‖(γ u i).2 - (γ u l).2‖ / P.U)) = P.U ^ 2 * budgetW p a p.T := by
    rw [wk_pairs hU hε htf _ (P.U ^ 3 / P.ε)
      (fun τ i j => dimForce p (relR a τ i j) * ‖relV a τ i j‖ * min 1 ‖relV a τ i j‖)]
    · have e : P.ε / P.U * (P.U ^ 3 / P.ε) = P.U ^ 2 := by field_simp
      rw [e, ← hTeq]
      rfl
    · intro τ hτ i j hij
      have hτm := wk_time_mem hU hε hτ
      have hF := wk_pairF (D := D) hgfam hd delta τ hτ i j hij.ne
      have hV := wk_relV (ζ := z N) (A := A) (γ := γ) hU τ hτm i j
      rw [← hp, ← ha] at hF
      rw [← ha] at hV
      have hV' : ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).2 - (γ (τ * (P.ε / P.U)) (wk_emb A j)).2‖ =
          P.U * ‖relV a τ i j‖ := by rw [hV]; field_simp
      have hdiv : P.U * ‖relV a τ i j‖ / P.U = ‖relV a τ i j‖ := by field_simp
      rw [hF, hV', hdiv]
      ring
  -- the free derivative and the jumps
  have hQint : P.U ^ 2 * ws_Qint p a m Q ≤ 3 * pairs (Sparse.members A entry) tf (fun u i l =>
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) := by
    set F : Fin A.card → Fin A.card → ℝ → ℝ := fun i l τ =>
      P.U ^ 2 * p.lam * (1 + relR a τ i l)⁻¹ with hFdef
    have hRc : ∀ i l, Continuous (fun τ => relR a τ i l) := fun i l =>
      ((wk_path_cont hd _ _ i).1.sub (wk_path_cont hd _ _ l).1).norm
    have hR0 : ∀ i l τ, 0 ≤ relR a τ i l := fun i l τ => norm_nonneg _
    have hFc : ∀ i l, i < l → ContinuousOn (F i l) (Icc 0 p.T) := by
      intro i l _
      refine (continuous_const.mul ((continuous_const.add (hRc i l)).inv₀ (fun τ => ?_))).continuousOn
      have := hR0 i l τ
      exact (show (0:ℝ) < 1 + relR a τ i l by linarith).ne'
    have hI := ws_memSum_integrable hm F Q hFc hPK.Qint
    have hRHS : pairs (Sparse.members A entry) tf (fun u i l =>
        s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) =
        ∫ τ in Icc 0 p.T, ∑ i ∈ m τ, ∑ l ∈ (m τ).filter (fun l => i < l), F i l τ * Q l τ := by
      unfold pairs
      rw [wk_int_units hU hε htf, ← hTeq, ← integral_const_mul (P.ε / P.U)]
      refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
      have hτm := wk_time_mem hU hε (hTeq ▸ hτ)
      dsimp only
      rw [ws_members_eq P A entry tf τ hτm, ws_sum_members, ← hmdef]
      simp only [Finset.mul_sum]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun l _ => ?_))
      have hr := wk_relR (ζ := z N) (A := A) (γ := γ) hε τ hτm i l
      rw [← ha] at hr
      simp only [hFdef, hQdef, ws_Q, Sparse.mu, wk_cl_eq hτm, ← hr]
      rw [hs]
      ring
    rw [hRHS]
    unfold ws_Qint
    rw [← integral_const_mul (P.U ^ 2), ← integral_const_mul (3:ℝ)]
    refine integral_mono_of_nonneg (Eventually.of_forall (fun τ => ?_)) (hI.const_mul 3)
      (Eventually.of_forall (fun τ => ?_))
    · exact mul_nonneg (sq_nonneg _) (sum_nonneg (fun i _ => sum_nonneg (fun l _ =>
        mul_nonneg (mul_nonneg hlam.le (ws_stressMu_nonneg _)) (hPK.Q0 _ _))))
    · simp only [Finset.mul_sum]
      refine sum_le_sum (fun i _ => sum_le_sum (fun l _ => ?_))
      have h := mul_le_mul_of_nonneg_left (ws_stressMu_le (hR0 i l τ))
        (mul_nonneg (mul_nonneg (sq_nonneg P.U) hlam.le) (hPK.Q0 l τ))
      unfold Sparse.mu at h
      simp only [hFdef]
      linarith
  have hJsum : P.U ^ 2 * ws_Jsum p a m M J' ≤ 3 * ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t,
      ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
        s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖ := by
    have hinj : ∀ x ∈ J.filter (fun t => t ∈ Ioo 0 tf), ∀ y ∈ J.filter (fun t => t ∈ Ioo 0 tf),
        x * (P.U / P.ε) = y * (P.U / P.ε) → x = y :=
      fun x _ y _ h => mul_right_cancel₀ (div_pos hU hε).ne' h
    have hterm0 : ∀ t : ℝ, ∀ i l : Fin N, 0 ≤ s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) *
        ‖jump g t (γ t l).1 (γ t l).2‖ := by
      intro t i l
      have : 0 ≤ Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) := by unfold Sparse.mu; positivity
      positivity
    unfold ws_Jsum
    rw [hJ'def]
    unfold ws_J
    rw [sum_image hinj, Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun t => t ∈ Ioo 0 tf) J)
      (fun t _ _ => sum_nonneg (fun i _ => sum_nonneg (fun l _ => hterm0 t i l)))) (by norm_num : (0:ℝ) ≤ 3))
    rw [Finset.mul_sum]
    refine sum_le_sum (fun t ht => ?_)
    obtain ⟨htJ, ht⟩ := mem_filter.1 ht
    have e : t * (P.U / P.ε) * (P.ε / P.U) = t := by field_simp
    have hτm : t * (P.U / P.ε) * (P.ε / P.U) ∈ Icc 0 tf := by rw [e]; exact Ioo_subset_Icc_self ht
    have hmem := ws_members_eq P A entry tf _ hτm
    rw [e, ← hmdef] at hmem
    rw [hmem, ws_sum_members]
    simp only [Finset.mul_sum]
    refine sum_le_sum (fun i _ => sum_le_sum (fun l _ => ?_))
    have hr := wk_relR (ζ := z N) (A := A) (γ := γ) hε _ hτm i l
    rw [← ha, e] at hr
    have hj := hjn t htJ ht l
    have hr0 : 0 ≤ relR a (t * (P.U / P.ε)) i l := norm_nonneg _
    have h1 := mul_le_mul (ws_stressMu_le hr0) hj (norm_nonneg _)
      (show 0 ≤ 3 * Sparse.mu (relR a (t * (P.U / P.ε)) i l) by unfold Sparse.mu; positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg P.U) hlam.le)
    rw [← hr, hs]
    unfold ws_jumpNorm at h2 ⊢
    linarith
  -- assembly
  have hWX : budgetW p a p.T ≤ ws_X p a ∧ 0 ≤ budgetW p a p.T := by
    obtain ⟨-, -, -, hnn, -⟩ := StressRest.budgets_continuous_nonneg p a hsc.data
    obtain ⟨hWn, hTn, hBn, hEn⟩ := hnn p.T ⟨hsc.data.valid.2.2.1, le_rfl⟩
    have h1 : 0 ≤ p.lam * (p.k : ℝ) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
    have h2 : 0 ≤ p.lam * (budgetB p a p.T + p.k * budgetE a p.T) :=
      mul_nonneg hlam.le (add_nonneg hBn (mul_nonneg (Nat.cast_nonneg _) hEn))
    have h3 : 0 ≤ (excursionBudget p a p.T).toReal := ENNReal.toReal_nonneg
    unfold ws_X
    exact ⟨by linarith, hWn⟩
  have hgain0 : 0 ≤ gain P N := by
    have hk0 : 0 ≤ P.k := zero_le_one.trans hd.pos.2.2.1
    have hs' : 0 ≤ s P N := Real.sqrt_nonneg _
    unfold gain
    exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hU.le) hs')
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hUX : P.U ^ 2 * ws_X p a ≤ K * c₁ * ((N:ℝ) ^ δ' * gain P N) := by
    have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
    have hkP : (p.k:ℝ) ≤ P.k := hsc.k_le
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hsqrt : Real.sqrt p.lam = s P N / P.U := by
      have e : p.lam = (s P N / P.U) ^ 2 := by rw [div_pow, hs]; field_simp
      rw [e, Real.sqrt_sq (div_nonneg hs0 hU.le)]
    have hQg : P.U ^ 2 * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2) ≤ gain P N := by
      have h1 : (p.k:ℝ)^(3/2:ℝ) ≤ P.k^(3/2:ℝ) := Real.rpow_le_rpow hk0 hkP (by norm_num)
      have h2 : (p.k:ℝ)^2 ≤ P.k^2 := pow_le_pow_left₀ hk0 hkP 2
      have e : P.U ^ 2 * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2) =
          (p.k:ℝ)^(3/2:ℝ) * P.U * s P N + (p.k:ℝ)^2 * s P N ^ 2 := by
        rw [hsqrt, hs]; field_simp
      rw [e]
      unfold gain
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hU.le) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hS : RepulsiveChaos.logScale p.N + (p.N:ℝ)^d ≤ c₁ * (N:ℝ) ^ δ' := by
      have hpN : p.N = N := rfl
      have hlog : RepulsiveChaos.logScale N ≤ (2 * (N:ℝ)) ^ d / d := by
        unfold RepulsiveChaos.logScale
        exact Real.log_le_rpow_div (by positivity) hd0
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hlog
      have hNd : (N:ℝ) ^ d ≤ (N:ℝ) ^ δ' := Real.rpow_le_rpow_of_exponent_le hN1 hdδ
      have h2 : (2:ℝ) ^ d * (N:ℝ) ^ d / d = (2:ℝ) ^ d / d * (N:ℝ) ^ d := by ring
      rw [h2] at hlog
      have h3 := mul_le_mul_of_nonneg_left hNd (show 0 ≤ (2:ℝ) ^ d / d by positivity)
      rw [hpN, hc₁, add_mul, one_mul]
      linarith
    have hS0 : 0 ≤ RepulsiveChaos.logScale p.N + (p.N:ℝ)^d :=
      add_nonneg (le_trans zero_le_one (wk_logScale_one_le hN2)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hQ0 : 0 ≤ P.U ^ 2 * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk0 _))
        (mul_nonneg hlam.le (sq_nonneg _)))
    calc P.U ^ 2 * ws_X p a ≤ P.U ^ 2 * (K * workScale p d) := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
      _ = K * ((RepulsiveChaos.logScale p.N + (p.N:ℝ)^d) *
          (P.U ^ 2 * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2))) := by unfold workScale; ring
      _ ≤ K * ((c₁ * (N:ℝ) ^ δ') * gain P N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hS hQg hQ0 (by positivity)) hK.le
      _ = _ := by ring
  have hZabs : |ws_Zpsi (z N) P A entry γ tf g| ≤ Ck * Cg * (P.U ^ 2 * ws_X p a) +
      Ck * (P.U ^ 2 * ws_Qint p a m Q) + Ck * (P.U ^ 2 * ws_Jsum p a m M J') := by
    rw [hZ, abs_mul, abs_of_nonneg (sq_nonneg P.U)]
    exact (mul_le_mul_of_nonneg_left hW (sq_nonneg _)).trans_eq (by ring)
  have hdiff : |Zv (z N) P A entry γ tf g - ws_Zpsi (z N) P A entry γ tf g| ≤ 10 * Cg * (P.U ^ 2 * ws_X p a) := by
    refine hR.trans ?_
    rw [hWint]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWX.1 (sq_nonneg _)) (by positivity)
  have htri : |Zv (z N) P A entry γ tf g| ≤ |Zv (z N) P A entry γ tf g - ws_Zpsi (z N) P A entry γ tf g| +
      |ws_Zpsi (z N) P A entry γ tf g| := by
    have h := abs_add_le (Zv (z N) P A entry γ tf g - ws_Zpsi (z N) P A entry γ tf g) (ws_Zpsi (z N) P A entry γ tf g)
    rwa [sub_add_cancel] at h
  set R₁ := pairs (Sparse.members A entry) tf (fun u i l =>
    s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) * ‖DHg g u (γ u l).1 (γ u l).2‖) with hR₁
  set R₂ := ∑ t ∈ J, ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).filter (fun l => i < l),
    s P N ^ 2 * Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) * ‖jump g t (γ t l).1 (γ t l).2‖ with hR₂
  have hR₁0 : 0 ≤ R₁ := by
    unfold pairs at hR₁
    rw [hR₁]
    refine intervalIntegral.integral_nonneg htf (fun u _ => sum_nonneg (fun i _ => sum_nonneg (fun l _ => ?_)))
    have : 0 ≤ Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by unfold Sparse.mu; positivity
    positivity
  have hR₂0 : 0 ≤ R₂ := by
    refine sum_nonneg (fun t _ => sum_nonneg (fun i _ => sum_nonneg (fun l _ => ?_)))
    have : 0 ≤ Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) := by unfold Sparse.mu; positivity
    positivity
  have hmain0 : 0 ≤ (N:ℝ) ^ δ' * Cg * gain P N :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hCg) hgain0
  have h1 := mul_le_mul_of_nonneg_left hUX (show 0 ≤ (10 + Ck) * Cg by positivity)
  have h2 := mul_le_mul_of_nonneg_left hQint hCk.le
  have h3 := mul_le_mul_of_nonneg_left hJsum hCk.le
  have h4 : (10 + Ck) * K * c₁ * ((N:ℝ) ^ δ' * Cg * gain P N) ≤ C * ((N:ℝ) ^ δ' * Cg * gain P N) :=
    mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hmain0
  have h5 : 3 * Ck * (R₁ + R₂) ≤ C * (R₁ + R₂) :=
    mul_le_mul_of_nonneg_right (by
      have : 0 ≤ (10 + Ck) * K * c₁ := by positivity
      rw [hCdef]; linarith) (add_nonneg hR₁0 hR₂0)
  linarith

/-- `sel:signed` from the kernel bound, the jump passage, the reduction and the kernel of the test. -/
theorem ws_signed_of (hker : ∀ [ProfileFamily], ws_kernelStmt) (hjump : ∀ [ProfileFamily], ws_jumpStmt)
    (hred : ws_redStmt) (hhess : ∀ [ProfileFamily], ws_hessStmt) : Work.SignedUnif := by
  intro Cz Δ C₀ δ' hΔ hC₀ hδ D
  set d₀ := (sigmaStar / 2 + δ') / 2 with hd₀
  have h1 : sigmaStar / 2 < d₀ := by rw [hd₀]; linarith
  have h2 : 0 < δ' - d₀ := by rw [hd₀]; linarith
  have key := wk_diagonal (fun ζ => Cutoff ζ ∧ CutoffBound Cz ζ)
    (fun C _ ζ N => ws_Bound' ζ Δ C₀ d₀ D C N) ?_ ?_
  · obtain ⟨C, hC, -, N₀, h⟩ := key
    have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (δ' - d₀)) atTop atTop :=
      (tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop C)
    refine ⟨C, hC, max N₀ N₁, fun ζ hζ hζ' N hN hN2 P A entry γ tf hd g J Cg hg hbox => ?_⟩
    have hH := h ζ ⟨hζ, hζ'⟩ N ((le_max_left _ _).trans hN) hN2 P A entry γ tf hd g J Cg hg hbox
    refine hH.trans (add_le_add ?_ le_rfl)
    have hCg : 0 ≤ Cg := ws_Cg_nonneg hd.pos.1.le hd.horizon.1 hbox
    have hgain0 : 0 ≤ gain P N := by
      have hk0 : 0 ≤ P.k := zero_le_one.trans hd.pos.2.2.1
      have hs0 : 0 ≤ s P N := Real.sqrt_nonneg _
      have hU := hd.pos.1.le
      unfold gain
      exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hU) hs0)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hpow : C * (N : ℝ) ^ d₀ ≤ (N : ℝ) ^ δ' := by
      have h3 := mul_le_mul_of_nonneg_right (hN₁ N ((le_max_right _ _).trans hN)) (Real.rpow_nonneg hNpos.le d₀)
      rwa [← Real.rpow_add hNpos, sub_add_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_right hpow (mul_nonneg hCg hgain0)
    linarith
  · intro C C' _ _ ζ N _ hCC _ _ _ h P A entry γ tf hd g J Cg hg hbox
    have hCg : 0 ≤ Cg := ws_Cg_nonneg hd.pos.1.le hd.horizon.1 hbox
    have hk0 : 0 ≤ P.k := zero_le_one.trans hd.pos.2.2.1
    have hs0 : 0 ≤ s P N := Real.sqrt_nonneg _
    have hU := hd.pos.1.le
    have hgain0 : 0 ≤ gain P N := by
      unfold gain
      exact add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0 _) hU) hs0)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    refine (h P A entry γ tf hd g J Cg hg hbox).trans (add_le_add (mul_le_mul_of_nonneg_right hCC
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hCg) hgain0))
      (mul_le_mul_of_nonneg_right hCC (add_nonneg ?_ ?_)))
    · unfold pairs
      refine intervalIntegral.integral_nonneg hd.horizon.1 (fun u _ => sum_nonneg (fun i _ => sum_nonneg (fun l _ => ?_)))
      have : 0 ≤ Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) := by
        have := hd.pos.2.1; unfold Sparse.mu; positivity
      positivity
    · refine sum_nonneg (fun t _ => sum_nonneg (fun i _ => sum_nonneg (fun l _ => ?_)))
      have : 0 ≤ Sparse.mu (‖(γ t i).1 - (γ t l).1‖ / P.ε) := by
        have := hd.pos.2.1; unfold Sparse.mu; positivity
      positivity
  · intro z hz
    obtain ⟨C, hC, N₀, h⟩ := ws_core hker hjump hred hhess Cz Δ C₀ d₀ hΔ hC₀ h1 D z hz
    exact ⟨C, hC, 0, N₀, h⟩

end ChaosF.Proofs
