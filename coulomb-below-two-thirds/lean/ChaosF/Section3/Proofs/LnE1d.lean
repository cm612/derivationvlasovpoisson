module

public import ChaosF.Section3.Proofs.LnE1c
public import ChaosF.Section3.Proofs.LnE2b
public import ChaosF.Section3.Proofs.LnB2
public import ChaosF.Section3.Proofs.SparseCellInt

/-! # Part F, Section 3: continuity, tails and the pointwise derivative bound of `LineAction` (prefix `e_`, file LnE1d)

`e_Dsum`, `e_Esum`: the two integrands of the budgets `D` and `E` in the form produced by `e_Dpt`, `e_Fpt`;
`e_Dsum_contOn`, `e_Esum_contOn`: their continuity on `[t₁,t₂]`; `e_setup_tail`: the tails, with `N₀` depending on `m`;
`e_pointwise`: the bound `Σ_i ⟪∇η_i, α_i⟫ ≤ (21/V) 𝒟 + (2/V) Σ η_i‖f_i‖`; `e_deriv_F`: the derivative of `Σ_i η_i`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

/-- The summand of `e_Dsum` for the ordered pair `(i,j)`. -/
noncomputable def e_term (ζ : ℝ → ℝ) (ε H V a : ℝ) (c : Phase) (γ : ℝ → Config N) (t : ℝ) (i j : Fin N) : ℝ :=
  (min (relSize H (γ t i) (γ t j)) V / V) *
    (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j)) * pairF ζ ε (γ t) i j

/-- The integrand of the budget `D` in the form of `e_Dpt`: summed over ordered pairs. -/
noncomputable def e_Dsum (ζ : ℝ → ℝ) (ε H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, e_term ζ ε H V a c γ t i j

/-- The integrand `∑ η_i ‖f_i‖` of the budget `E` in the form of `e_Fpt`. -/
noncomputable def e_Esum (H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t : ℝ) : ℝ :=
  ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖

lemma e_chi_contOn {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {t₁ t₂ : ℝ} {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A t₁ t₂ γ f) {H V a : ℝ} (c : Phase) (hH : H ≠ 0)
    (hV : V ≠ 0) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun t => la_chi (1 / 2) H V a c t (γ t i)) (Icc t₁ t₂) :=
  g_comp_contOn (fun p : ℝ × Phase => la_chi (1 / 2) H V a c p.1 p.2) (g_chi_cont (1 / 2) H V a c hH hV)
    (sci_gamma hsys hi)

lemma e_Dsum_contOn {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε H V a : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A t₁ t₂ γ f) :
    ContinuousOn (e_Dsum ζ ε H V a c A γ) (Icc t₁ t₂) := by
  unfold e_Dsum
  apply continuousOn_finsetSum
  intro i hi
  apply continuousOn_finsetSum
  intro j hj
  have hjA : j ∈ A := Finset.mem_of_mem_erase hj
  have hr : ContinuousOn (fun t => relSize H (γ t i) (γ t j)) (Icc t₁ t₂) := sci_rel hsys H hi hjA
  have hm : ContinuousOn (fun t => min (relSize H (γ t i) (γ t j)) V / V) (Icc t₁ t₂) :=
    (((continuous_min (α := ℝ)).comp_continuousOn (hr.prodMk continuousOn_const) :
      ContinuousOn (fun t => min (relSize H (γ t i) (γ t j)) V) (Icc t₁ t₂))).div_const V
  have hη1 : ContinuousOn (fun t => la_chi (1 / 2) H V a c t (γ t i)) (Icc t₁ t₂) :=
    e_chi_contOn hsys c hH.ne' hV.ne' hi
  have hη2 : ContinuousOn (fun t => la_chi (1 / 2) H V a c t (γ t j)) (Icc t₁ t₂) :=
    e_chi_contOn hsys c hH.ne' hV.ne' hjA
  have hp := sci_pairF hζ.smooth.continuousOn hε hsys hi hjA
  unfold e_term
  exact (hm.mul (hη1.add hη2)).mul hp

lemma e_Esum_contOn {ζ : ℝ → ℝ} {ε H V a : ℝ} (hH : 0 < H) (hV : 0 < V) (c : Phase) (A : Finset (Fin N))
    {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A t₁ t₂ γ f) :
    ContinuousOn (e_Esum H V a c A γ f) (Icc t₁ t₂) := by
  unfold e_Esum
  apply continuousOn_finsetSum
  intro i hi
  exact (e_chi_contOn hsys c hH.ne' hV.ne' hi).mul (hsys.exterior i hi).norm

lemma e_Dsum_nonneg {ζ : ℝ → ℝ} {ε H V a : ℝ} (hH : 0 < H) (hV : 0 < V) (c : Phase) (A : Finset (Fin N))
    (γ : ℝ → Config N) (t : ℝ) : 0 ≤ e_Dsum ζ ε H V a c A γ t := by
  unfold e_Dsum e_term
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hr : 0 ≤ relSize H (γ t i) (γ t j) := by
    unfold relSize
    exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hH.le)
  apply mul_nonneg
  · apply mul_nonneg
    · exact div_nonneg (le_min hr hV.le) hV.le
    · exact add_nonneg (la_chi_nonneg _ _ _ _ _ _ _) (la_chi_nonneg _ _ _ _ _ _ _)
  · exact sci_pair_nn i j t

lemma e_Esum_nonneg (H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t : ℝ) : 0 ≤ e_Esum H V a c A γ f t := by
  unfold e_Esum
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (la_chi_nonneg _ _ _ _ _ _ _) (norm_nonneg _)

lemma e_setup_tail (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ε V : ℝ,
    (N : ℝ) ^ (-(m : ℝ)) ≤ ε → (N : ℝ) ^ (-(m : ℝ)) ≤ V →
    32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) * 3 ≤
        4 * V * Real.exp (-4 * logScale N ^ 2) ∧
    Real.exp (-50 * logScale N ^ 2) * (N : ℝ) ^ m ≤ V * Real.exp (-4 * logScale N ^ 2) ∧
    (N : ℝ) * Real.exp (-50 * logScale N ^ 2) ≤ Real.exp (-4 * logScale N ^ 2) := by
  obtain ⟨N₁, h₁⟩ := e_poly (2 + 3 * m) (C := 24) (by norm_num)
  obtain ⟨N₂, h₂⟩ := e_poly (2 * m) (C := 1) (by norm_num)
  obtain ⟨N₃, h₃⟩ := e_poly 1 (C := 1) (by norm_num)
  refine ⟨max N₁ (max N₂ N₃), fun N hN hN2 ε V hε hV => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNa : N₂ ≤ N := le_trans (le_max_of_le_right (le_max_left _ _)) hN
  have hNb : N₃ ≤ N := le_trans (le_max_of_le_right (le_max_right _ _)) hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hNm : (1 : ℝ) ≤ N := by linarith
  have hεpos : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hε
  have hVpos : 0 < V := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hV
  have hE0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  have hrp : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  have hP0 : 0 < (N : ℝ) ^ m := by positivity
  have hcol := h₁ N hN1 hN2
  refine ⟨e_tail_conv m hεpos hVpos hε hV hNm _ hE0 hcol, ?_, ?_⟩
  · have hVinv : ((N : ℝ) ^ m)⁻¹ ≤ V := by rw [← hrp]; exact hV
    have hsq : (N : ℝ) ^ (2 * m) = ((N : ℝ) ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    have hPE := h₂ N hNa hN2
    rw [one_mul, hsq] at hPE
    have he4 : 0 ≤ Real.exp (-4 * logScale N ^ 2) := (Real.exp_pos _).le
    calc Real.exp (-50 * logScale N ^ 2) * (N : ℝ) ^ m
        = ((N : ℝ) ^ m)⁻¹ * (((N : ℝ) ^ m) ^ 2 * Real.exp (-50 * logScale N ^ 2)) := by
          field_simp
      _ ≤ ((N : ℝ) ^ m)⁻¹ * Real.exp (-4 * logScale N ^ 2) :=
          mul_le_mul_of_nonneg_left hPE (by positivity)
      _ ≤ V * Real.exp (-4 * logScale N ^ 2) := mul_le_mul_of_nonneg_right hVinv he4
  · have := h₃ N hNb hN2
    rw [one_mul, pow_one] at this
    exact this

/-- The pointwise bound: the interior part is `(21/V) 𝒟` and the exterior part `(2/V) Σ η_i‖f_i‖`. -/
lemma e_pointwise {ζ : ℝ → ℝ} {ε H V a : ℝ} (hH : 0 < H) (hV : 0 < V) (c : Phase)
    (A : Finset (Fin N)) {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (t : ℝ) (ht : |t - a| ≤ 3 * H) :
    ∑ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c t (γ t i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ t i).1 - (γ t j).1) + f t i)
      ≤ 21 / V * e_Dsum ζ ε H V a c A γ t + 2 / V * e_Esum H V a c A γ f t := by
  have hc : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hexp : ∀ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c t (γ t i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ t i).1 - (γ t j).1) + f t i)
      = ∑ j ∈ A.erase i, inner ℝ (la_grad (1 / 2) H V a c t (γ t i))
          (charge N • coreForce ζ ε ((γ t i).1 - (γ t j).1))
        + inner ℝ (la_grad (1 / 2) H V a c t (γ t i)) (f t i) := by
    intro i _
    rw [inner_add_right, Finset.smul_sum, inner_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  -- exterior part
  have hext : ∑ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c t (γ t i)) (f t i)
      ≤ 2 / V * e_Esum H V a c A γ f t := by
    unfold e_Esum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 := real_inner_le_norm (la_grad (1 / 2) H V a c t (γ t i)) (f t i)
    have h2 := la_grad_norm_le (1 / 2) H V a c t (γ t i) (by norm_num) hV hH ht
    calc inner ℝ (la_grad (1 / 2) H V a c t (γ t i)) (f t i)
        ≤ ‖la_grad (1 / 2) H V a c t (γ t i)‖ * ‖f t i‖ := h1
      _ ≤ (4 * (1 / 2) * la_chi (1 / 2) H V a c t (γ t i) / V) * ‖f t i‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = 2 / V * (la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖) := by ring
  -- interior part
  set T : Fin N → Fin N → ℝ := fun i j =>
    inner ℝ (la_grad (1 / 2) H V a c t (γ t i)) (charge N • coreForce ζ ε ((γ t i).1 - (γ t j).1)) with hT
  have hpair : ∀ i j : Fin N, T i j + T j i ≤ 42 / V * e_term ζ ε H V a c γ t i j := by
    intro i j
    have hcf : coreForce ζ ε ((γ t j).1 - (γ t i).1) = -coreForce ζ ε ((γ t i).1 - (γ t j).1) := by
      rw [show (γ t j).1 - (γ t i).1 = -((γ t i).1 - (γ t j).1) from (neg_sub _ _).symm,
        e_coreForce_neg]
    have hsum : T i j + T j i = charge N * inner ℝ
        (la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j))
        (coreForce ζ ε ((γ t i).1 - (γ t j).1)) := by
      simp only [hT, hcf, inner_neg_right, real_inner_smul_right, inner_sub_left]
      ring
    have hbound : charge N * inner ℝ
        (la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j))
        (coreForce ζ ε ((γ t i).1 - (γ t j).1))
        ≤ ‖la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j)‖ * pairF ζ ε (γ t) i j := by
      have h1 := real_inner_le_norm (la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j))
        (coreForce ζ ε ((γ t i).1 - (γ t j).1))
      calc charge N * inner ℝ
            (la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j))
            (coreForce ζ ε ((γ t i).1 - (γ t j).1))
          ≤ charge N * (‖la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j)‖ *
              ‖coreForce ζ ε ((γ t i).1 - (γ t j).1)‖) := mul_le_mul_of_nonneg_left h1 hc
        _ = ‖la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j)‖ *
              pairF ζ ε (γ t) i j := by unfold pairF; ring
    have hdiff := la_grad_diff (1 / 2) H V a c t (γ t i) (γ t j) (by norm_num) (by norm_num) hH hV ht
    have hp := sci_pair_nn (ζ := ζ) (ε := ε) (γ := γ) i j t
    calc T i j + T j i = charge N * inner ℝ
          (la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j))
          (coreForce ζ ε ((γ t i).1 - (γ t j).1)) := hsum
      _ ≤ ‖la_grad (1 / 2) H V a c t (γ t i) - la_grad (1 / 2) H V a c t (γ t j)‖ *
            pairF ζ ε (γ t) i j := hbound
      _ ≤ (42 / V * (min (relSize H (γ t i) (γ t j)) V / V) *
            (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))) *
            pairF ζ ε (γ t) i j := mul_le_mul_of_nonneg_right hdiff hp
      _ = 42 / V * e_term ζ ε H V a c γ t i j := by unfold e_term; ring
  have hterm_symm : ∀ i j : Fin N, e_term ζ ε H V a c γ t j i = e_term ζ ε H V a c γ t i j := by
    intro i j
    unfold e_term
    rw [e_relSize_symm H (γ t j) (γ t i), e_pairF_symm]
    ring
  have hint : ∑ i ∈ A, ∑ j ∈ A.erase i, T i j ≤ 21 / V * e_Dsum ζ ε H V a c A γ t := by
    have hsplit := e_split A T
    have hsplit2 := e_split A (e_term ζ ε H V a c γ t)
    have hsym : ∑ i ∈ A, ∑ j ∈ A.erase i, e_term ζ ε H V a c γ t i j
        = ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 2 * e_term ζ ε H V a c γ t i j := by
      rw [hsplit2]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hterm_symm]
      ring
    calc ∑ i ∈ A, ∑ j ∈ A.erase i, T i j
        = ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (T i j + T j i) := hsplit
      _ ≤ ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 42 / V * e_term ζ ε H V a c γ t i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = 21 / V * ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), 2 * e_term ζ ε H V a c γ t i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = 21 / V * e_Dsum ζ ε H V a c A γ t := by
          rw [← hsym]
          rfl
  have hint' : ∑ i ∈ A, ∑ j ∈ A.erase i, inner ℝ (la_grad (1 / 2) H V a c t (γ t i))
        (charge N • coreForce ζ ε ((γ t i).1 - (γ t j).1))
      ≤ 21 / V * e_Dsum ζ ε H V a c A γ t := hint
  linarith [hext, hint']

lemma e_deriv_F {ζ : ℝ → ℝ} {ε H V a : ℝ} (hH : 0 < H) (hV : 0 < V) (c : Phase) (A : Finset (Fin N))
    {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A t₁ t₂ γ f) {s : ℝ}
    (hs : s ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun u => ∑ i ∈ A, la_chi (1 / 2) H V a c u (γ u i))
      (∑ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c s (γ s i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ s i).1 - (γ s j).1) + f s i))
      (Icc t₁ t₂) s := by
  have hsub : ∀ i ∈ A, HasDerivWithinAt (fun u => la_chi (1 / 2) H V a c u (γ u i))
      (inner ℝ (la_grad (1 / 2) H V a c s (γ s i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ s i).1 - (γ s j).1) + f s i))
      (Icc t₁ t₂) s := by
    intro i hi
    have hx : HasDerivWithinAt (fun u => (γ u i).1) (γ s i).2 (Icc t₁ t₂) s := hsys.position i hi s hs
    have hv := hsys.velocity i hi s hs
    exact la_chi_hasDeriv (1 / 2) H V a c hH.ne' hV.ne' (x := fun u => (γ u i).1)
      (v := fun u => (γ u i).2)
      (α := fun u => charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ u i).1 - (γ u j).1) + f u i) hx hv
  have h := HasDerivWithinAt.sum hsub
  rw [Finset.sum_fn] at h
  exact h

end ChaosF.Proofs
