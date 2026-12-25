module

public import ChaosF.Section7.Proofs.MkrFactor1

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 ChaosF.Proofs

theorem mkr_mark_freeze {F : Pred} {N n : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (Zh : Config N) (A : ℝ) (hA : 8 ≤ A) (M : Fin n → Fin N × Fin N) (hm : IsMatching M)
    (hnon : NonAdj F s A Zh M) (C : Finset (Fin n)) (e : Fin n) (ξ : Fin N → Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (Em : ℝ → ℝ) :
    F.mark s (shift Zh (freeze M C e ξ)) Em (M e).1 (M e).2 = F.mark s (shift Zh ξ) Em (M e).1 (M e).2 := by
  classical
  unfold Pred.mark
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : k ≠ (M e).2 := (Finset.mem_erase.mp hk).1
  have hki : k ≠ (M e).1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  by_cases hd : ∃ d ∈ C.erase e, k = (M d).1 ∨ k = (M d).2
  · obtain ⟨d, hdC, hkd⟩ := hd
    have hed : e ≠ d := (Finset.mem_erase.mp hdC).1.symm
    have hkmem : k ∈ ({(M d).1, (M d).2} : Finset (Fin N)) := by
      rcases hkd with h1 | h1 <;> simp [h1]
    have hI : ¬ (F.cgraph s Zh A).Adj (M e).1 k :=
      hnon e d hed _ (by simp) _ hkmem
    have hJ : ¬ (F.cgraph s Zh A).Adj (M e).2 k :=
      hnon e d hed _ (by simp) _ hkmem
    have z1 := mkr_mw_zero h hP hexp Zh (freeze M C e ξ) (mkr_freeze_norm M C e ξ hξ) A hA
      (M e).1 k hki.symm hI Em
    have z2 := mkr_mw_zero h hP hexp Zh (freeze M C e ξ) (mkr_freeze_norm M C e ξ hξ) A hA
      (M e).2 k hkj.symm hJ Em
    have z3 := mkr_mw_zero h hP hexp Zh ξ hξ A hA (M e).1 k hki.symm hI Em
    have z4 := mkr_mw_zero h hP hexp Zh ξ hξ A hA (M e).2 k hkj.symm hJ Em
    simp [z1, z2, z3, z4]
  · have hlab : ∀ d ∈ C.erase e, ∀ l, (l = (M e).1 ∨ l = (M e).2) →
        ¬ (l = (M d).1 ∨ l = (M d).2) := by
      intro d hdC l hl hld
      have L := mkr_label_ne hm (Finset.mem_erase.mp hdC).1.symm
      rcases hl with h1 | h1 <;> rcases hld with h2 | h2
      · exact L.1 (h1.symm.trans h2)
      · exact L.2.1 (h1.symm.trans h2)
      · exact L.2.2.1 (h1.symm.trans h2)
      · exact L.2.2.2 (h1.symm.trans h2)
    have hi0 : ¬ ∃ d ∈ C.erase e, (M e).1 = (M d).1 ∨ (M e).1 = (M d).2 := by
      rintro ⟨d, hdC, hx⟩
      exact hlab d hdC _ (Or.inl rfl) hx
    have hj0 : ¬ ∃ d ∈ C.erase e, (M e).2 = (M d).1 ∨ (M e).2 = (M d).2 := by
      rintro ⟨d, hdC, hx⟩
      exact hlab d hdC _ (Or.inr rfl) hx
    have hfr : ∀ l, ¬ (∃ d ∈ C.erase e, l = (M d).1 ∨ l = (M d).2) → freeze M C e ξ l = ξ l := by
      intro l hl
      unfold freeze
      rw [if_neg hl]
    have hZi : shift Zh (freeze M C e ξ) (M e).1 = shift Zh ξ (M e).1 := by
      simp only [shift, hfr _ hi0]
    have hZj : shift Zh (freeze M C e ξ) (M e).2 = shift Zh ξ (M e).2 := by
      simp only [shift, hfr _ hj0]
    have hZk : shift Zh (freeze M C e ξ) k = shift Zh ξ k := by
      simp only [shift, hfr _ hd]
    have m1 : F.mw s (shift Zh (freeze M C e ξ)) Em (M e).1 k = F.mw s (shift Zh ξ) Em (M e).1 k := by
      simp only [Pred.mw, Pred.rel, Pred.path, hZi, hZk]
    have m2 : F.mw s (shift Zh (freeze M C e ξ)) Em (M e).2 k = F.mw s (shift Zh ξ) Em (M e).2 k := by
      simp only [Pred.mw, Pred.rel, Pred.path, hZj, hZk]
    rw [m1, m2]

theorem mkr_mark_diff {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (A : ℝ) (hA : 8 ≤ A)
    (S : Finset (Fin N)) (Λ : ℝ) (hS : F.Coarse s Zh A Λ S) (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S)
    {E₁ E₂ : ℝ → ℝ} (hE₁ : ∀ t, 0 ≤ E₁ t ∧ E₁ t ≤ 1) (hE₂ : ∀ t, 0 ≤ E₂ t ∧ E₂ t ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : ∀ t, |E₁ t - E₂ t| ≤ δ) :
    |F.mark s (shift Zh ξ) E₁ i j - F.mark s (shift Zh ξ) E₂ i j| ≤ 4 * Λ * δ := by
  classical
  unfold Pred.mark
  have hunit : ∀ u v : ℝ, u ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) 1 → (1 - u) * (1 - v) ∈ Icc (0:ℝ) 1 := by
    intro u v hu hv
    exact ⟨mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2),
      mul_le_one₀ (by linarith [hu.1]) (sub_nonneg.mpr hv.2) (by linarith [hv.1])⟩
  let J := F.ccomp s Zh A i ∪ F.ccomp s Zh A j
  let W := ((Finset.univ.erase i).erase j) ∩ J
  let f := fun k => (1 - F.mw s (shift Zh ξ) E₁ i k) * (1 - F.mw s (shift Zh ξ) E₁ j k)
  let g := fun k => (1 - F.mw s (shift Zh ξ) E₂ i k) * (1 - F.mw s (shift Zh ξ) E₂ j k)
  have hf (k : Fin N) : f k ∈ Icc (0:ℝ) 1 :=
    hunit _ _ (mkr_mw_mem hP _ E₁ hE₁ i k) (mkr_mw_mem hP _ E₁ hE₁ j k)
  have hg (k : Fin N) : g k ∈ Icc (0:ℝ) 1 :=
    hunit _ _ (mkr_mw_mem hP _ E₂ hE₂ i k) (mkr_mw_mem hP _ E₂ hE₂ j k)
  have hpair (k : Fin N) : |f k - g k| ≤ 2 * δ :=
    mkr_prod_pair (mkr_mw_mem hP _ E₁ hE₁ i k) (mkr_mw_mem hP _ E₁ hE₁ j k)
      (mkr_mw_mem hP _ E₂ hE₂ i k) (mkr_mw_mem hP _ E₂ hE₂ j k)
      (mkr_mw_diff hP _ hE₁ hE₂ hδ hd i k) (mkr_mw_diff hP _ hE₁ hE₂ hδ hd j k)
  have hz (k : Fin N) (hk : k ∈ (Finset.univ.erase i).erase j) (hkn : k ∉ W) : |f k - g k| = 0 := by
    have hJk : k ∉ J := fun hJk => hkn (Finset.mem_inter.mpr ⟨hk, hJk⟩)
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hI : ¬ (F.cgraph s Zh A).Adj i k := fun hadj =>
      hJk (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable⟩)))
    have hJ' : ¬ (F.cgraph s Zh A).Adj j k := fun hadj =>
      hJk (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable⟩)))
    have a1 := mkr_mw_zero h hP hexp Zh ξ hξ A hA i k hki.symm hI E₁
    have a2 := mkr_mw_zero h hP hexp Zh ξ hξ A hA i k hki.symm hI E₂
    have b1 := mkr_mw_zero h hP hexp Zh ξ hξ A hA j k hkj.symm hJ' E₁
    have b2 := mkr_mw_zero h hP hexp Zh ξ hξ A hA j k hkj.symm hJ' E₂
    simp [f, g, a1, a2, b1, b2]
  have hW : ((W.card : ℕ) : ℝ) ≤ 2 * Λ := by
    have h1 : ((W.card : ℕ) : ℝ) ≤ (J.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h2 : (J.card : ℝ) ≤ ((F.ccomp s Zh A i).card : ℝ) + ((F.ccomp s Zh A j).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith [hS.comp i hi, hS.comp j hj]
  change |(∏ k ∈ (Finset.univ.erase i).erase j, f k) - (∏ k ∈ (Finset.univ.erase i).erase j, g k)| ≤ 4 * Λ * δ
  refine (restore_prod_diff ((Finset.univ.erase i).erase j) f g (fun k _ => hf k) (fun k _ => hg k)).trans ?_
  rw [← Finset.sum_subset (Finset.inter_subset_left : W ⊆ (Finset.univ.erase i).erase j)
    (fun k hk hkn => hz k hk hkn)]
  calc ∑ k ∈ W, |f k - g k| ≤ ∑ _k ∈ W, 2 * δ := Finset.sum_le_sum (fun k _ => hpair k)
    _ = (W.card : ℝ) * (2 * δ) := by simp [nsmul_eq_mul]
    _ ≤ 2 * Λ * (2 * δ) := mul_le_mul_of_nonneg_right hW (by linarith)
    _ = 4 * Λ * δ := by ring

/-- **The change of the marker** (L6880-7205): the factors of a pair do not see the offsets of the other pairs of the matching, and the marker is Lipschitz in the profile. -/
theorem marker_factor_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse s Zh A (C * logScale N ^ m) S → ∀ (n : ℕ) (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N), MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' M w →
        ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos), let Z := shift Zh (glue M ξ ω); let Z' := shift Zh (freeze M C₁ e (glue M ξ ω))
          (∀ E ∈ ({E₁, E₂} : Set (ℝ → ℝ)), F.mark s Z' E (M e).1 (M e).2 = F.mark s Z E (M e).1 (M e).2) ∧
          |F.mark s Z E₁ (M e).1 (M e).2 - F.mark s Z E₂ (M e).1 (M e).2| ≤ C' * logScale N ^ m' * α := by
  obtain ⟨K, hK⟩ := hP.φm.1
  obtain ⟨N₀, hN₀⟩ := guards_scales Cf C m Bs
  refine ⟨4 * (|C| + 1) * max 1 (K : ℝ), ?_, m, N₀, ?_⟩
  · have : (0:ℝ) < max 1 (K : ℝ) := lt_max_of_lt_left one_pos
    have : (0:ℝ) < |C| + 1 := by positivity
    positivity
  intro F N s hN hsetup E₁ E₂ t₁ t₂ a' h' α h₀ hcase Zh S hcoarse n M w hmatch ξ C₁ e ω
  dsimp only
  have hPF : F.P.Ok := by rw [hsetup.prof]; exact hP
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hsetup.two
  have hexp : Real.exp (max 1 Cf * scTau N) ≤ 2 := (hN₀ N hN hsetup.two).1
  have hA8 : (8:ℝ) ≤ A := by linarith
  obtain ⟨hα, hb1, hb2, hdiffE⟩ := mkr_case_facts K hK hP.φm.2.1 hn0 hcase
  refine ⟨fun E hE => ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hE
    rcases hE with h1 | h1 <;> rw [h1]
    · exact mkr_mark_freeze hsetup hPF hexp Zh A hA8 M hmatch.matching hmatch.nonadj C₁ e
        (glue M ξ ω) (mkr_glue_norm M ξ ω) E₁
    · exact mkr_mark_freeze hsetup hPF hexp Zh A hA8 M hmatch.matching hmatch.nonadj C₁ e
        (glue M ξ ω) (mkr_glue_norm M ξ ω) E₂
  · have hmem := hmatch.mem e
    have hδ : 0 ≤ max 1 (K : ℝ) * α :=
      mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hα
    have key := mkr_mark_diff hsetup hPF hexp Zh (glue M ξ ω) (mkr_glue_norm M ξ ω) A hA8 S
      (C * logScale N ^ m) hcoarse (M e).1 (M e).2 hmem.1 hmem.2 hb1 hb2 hδ hdiffE
    have hL : 0 ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      apply Real.log_nonneg
      have : (2:ℝ) ≤ N := by exact_mod_cast hsetup.two
      linarith
    have hLm : 0 ≤ logScale N ^ m := pow_nonneg hL m
    have hX : 0 ≤ 4 * max 1 (K : ℝ) * (logScale N ^ m * α) :=
      mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _)))
        (mul_nonneg hLm hα)
    have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
    calc _ ≤ 4 * (C * logScale N ^ m) * (max 1 (K : ℝ) * α) := key
      _ ≤ 4 * (|C| + 1) * max 1 (K : ℝ) * logScale N ^ m * α := by
        nlinarith [mul_nonneg hX (sub_nonneg.mpr hC)]

end ChaosF.S7
