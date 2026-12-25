module

public import ChaosF.Section7.Proofs.MkrFactor1

/-! # Lemmas for the deterministic decomposition `mkr_case_decomp` (J5a, file B)

Sharp shift bound (`3R` for `exp ≤ 3/2`), far-window marker vanishing, the marker of a pair
without witness is `1`, zero work without candidate, and the symmetries of the pair terms.
-/

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6 ChaosF.Proofs

/-- The offsets move a relative position by at most `3R` when `exp(max 1 Cf τ) ≤ 3/2`. -/
theorem mkr_shift_sharp {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 3 / 2) (Zh : Config N) (ξ : Fin N → Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i j : Fin N) :
    ∀ t ∈ Icc F.α F.θ, ‖F.rel s (shift Zh ξ) i j t - F.rel s Zh i j t‖ ≤ 3 * scRf N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  intro t ht
  have htime : |t-s| ≤ scTau N := abs_le.mpr ⟨by linarith [ht.1,h.mem.2,h.ok.length],by linarith [ht.2,h.mem.1,h.ok.length]⟩
  have ht' : t ∈ Icc 0 T := ⟨h.ok.start.trans ht.1,by rw [←h.time]; exact ht.2.trans h.ok.stop⟩
  have hs' : s ∈ Icc 0 T := ⟨h.ok.start.trans h.mem.1,by rw [←h.time]; exact h.mem.2.trans h.ok.stop⟩
  have h1 (k : Fin N) : ‖(shift Zh ξ) k-Zh k‖ ≤ scRf N := by
    rw [Prod.norm_def]
    simp only [shift,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hR.le]
    exact max_le (mul_le_of_le_one_right hR.le (hξ k)) hR.le
  have h2 (k : Fin N) : ‖F.path s (shift Zh ξ) k t-F.path s Zh k t‖ ≤ 3/2*scRf N := by
    have hh := nc_phase_propagation T pad Cf cf F.E h.env h.time s t hs' ht' ((shift Zh ξ) k) (Zh k)
    refine hh.trans ?_
    have he := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ max 1 Cf))).trans hexp
    exact (mul_le_mul (h1 k) he (by positivity) hR.le).trans_eq (by ring)
  unfold Pred.rel
  rw [show F.path s (shift Zh ξ) i t - F.path s (shift Zh ξ) j t -
      (F.path s Zh i t - F.path s Zh j t) =
      (F.path s (shift Zh ξ) i t - F.path s Zh i t) -
      (F.path s (shift Zh ξ) j t - F.path s Zh j t) by abel]
  exact (norm_sub_le _ _).trans (by linarith [h2 i,h2 j])

/-- A marker vanishes on `[a,b]` when the path is at distance `≥ 3.9 R` wherever the profile is nonzero. -/
theorem mkr_far_zero_window (P : Prof) (hP : P.Ok) (Em : ℝ → ℝ) (Y : ℝ → Pos) (R a b : ℝ)
    (hR : 0 < R) (hab : a ≤ b)
    (hfar : ∀ t ∈ Icc a b, Em t ≠ 0 → 39 / 10 * R ≤ ‖Y t‖) :
    PartF.Level1.markerW Em Y R P.ωm P.ψm a b = 0 := by
  letI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  unfold PartF.Level1.markerW
  have hz (z : Pos) : (P.ψm z * ⨆ t : Icc a b, Em t * P.ωm (R⁻¹ * ‖Y t + R • z‖)) = 0 := by
    by_cases hz : (1:ℝ) / 10 < ‖z‖
    · rw [hP.ψm.support z hz, zero_mul]
    · have hcut (t : Icc a b) : Em t * P.ωm (R⁻¹ * ‖Y t + R • z‖) = 0 := by
        by_cases hE : Em t = 0
        · simp [hE]
        · have htri := norm_sub_le (Y t + R • z) (R • z)
          rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le] at htri
          have hbump : R * ‖z‖ ≤ R / 10 :=
            (mul_le_mul_of_nonneg_left (le_of_not_gt hz) hR.le).trans_eq (by ring)
          have hω : P.ωm (R⁻¹ * ‖Y t + R • z‖) = 0 := by
            apply hP.ωm.2.2.2
            rw [inv_mul_eq_div]
            change (3.8:ℝ) ≤ ‖Y t + R • z‖ / R
            rw [le_div_iff₀ hR]
            linarith [hfar (t : ℝ) t.2 hE]
          rw [hω, mul_zero]
      simp [hcut]
  simp [hz]

/-- The profiles of a marker case vanish outside the window `|t - s| ≤ 4 h'`. -/
theorem mkr_case_support {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (hP : P.Ok) (hM : 0 < hMark N) (hbig : sch1 N ≤ 2 * hMark N)
    (hcase : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    ∀ t, 4 * h' < |t - s| → E₁ t = 0 ∧ E₂ t = 0 := by
  intro t ht
  have hsup : ∀ c : ℝ, 2 * hMark N ≤ |t - c| → P.φm ((t - c) / hMark N) = 0 := by
    intro c hc
    apply hP.φm.2.2.2
    rw [abs_div, abs_of_pos hM, le_div_iff₀ hM]
    linarith
  match hcase with
  | .outerSuffix b₁ hsb _ hd =>
    have hbs : |b₁ - s| = b₁ - s := abs_of_nonneg (by linarith)
    have hd1 : |t - b₁| ≥ |t - s| - |b₁ - s| := by
      have := abs_sub_abs_le_abs_sub (t - s) (b₁ - s)
      rwa [show t - s - (b₁ - s) = t - b₁ by ring] at this
    exact ⟨hsup s (by linarith), hsup b₁ (by linarith)⟩
  | .outerStep b₁ hsb _ hd =>
    exact ⟨hsup s (by linarith), rfl⟩
  | .outerStart =>
    exact ⟨hsup s (by linarith), rfl⟩
  | .innerSuffix a₁ b₁ T' Ea ha hsa hsb hb hbT hT hsch hEa =>
    have hsc0 : 0 ≤ scH N := by unfold scH powScale; positivity
    have hin : ∀ a b : ℝ, a ≤ s → s - a ≤ scH N → s ≤ b → b - s ≤ scH N → t ∈ Icc a b → False := by
      intro a b h1 h2 h3 h4 hx
      have : |t - s| ≤ scH N := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith
    refine ⟨?_, ?_⟩
    · rcases hEa with rfl | rfl
      · unfold inMark
        rw [if_neg]
        intro hmem
        exact hin a₁ s ha.2 hsa le_rfl (by linarith) hmem
      · rfl
    · unfold inMark
      rw [if_neg]
      intro hmem
      exact hin s b₁ le_rfl (by linarith) hsb hb hmem
  | .innerStep a₁ b₁ Ea ha hsa hsb hbθ hb hEa =>
    have hsc0 : 0 ≤ scH N := by unfold scH powScale; positivity
    have hin : ∀ a b : ℝ, a ≤ s → s - a ≤ scH N → s ≤ b → b - s ≤ scH N → t ∈ Icc a b → False := by
      intro a b h1 h2 h3 h4 hx
      have : |t - s| ≤ scH N := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith
    refine ⟨?_, rfl⟩
    rcases hEa with rfl | rfl
    · unfold inMark
      rw [if_neg]
      intro hmem
      exact hin a₁ s ha.2 hsa le_rfl (by linarith) hmem
    · rfl

/-- The times of a marker case: `s ≤ t₁ ≤ t₂ ≤ θ`. -/
theorem mkr_decomp_times {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (hcase : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) : s ≤ t₁ ∧ t₂ ≤ θ := by
  cases hcase with
  | outerSuffix b₁ hsb hbθ _ => exact ⟨hsb, le_rfl⟩
  | outerStep b₁ hsb hbθ _ => exact ⟨le_rfl, hbθ⟩
  | outerStart => exact ⟨le_rfl, le_rfl⟩
  | innerSuffix a₁ b₁ T' Ea _ _ hsb _ _ hT _ _ => exact ⟨hsb, hT⟩
  | innerStep a₁ b₁ Ea _ _ _ hbθ _ _ => exact ⟨le_rfl, hbθ⟩

/-- A pair without witness has marker `1` on both arrays. -/
theorem mkr_mark_one {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 3 / 2) (Zh : Config N) (ξ : Fin N → Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (h' : ℝ) (i j : Fin N) (E : ℝ → ℝ)
    (hE : ∀ t, 4 * h' < |t - s| → E t = 0)
    (hnw : ∀ k ∈ (Finset.univ.erase i).erase j, ¬ MarkEnc F s Zh h' i k ∧ ¬ MarkEnc F s Zh h' j k) :
    F.mark s (shift Zh ξ) E i j = 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hfar : ∀ l k, ¬ MarkEnc F s Zh h' l k → F.mw s (shift Zh ξ) E l k = 0 := by
    intro l k hn'
    unfold Pred.mw
    apply mkr_far_zero_window F.P hP E (fun t => (F.rel s (shift Zh ξ) l k t).1) (scRf N) F.α F.θ hR h.ok.order
    intro t ht hEt
    have hEt' : |t - s| ≤ 4 * h' := by
      by_contra hc
      exact hEt (hE t (not_le.mp hc))
    have hfar7 : 7 * scRf N < ‖(F.rel s Zh l k t).1‖ := by
      by_contra hc
      exact hn' ⟨t, ht, hEt', not_lt.mp hc⟩
    have hd := mkr_shift_sharp h hexp Zh ξ hξ l k t ht
    have hd1 : ‖(F.rel s (shift Zh ξ) l k t).1 - (F.rel s Zh l k t).1‖ ≤ 3 * scRf N := by
      have := (norm_fst_le (F.rel s (shift Zh ξ) l k t - F.rel s Zh l k t)).trans hd
      simpa using this
    have h3 := norm_sub_norm_le (F.rel s Zh l k t).1 (F.rel s (shift Zh ξ) l k t).1
    rw [norm_sub_rev] at h3
    show 39 / 10 * scRf N ≤ ‖(F.rel s (shift Zh ξ) l k t).1‖
    linarith
  unfold Pred.mark
  apply Finset.prod_eq_one
  intro k hk
  rw [hfar i k (hnw k hk).1, hfar j k (hnw k hk).2]
  simp

/-- A visit of the pair in `[t₁,t₂]` when its work is nonzero. -/
theorem mkr_work_visit {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hε : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N)
    (hρR : scRho N ≤ scRf N) (Z : Config N) (i j : Fin N) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ)
    (hw : F.work s Z (Icc t₁ t₂) i j ≠ 0) :
    ∃ t ∈ Icc t₁ t₂, ‖(F.rel s Z i j t).1‖ ≤ 3 * scRf N := by
  by_contra hn
  apply hw
  unfold Pred.work Pred.workAt
  have hzero : EqOn (fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)) (fun _ => 0) (Icc t₁ t₂) := by
    intro t ht
    have hw' : t ∈ Icc s F.θ := ⟨h₁.trans ht.1, ht.2.trans h₂⟩
    have hα : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans hw'.1, hw'.2⟩
    have hh := cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t hw'
    have ho : scRho N ≤ ‖(F.dz s Z i j t).1‖ := by
      by_contra! hlt
      apply hn
      refine ⟨t, ht, ?_⟩
      have h' := norm_sub_le (F.dz s Z i j t).1 ((F.dz s Z i j t).1 - (F.rel s Z i j t).1)
      rw [sub_sub_cancel] at h'
      linarith [hh.1]
    change inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) = 0
    rw [cap_fine_support h.env.cut h.ok.smoothed hε heρ ho, inner_zero_left]
  rw [setIntegral_congr_fun measurableSet_Icc hzero]
  simp

/-- Zero work without candidate: if the pair is not a candidate on `[t₁,t₂]` at the coarse marks,
the pair integral vanishes at the shift. -/
theorem mkr_work_zero_nocand {F : Pred} {N : ℕ} {s : ℝ} {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf : ℝ}
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 3 / 2) (hsc : 8 * scRf N ≤ scBf N)
    (hε : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρR : scRho N ≤ scRf N)
    {A : ℝ} (hA : 8 ≤ A) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1)
    (i j : Fin N) (hij : i ≠ j) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ)
    (hnc : ¬ F.Cand s Zh A (Icc t₁ t₂) i j) :
    F.work s (shift Zh ξ) (Icc t₁ t₂) i j = 0 := by
  by_contra hw
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hb : 0 < scBf N := by linarith
  have hspeed := nc_work_speed s (shift Zh ξ) hP i j hb (Icc t₁ t₂) hw
  have hαmem : F.α ∈ Icc F.α F.θ := ⟨le_rfl, h.ok.order⟩
  have hv : ‖(F.rel s (shift Zh ξ) i j F.α).2 - (F.rel s Zh i j F.α).2‖ ≤ 3 * scRf N := by
    have := (norm_snd_le (F.rel s (shift Zh ξ) i j F.α - F.rel s Zh i j F.α)).trans
      (mkr_shift_sharp h hexp Zh ξ hξ i j F.α hαmem)
    simpa using this
  have hvel : scBf N / 2 ≤ ‖(F.rel s Zh i j F.α).2‖ := by
    have h3 := norm_sub_norm_le (F.rel s (shift Zh ξ) i j F.α).2 (F.rel s Zh i j F.α).2
    linarith
  obtain ⟨t, ht, hle⟩ := mkr_work_visit h hε heρ hρR (shift Zh ξ) i j t₁ t₂ h₁ h₂ hw
  have htα : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans (h₁.trans ht.1), ht.2.trans h₂⟩
  have hsh : ‖(F.rel s (shift Zh ξ) i j t).1 - (F.rel s Zh i j t).1‖ ≤ 3 * scRf N := by
    have := (norm_fst_le (F.rel s (shift Zh ξ) i j t - F.rel s Zh i j t)).trans
      (mkr_shift_sharp h hexp Zh ξ hξ i j t htα)
    simpa using this
  have h6 := norm_sub_norm_le (F.rel s Zh i j t).1 (F.rel s (shift Zh ξ) i j t).1
  rw [norm_sub_rev] at h6
  have hAR : 6 * scRf N ≤ A * scRf N := mul_le_mul_of_nonneg_right (by linarith) hR.le
  apply hnc
  exact ⟨hij, hvel, t, ht, by linarith⟩

/-! ## Symmetry of the pair terms -/

theorem mkr_rel_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.rel s Z j i t = -F.rel s Z i j t := by
  unfold Pred.rel
  exact (neg_sub _ _).symm

theorem mkr_dz_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.dz s Z j i t = -F.dz s Z i j t := by
  unfold Pred.dz
  exact (neg_sub _ _).symm

theorem mkr_coef_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.coef s Z j i t = -F.coef s Z i j t := by
  unfold Pred.coef
  rw [mkr_rel_swap, Prod.snd_neg, norm_neg, ← smul_neg, neg_sub]

theorem mkr_cand_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) {A : ℝ} {J : Set ℝ} {i j : Fin N}
    (hc : F.Cand s Z A J i j) : F.Cand s Z A J j i := by
  obtain ⟨hne, hv, t, ht, hx⟩ := hc
  refine ⟨hne.symm, ?_, t, ht, ?_⟩
  · rw [mkr_rel_swap, Prod.snd_neg, norm_neg]; exact hv
  · rw [mkr_rel_swap, Prod.fst_neg, norm_neg]; exact hx

theorem mkr_fineK_odd {F : Pred} {N : ℕ} (hrad : ∃ g : ℝ → ℝ, ∀ x, F.Kt x = g ‖x‖ • x) (x : Pos) :
    fineK F.E F.Kt N (-x) = -fineK F.E F.Kt N x := by
  obtain ⟨g, hg⟩ := hrad
  by_cases hx : x = 0
  · subst hx
    simp [fineK, Env.K, coreForce, hg]
  · unfold fineK Env.K coreForce
    simp only [hg, neg_eq_zero, hx, if_false, norm_neg, smul_neg]
    abel

theorem mkr_work_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (J : Set ℝ) (i j : Fin N)
    (hrad : ∃ g : ℝ → ℝ, ∀ x, F.Kt x = g ‖x‖ • x) :
    F.work s Z J j i = F.work s Z J i j := by
  have key : ∀ t, inner ℝ (fineK F.E F.Kt N (F.dz s Z j i t).1) (F.coef s Z j i t) =
      inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) := by
    intro t
    rw [mkr_dz_swap, mkr_coef_swap, Prod.fst_neg, mkr_fineK_odd hrad, inner_neg_neg]
  simp only [Pred.work, Pred.workAt, key]

theorem mkr_mult_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.mult s Z j i = F.mult s Z i j := by
  unfold Pred.mult
  rw [Finset.erase_right_comm]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

theorem mkr_mark_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (E : ℝ → ℝ) (i j : Fin N) :
    F.mark s Z E j i = F.mark s Z E i j := by
  unfold Pred.mark
  rw [Finset.erase_right_comm]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

/-! ## The variable of a single pair -/

theorem mkr_clip_id (x : Pos) (hx : ‖x‖ ≤ 1) : clip x = x := by
  unfold clip
  rw [if_pos hx]

theorem mkr_glue_id {N n : ℕ} (M : Fin n → Fin N × Fin N) (hm : IsMatching M) (ξ : Fin N → Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) :
    glue M ξ (fun d => (ξ (M d).1, ξ (M d).2)) = ξ := by
  funext l
  unfold glue
  split_ifs with h1 h2
  · have hc := h1.choose_spec
    show clip (ξ (M h1.choose).1) = ξ l
    rw [← hc]
    exact mkr_clip_id _ (hξ _)
  · have hc := h2.choose_spec
    show clip (ξ (M h2.choose).2) = ξ l
    rw [← hc]
    exact mkr_clip_id _ (hξ _)
  · exact mkr_clip_id _ (hξ _)

theorem mkr_freeze_single {N n : ℕ} (M : Fin n → Fin N × Fin N) (e : Fin n) (ζ : Fin N → Pos) :
    freeze M {e} e ζ = ζ := by
  funext l
  unfold freeze
  simp

theorem mkr_xmk_eq {F : Pred} {N : ℕ} {s : ℝ} {n : ℕ} (E₁ E₂ : ℝ → ℝ) (Zh : Config N)
    (J : Set ℝ) (M : Fin n → Fin N × Fin N) (hm : IsMatching M) (ξ : Fin N → Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (e : Fin n) :
    Xmk F s E₁ E₂ Zh J M ξ {e} (fun d => (ξ (M d).1, ξ (M d).2)) e =
      (F.mark s (shift Zh ξ) E₁ (M e).1 (M e).2 - F.mark s (shift Zh ξ) E₂ (M e).1 (M e).2) *
        (F.mult s (shift Zh ξ) (M e).1 (M e).2 * F.work s (shift Zh ξ) J (M e).1 (M e).2) := by
  unfold Xmk Pred.Xval
  simp only [mkr_freeze_single, mkr_glue_id M hm ξ hξ]
