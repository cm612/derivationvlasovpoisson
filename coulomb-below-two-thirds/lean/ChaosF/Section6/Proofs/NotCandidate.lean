module
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section7.Proofs.SquareInherit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem nc_phase_propagation (T pad Cf cf : ℝ) (E : Env)
    (hE : E.Good pad Cf cf) (hT : E.T=T) (s u : ℝ) (hs : s ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (z₁ z₂ : Phase) :
    ‖E.φ u s z₁-E.φ u s z₂‖  ≤  ‖z₁-z₂‖*Real.exp (max 1 Cf*|u-s|) := by
  subst T
  have hpad := hE.data.pad_pos
  have hwin (v : ℝ) (hv : v ∈ Icc 0 E.T) : v ∈ paddedWindow E.T pad :=
    ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hs' := hwin s hs
  by_cases h : s ≤ u
  · have hδ : 0 ≤ u-s := sub_nonneg.mpr h
    have hW (v : ℝ) (hv : v ∈ Icc s (s+(u-s))) : v ∈ paddedWindow E.T pad :=
      hwin v ⟨hs.1.trans hv.1,by linarith [hv.2,hu.2]⟩
    have hF (v : ℝ) (hv : v ∈ Icc s (s+(u-s))) (x y : Pos) :
        ‖RepulsiveChaos.E E.f v x-RepulsiveChaos.E E.f v y‖ ≤ Cf*‖x-y‖ :=
      sp_E_lip E.T pad Cf cf E.f hE.data v (hW v hv) x y
    have h0 : ‖E.φ s s z₁-E.φ s s z₂‖ ≤ ‖z₁-z₂‖ := by rw [hE.flow.self s hs',hE.flow.self s hs']
    rw [abs_of_nonneg hδ]
    exact sp_gron Cf (u-s) ‖z₁-z₂‖ s (fun v => E.φ v s z₁) (fun v => E.φ v s z₂)
      (RepulsiveChaos.E E.f) hδ (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₁)
      (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₂) hF h0 u ⟨h,by linarith⟩
  · have hδ : 0 ≤ s-u := by linarith
    let R : Phase  →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Pos Pos).prod (-ContinuousLinearMap.snd ℝ Pos Pos)
    have hRnorm (z : Phase) : ‖R z‖ = ‖z‖ := by simp [R,Prod.norm_def]
    let a := fun v : ℝ => R (E.φ (s-v) s z₁)
    let b := fun v : ℝ => R (E.φ (s-v) s z₂)
    let F := fun v : ℝ => RepulsiveChaos.E E.f (s-v)
    have hW (v : ℝ) (hv : v ∈ Icc 0 (0+(s-u))) : s-v ∈ paddedWindow E.T pad :=
      hwin _ ⟨by linarith [hv.2,hu.1],by linarith [hv.1,hs.2]⟩
    have hder (z : Phase) (v : ℝ) (hv : v ∈ Icc 0 (0+(s-u))) :
        HasDerivAt (fun r => R (E.φ (s-r) s z))
          ((R (E.φ (s-v) s z)).2,F v (R (E.φ (s-v) s z)).1) v := by
      have hh := (hE.flow.deriv s hs' (s-v) (hW v hv) z).comp_const_sub s v
      have hh' := R.hasFDerivAt.comp_hasDerivAt v hh
      simpa [R,F,Function.comp_def] using hh'
    have hF (v : ℝ) (hv : v ∈ Icc 0 (0+(s-u))) (x y : Pos) :
        ‖F v x-F v y‖ ≤ Cf*‖x-y‖ := sp_E_lip E.T pad Cf cf E.f hE.data _ (hW v hv) x y
    have h0 : ‖a 0-b 0‖ ≤ ‖z₁-z₂‖ := by
      simp only [a,b,sub_zero,hE.flow.self s hs']
      rw [←map_sub,hRnorm]
    have hD := sp_gron Cf (s-u) ‖z₁-z₂‖ 0 a b F hδ (hder z₁) (hder z₂) hF h0 (s-u) ⟨hδ,by linarith⟩
    rw [abs_of_nonpos (by linarith : u-s ≤ 0),neg_sub]
    change ‖R (E.φ (s-(s-u)) s z₁)-R (E.φ (s-(s-u)) s z₂)‖ ≤ _ at hD
    rw [←map_sub,hRnorm,show s-(s-u)=u by ring] at hD
    exact hD

theorem nc_small_scales (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Real.exp (max 1 Cf * scTau N)  ≤  2 ∧ 8*scRf N ≤ scBf N := by
  have hlog : 0  <  Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0  <  max 1 Cf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N₁,hN₁⟩ := cap_small_power (100194*eta) (Real.log 2 / max 1 Cf) (by unfold eta; norm_num) (div_pos hlog hC)
  obtain ⟨N₂,hN₂⟩ := cap_small_power (411919*eta) (1/8) (by unfold eta; norm_num) (by norm_num)
  refine ⟨max 1 (max N₁ N₂),fun N hN => ⟨?_,?_⟩⟩
  · have h := hN₁ N (by omega)
    have hτ : scTau N ≤ Real.log 2 / max 1 Cf := by unfold scTau powScale; push_cast; simpa only [neg_mul] using h
    have h' := (le_div_iff₀ hC).mp hτ
    rw [mul_comm] at h'
    exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log (by norm_num))
  · have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hB : 0  <  scBf N := Real.rpow_pos_of_pos hn0 _
    have he : scRf N/scBf N = (N:ℝ)^(-(411919*eta)) := by
      unfold scRf scBf powScale
      rw [←Real.rpow_sub hn0]
      congr 1
      push_cast
      ring
    have h := hN₂ N (by omega)
    rw [←he] at h
    linarith [(div_le_iff₀ hB).mp h]

theorem nc_shift_bound {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ  →  ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (Zh : Config N) (ξ : Fin N  →  Pos)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (i j : Fin N) :
    ∀ t  ∈  Icc F.α F.θ, ‖F.rel s (shift Zh ξ) i j t-F.rel s Zh i j t‖ ≤ 4*scRf N := by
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
  have h2 (k : Fin N) : ‖F.path s (shift Zh ξ) k t-F.path s Zh k t‖ ≤ 2*scRf N := by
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

theorem nc_work_visit {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ  →  ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N)
    (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hρR : scRho N ≤ scRf N)
    (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ)
    (hw : F.work s Z (Icc t₁ t₂) i j ≠ 0) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ 3*scRf N := by
  by_contra hn
  apply hw
  unfold Pred.work Pred.workAt
  have hzero : EqOn (fun t => inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t)) (fun _ => 0) (Icc t₁ t₂) := by
    intro t ht
    have hw : t ∈ Icc s F.θ := ⟨h₁.trans ht.1,ht.2.trans h₂⟩
    have hα : t ∈ Icc F.α F.θ := ⟨h.mem.1.trans hw.1,hw.2⟩
    have hh := cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t hw
    have hnorm : ‖(F.rel s Z i j t).1‖ ≤ ‖(F.dz s Z i j t).1‖+2*scRf N := by
      have h' := norm_sub_le (F.dz s Z i j t).1 ((F.dz s Z i j t).1-(F.rel s Z i j t).1)
      rw [sub_sub_cancel] at h'
      linarith [hh.1]
    have ho : scRho N ≤ ‖(F.dz s Z i j t).1‖ := by
      by_contra! hlt
      apply hn
      exact ⟨t,hα,by linarith⟩
    change inner ℝ (fineK F.E F.Kt N (F.dz s Z i j t).1) (F.coef s Z i j t) = 0
    rw [cap_fine_support h.env.cut h.ok.smoothed he heρ ho,inner_zero_left]
  rw [setIntegral_congr_fun measurableSet_Icc hzero]
  simp

theorem nc_work_speed {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (i j : Fin N)
    (hb : 0 < scBf N) (J : Set ℝ) (hw : F.work s Z J i j ≠ 0) : scBf N < ‖(F.rel s Z i j F.α).2‖ := by
  by_contra! hle
  have hω : F.P.ω (‖(F.rel s Z i j F.α).2‖/scBf N)=0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ hle hb.le)
  have hcoef (t : ℝ) : F.coef s Z i j t=0 := by unfold Pred.coef; rw [hω,zero_smul]
  exact hw (by simp [Pred.work,Pred.workAt,hcoef])

theorem not_candidate_proof (P : Prof) (hP : P.Ok) (Bs : ℕ  →  ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N  →  F.Setup s P Bs T pad Cf cf N  →  ∀ (Z : Config N) (i j : Fin N), i ≠ j  → 
      ∀ t₁ t₂, s ≤ t₁  →  t₁ ≤ t₂  →  t₂ ≤ F.θ  →  |F.work s Z (Icc t₁ t₂) i j|  ≤  C*sStar2 F.E N ∧
        ∀ (Zh : Config N) (ξ : Fin N  →  Pos), (∀ l, ‖ξ l‖ ≤ 1)  →  Z=shift Zh ξ  →   ¬ F.Cand s Zh A (Icc F.α F.θ) i j  →  F.work s Z (Icc t₁ t₂) i j=0 := by
  obtain ⟨N₁,hN₁⟩ := cap_scales Cf
  obtain ⟨N₂,hN₂⟩ := nc_small_scales Cf
  refine ⟨32*max 1 Cf*(2+max 0 (Bs 0)),by positivity,max N₁ N₂,?_⟩
  intro F N s hN h Z i j hij t₁ t₂ ht₁ ht₁₂ ht₂
  obtain ⟨he,hρ,hR,hτ,hb,heρ,hρR,hs,hspace⟩ := hN₁ N (by omega) F.E.β h.env.beta
  obtain ⟨hexp,hbR⟩ := hN₂ N (by omega)
  have hprof : F.P.Ok := h.prof ▸ hP
  refine ⟨cap_work_abs s Z P Bs T pad Cf cf h hprof i j he heρ hρR hs hspace t₁ t₂ ht₁ ht₁₂ ht₂,?_⟩
  intro Zh ξ hξ hZ hnc
  subst Z
  by_contra hw
  apply hnc
  have hshift := nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j
  have hspeed := nc_work_speed s (shift Zh ξ) hprof i j hb _ hw
  have hv := (norm_snd_le (F.rel s (shift Zh ξ) i j F.α-F.rel s Zh i j F.α)).trans
    (hshift F.α ⟨le_rfl,h.ok.order⟩)
  have hv' := norm_add_le ((F.rel s (shift Zh ξ) i j F.α).2-(F.rel s Zh i j F.α).2) (F.rel s Zh i j F.α).2
  rw [sub_add_cancel] at hv'
  refine ⟨hij,by change ‖(F.rel s (shift Zh ξ) i j F.α).2-(F.rel s Zh i j F.α).2‖ ≤ _ at hv; linarith,?_⟩
  obtain ⟨t,ht,hvis⟩ := nc_work_visit s (shift Zh ξ) P Bs T pad Cf cf h i j he heρ hρR t₁ t₂ ht₁ ht₂ hw
  have hx := (norm_fst_le (F.rel s (shift Zh ξ) i j t-F.rel s Zh i j t)).trans (hshift t ht)
  change ‖(F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1‖ ≤ _ at hx
  have hx' := norm_sub_le (F.rel s (shift Zh ξ) i j t).1 ((F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1)
  rw [sub_sub_cancel] at hx'
  exact ⟨t,ht,by nlinarith [mul_nonneg (show 0 ≤ A-7 by linarith) hR.le]⟩
end ChaosF.Proofs
