module
public import ChaosF.Section6.Proofs.FrozenMeanCoarseGate
public import ChaosF.Section6.Proofs.FrozenMeanSwitch

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped NNReal

/-- On the nonzero fine-force region, compare the actual and coarse
scores without dividing by a relative speed that can vanish. -/
theorem frozen_mean_concrete_score {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖≤1) (i j : Fin N) (t : ℝ) (ht : t∈Icc s F.θ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (L : ℝ≥0) (hL : LipschitzWith L F.P.ω)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hR : 0<scRf N)
    (hb : 0<scBf N) (hb₁ : scBf N≤1) (hsmall : 8*scRf N ≤ scBf N)
    (hvel : 2*Cf*scTau N≤ scBf N/2) (hw : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (hspace : ‖(F.rel s Zh i j t).1‖ ≤ 7*scRf N) :
    let Z := shift Zh ξ
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    ‖F.coef s Zh i j t‖ ≤ 2*Cf*w ∧ ‖F.coef s Z i j t‖ ≤ 3*Cf*w ∧
      ‖F.coef s Z i j t-F.coef s Zh i j t‖ ≤ (8*Cf+8*L*Cf)*(scRf N/scBf N)*w := by
  dsimp only
  let Z := shift Zh ξ
  let r := scRf N
  let b := scBf N
  let w := ‖(F.rel s Zh i j F.α).2‖
  let v := ‖(F.rel s Z i j F.α).2‖
  let S := score F.E.f t (F.path s Z i t)-score F.E.f t (F.path s Z j t)
  let S₀ := score F.E.f t (F.path s Zh i t)-score F.E.f t (F.path s Zh j t)
  let w₀ := min 1 w
  have hcf := h.env.data.C_pos.le
  have hr : 0 < r := hR
  have hb' : 0 < b := hb
  have hta : t∈Icc F.α F.θ := ⟨h.mem.1.trans ht.1,ht.2⟩
  have hwin : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hta.1],by linarith [h.env.data.pad_pos,h.ok.stop,hta.2]⟩
  have hrel (u : ℝ) (hu : u∈Icc F.α F.θ) :
      ‖F.rel s Z i j u-F.rel s Zh i j u‖≤4*r :=
    nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j u hu
  have hV : ‖(F.rel s Zh i j t).2‖≤2*w := by
    have h₁ := cap_rel_vel_bound s Zh P Bs T pad Cf cf h i j t hta
    have h₂ := norm_add_le ((F.rel s Zh i j t).2-(F.rel s Zh i j F.α).2) (F.rel s Zh i j F.α).2
    rw [sub_add_cancel] at h₂
    change b/2≤w at hw
    change 2*Cf*scTau N≤b/2 at hvel
    change ‖(F.rel s Zh i j t).2‖ ≤ _ at h₂
    linarith
  have hP₀ : ‖F.rel s Zh i j t‖≤2*w := by
    rw [Prod.norm_def]
    exact max_le (by change b/2≤w at hw; change 8*r≤b at hsmall; change _≤7*r at hspace; linarith) hV
  have hPZ : ‖F.rel s Z i j t‖≤3*w := by
    have hh := norm_add_le (F.rel s Z i j t-F.rel s Zh i j t) (F.rel s Zh i j t)
    rw [sub_add_cancel] at hh
    change b/2≤w at hw
    change 8*r≤b at hsmall
    linarith [hrel t hta]
  have hscore (Z' : Config N) (k : Fin N) : ‖score F.E.f t (F.path s Z' k t)‖≤Cf := by
    have hh := h.env.data.field_score_derivatives t hwin (F.path s Z' k t) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hh
    linarith [norm_nonneg (E F.E.f t (F.path s Z' k t).1)]
  have hS₀ : ‖S₀‖≤2*Cf*w₀ := by
    rw [show w₀=min 1 w from rfl,mul_min_of_nonneg _ _ (by positivity),mul_one]
    exact le_min ((norm_sub_le _ _).trans (by linarith [hscore Zh i,hscore Zh j]))
      ((RepulsiveChaos.shell_score_lip h.env.data.toRepulsive hwin _ _).trans
        ((mul_le_mul_of_nonneg_left hP₀ hcf).trans_eq (by ring)))
  have hS : ‖S‖≤3*Cf*w₀ := by
    rw [show w₀=min 1 w from rfl,mul_min_of_nonneg _ _ (by positivity),mul_one]
    exact le_min ((norm_sub_le _ _).trans (by linarith [hscore Z i,hscore Z j]))
      ((RepulsiveChaos.shell_score_lip h.env.data.toRepulsive hwin _ _).trans
        ((mul_le_mul_of_nonneg_left hPZ hcf).trans_eq (by ring)))
  have hδS : ‖S-S₀‖≤4*Cf*r := by
    have hh (k : Fin N) :
        ‖score F.E.f t (F.path s Z k t)-score F.E.f t (F.path s Zh k t)‖ ≤ Cf*(2*r) :=
      (RepulsiveChaos.shell_score_lip h.env.data.toRepulsive hwin _ _).trans
        (mul_le_mul_of_nonneg_left (guard_single_shift s P Bs T pad Cf cf h hexp Zh ξ hξ k t hta) hcf)
    have he : S-S₀ =
        (score F.E.f t (F.path s Z i t)-score F.E.f t (F.path s Zh i t))-
        (score F.E.f t (F.path s Z j t)-score F.E.f t (F.path s Zh j t)) := by unfold S S₀; abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hh i) (hh j)).trans_eq (by ring))
  let α := F.P.ω (v/b)
  let β := F.P.ω (w/b)
  have hα := hP.ω.2.1 (v/b)
  have hβ := hP.ω.2.1 (w/b)
  have hδw : |v-w| ≤ 4*r :=
    (abs_norm_sub_norm_le _ _).trans ((norm_snd_le _).trans (hrel F.α (left_mem_Icc.mpr h.ok.order)))
  have hδω : |α-β| ≤ (L:ℝ)*(4*r/b) := by
    have hh := hL.norm_sub_le (v/b) (w/b)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,←sub_div,abs_div,abs_of_pos hb] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hδw hb.le) L.coe_nonneg)
  change ‖β • S₀‖≤2*Cf*w₀ ∧ ‖α • S‖≤3*Cf*w₀ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hβ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hβ.2).trans hS₀
  · rw [norm_smul,Real.norm_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα.2).trans hS
  · change ‖α • S-β • S₀‖ ≤ _
    have hErr := frozen_switch_score_compare α β S S₀ ((L:ℝ)*(4*r/b)) (4*Cf*r) (2*Cf*w₀)
      hα.1 hα.2 hδω hδS hS₀ (by positivity)
    have hr' : r ≤ 2*(r/b)*w₀ := frozen_coarse_speed_absorb r b w hR.le hb hb₁ hw
    refine hErr.trans ?_
    calc
      _ ≤ 4*Cf*(2*(r/b)*w₀) + (L:ℝ)*(4*r/b)*(2*Cf*w₀) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hr' (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hcf)) _
      _ = _ := by change _ = _ * (r/b) * w₀; ring

end ChaosF.S6
