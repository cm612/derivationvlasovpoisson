module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallDegreeMean
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section3.Proofs.SparseCells

/-! # The mean count for a small pair and a slow third mark -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical
open scoped ENNReal

theorem out_small_three_sections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E₁ E₂ : Set (Ω × Ω)) (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂)
    (a b : ℝ≥0∞) (ha : ∀ x, μ (Prod.mk x ⁻¹' E₁) ≤ a) (hb : ∀ x, μ (Prod.mk x ⁻¹' E₂) ≤ b) :
    (Measure.pi fun _ : Fin 3 => μ) {w | (w 0,w 1) ∈ E₁ ∧ (w 0,w 2) ∈ E₂} ≤ a*b := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 0
  let A : Set (Ω × (Fin 2 → Ω)) :=
    (fun p : Ω × (Fin 2 → Ω) => (p.1,p.2 0)) ⁻¹' E₁ ∩
      (fun p : Ω × (Fin 2 → Ω) => (p.1,p.2 1)) ⁻¹' E₂
  have hA : MeasurableSet A :=
    (h₁.preimage (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).inter
      (h₂.preimage (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  change (Measure.pi fun _ : Fin 3 => μ) (e ⁻¹' A) ≤ _
  rw [he.measure_preimage_equiv A, Measure.prod_apply hA]
  refine (lintegral_mono (g := fun _ : Ω => a*b) ?_).trans_eq (by simp)
  intro x
  have hsec : Prod.mk x ⁻¹' A = MeasurableEquiv.finTwoArrow ⁻¹'
    ((Prod.mk x ⁻¹' E₁) ×ˢ (Prod.mk x ⁻¹' E₂)) := rfl
  change (Measure.pi fun _ : Fin 2 => μ) (Prod.mk x ⁻¹' A) ≤ a*b
  rw [hsec,(measurePreserving_finTwoArrow μ).measure_preimage_equiv,Measure.prod_prod]
  exact mul_le_mul' (ha x) (hb x)

private theorem out_small_triple_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N)
    (hs : I.Scales) (hd : I.d = scd1 N) (E : Env) (hβ : BetaRange E.β) :
    (N:ℝ)^3 * I.h^2 * scu0 N^4 * (E.ε N)^2 * I.d^2 ≤ likelihoodScale N := by
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : 0 ≤ I.h := (miss_step_scales I hN hs).1.le
  have hh₁ : I.h ≤ sch1 N := by
    rcases hs with he | he | he
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    · exact he.1.le
    · rw [he.1]; exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hε : E.ε N ≤ (N:ℝ)^(-0.7:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hβ.1])
  calc
    _ ≤ (N:ℝ)^3 * (sch1 N)^2 * scu0 N^4 * ((N:ℝ)^(-0.7:ℝ))^2 * I.d^2 := by
      have hε₀ : 0 ≤ E.ε N := Real.rpow_nonneg hn₀.le _
      gcongr
    _ ≤ _ := by
      rw [hd, likelihoodScale_eq]
      unfold sch1 scu0 scd1 powScale
      rw [← Real.rpow_natCast (N:ℝ) 3]
      simp only [← Real.rpow_mul_natCast hn₀.le,← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])

theorem out_small_triple_mean (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T →
      ∀ b, ∀ v ∈ Icc (E.ε N) (scSigma N), ∀ y ∈ Icc I.d (2*scDprime N),
        ∃ U : Set (Fin 3 → Phase), MeasurableSet U ∧
          (N:ℝ≥0∞)^3 * (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw E.f (I.from' b)) U ≤
            ENNReal.ofReal (C * logScale N^8 * likelihoodScale N) ∧
          ∀ w, ‖(w 0).2‖≤logScale N^2 → ‖(w 1).2‖≤logScale N^2 →
            I.pr E b (w 0) (w 1) ≤ 2*v → I.pr E b (w 0) (w 2) ≤ 2*y →
            max (y/I.h) ‖(w 0).2-(w 2).2‖ < (scu0 N * E.ε N / v)*I.d/y → w ∈ U := by
  obtain ⟨D,hD,N₀,hdeg⟩ := out_small_degree_mean_wide T pad Cf cf
  refine ⟨4096*D^2,by positivity,N₀,?_⟩
  intro E hE hET N hN hn I hs hd ht b v hv y hy
  let V := 2*logScale N^2
  let W := (scu0 N*E.ε N/v)*I.d/y
  by_cases hw : y/I.h ≤ W
  swap
  · refine ⟨∅,MeasurableSet.empty,by simp,?_⟩
    intro w _ _ _ _ h
    exact (hw ((le_max_left _ _).trans h.le)).elim
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hsp := miss_padded hE ht' (miss_from_mem ht' b)
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData _ hsp).1
  obtain ⟨hh,_,hd₀,hdh,_⟩ := miss_step_scales I hn hs
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hN₀ _
  have hv₀ := hε.trans_le hv.1
  have hy₀ := hd₀.trans_le hy.1
  have hW := (div_pos hy₀ hh).trans_le hw
  have hL := st_logScale_one hn
  have hV : 0 < V := by dsimp [V]; positivity
  have hσd : scSigma N ≤ I.d := hd ▸ Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
  have hvh : v ≤ I.h := hv.2.trans (hσd.trans hdh)
  have hvV : (2*v)/I.h ≤ V := by
    apply (div_le_iff₀ hh).mpr
    have h₁ : (1:ℝ) ≤ logScale N^2 := one_le_pow₀ hL
    dsimp [V]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hh.le,hvh]
  have hyW : (2*y)/I.h ≤ 2*W := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hw (by norm_num)
  let S (r u : ℝ) : Set (Phase × Phase) :=
    {q | I.pr E b q.1 q.2 ≤ r ∧ ‖q.1.2-q.2.2‖ ≤ u}
  have hS (r u : ℝ) : MeasurableSet (S r u) :=
    (measurableSet_le (prc_pr_measurable hE I ht' b) measurable_const).inter
      (measurableSet_le (measurable_fst.snd.sub measurable_snd.snd).norm measurable_const)
  have hslice (r u : ℝ) (hr : 0<r) (hu : r/I.h ≤ u) (x : Phase) :
      μ (Prod.mk x ⁻¹' S r u) ≤ ENNReal.ofReal (D*I.h*r^2*u^4) := by
    obtain ⟨J,_,hJ,hcover⟩ := hdeg E hE hET N hN hn I hs hd ht b x r hr u hu
    have hsub : Prod.mk x ⁻¹' S r u ⊆ J := fun z hz => hcover z hz.1 hz.2
    refine (measure_mono hsub).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ J)]
    exact ENNReal.ofReal_le_ofReal hJ
  let U : Set (Fin 3 → Phase) := {w | (w 0,w 1) ∈ S (2*v) V ∧ (w 0,w 2) ∈ S (2*y) (2*W)}
  refine ⟨U,?_,?_,?_⟩
  · exact ((hS _ _).preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).inter
      ((hS _ _).preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)))
  · have hm := out_small_three_sections μ _ _ (hS (2*v) V) (hS (2*y) (2*W)) _ _
      (hslice (2*v) V (by positivity) hvV) (hslice (2*y) (2*W) (by positivity) hyW)
    refine (mul_le_mul_of_nonneg_left hm bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hscale := out_small_triple_scale hn I hs hd E hE.beta
    have he : (N:ℝ)^3*(D*I.h*(2*v)^2*V^4*(D*I.h*(2*y)^2*(2*W)^4)) =
        (4096*D^2*logScale N^8)*((N:ℝ)^3*I.h^2*scu0 N^4*(E.ε N)^2*I.d^2) *
          ((E.ε N/v)^2 * (I.d/y)^2) := by
      dsimp [V,W]
      field_simp [hv₀.ne',hy₀.ne'] <;> ring
    rw [he]
    have hfrac : (E.ε N/v)^2 * (I.d/y)^2 ≤ 1 := by
      rw [← mul_one (1:ℝ)]
      exact mul_le_mul (pow_le_one₀ (by positivity) ((div_le_one hv₀).mpr hv.1))
        (pow_le_one₀ (by positivity) ((div_le_one hy₀).mpr hy.1)) (by positivity) zero_le_one
    exact (mul_le_of_le_one_right (by unfold scu0 powScale; positivity) hfrac).trans
      (mul_le_mul_of_nonneg_left hscale (by positivity))
  · intro w h₀ h₁ hr₁ hr₂ hslow
    have hvel := norm_sub_le (w 0).2 (w 1).2
    have hslow' : ‖(w 0).2-(w 2).2‖ ≤ W := (le_max_right _ _).trans hslow.le
    exact ⟨⟨hr₁,by dsimp [V]; linarith only [hvel,h₀,h₁]⟩,hr₂,hslow'.trans (by linarith)⟩

end ChaosF.Proofs
