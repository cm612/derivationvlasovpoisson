module

public import ChaosF.Final.Proofs.GwkB
public import ChaosF.Final.Proofs.GwkA
public import ChaosF.Section4.Proofs.FrameStopMesh
public import ChaosF.Final.Proofs.ThdH2
public import ChaosF.Final.Proofs.ThcM

/-! # Work bound for a general velocity field (prefix `gwk_`): `gwk_work`.

The near part is controlled at the mesh (`gwk_Near`, `gwk_tested_prob`), the outer part by `gwk_Outer`, and the
remaining probability of the bad initial data is zero. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ENNReal

/-- The stop time lies in `[0, T]` for `T > 0`. -/
theorem gwk_stop_mem {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) {T : ℝ} (hT : 0 < T) (H : ℝ) (Z : Config N) :
    General.stopTime K f T H Z ∈ Icc 0 T := by
  unfold General.stopTime
  have hmemT : T ∈ ({T} ∪ {t ∈ Icc 0 T | H ≤ General.likelihood K f t Z} : Set ℝ) := Or.inl rfl
  have hlow : ∀ b ∈ ({T} ∪ {t ∈ Icc 0 T | H ≤ General.likelihood K f t Z} : Set ℝ), 0 ≤ b := by
    intro b hb
    rcases hb with hb | hb
    · rw [Set.mem_singleton_iff] at hb
      rw [hb]
      exact hT.le
    · exact hb.1.1
  exact ⟨le_csInf ⟨T, hmemT⟩ hlow, csInf_le ⟨0, hlow⟩ hmemT⟩

/-- The initial data outside the good set form a null set (the argument of `tested_prob_proof`). -/
theorem gwk_null {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {N : ℕ} (hN : 2 ≤ N) :
    productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 := by
  have hn : 1 ≤ N := by omega
  have hε : 0 < coreRadius β N := ChaosF.Proofs.lk_sc_pos β hn
  have hK := ChaosF.Proofs.tested_core_flowKernel ζ hζ hε
  have hfl := ChaosF.BarrierProofs.bf_flow_general _ hK N hn
  have hgoodvol : volume (General.goodInitial (N := N) (coreForce ζ (coreRadius β N)))ᶜ = 0 := hfl.2.1
  have hmem0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩
  have hm0 : Measurable (f 0) := (gen_dens_contDiff hf hmem0).continuous.measurable
  have hμ : productLaw f 0 N ≪ volume := by
    rw [show productLaw f 0 N = volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f 0 (Z i)))
      from CoulombCutoff.initialLaw_eq_withDensity hm0]
    exact withDensity_absolutelyContinuous _ _
  exact hμ hgoodvol

/-- `N^(-c) < x` eventually. -/
theorem gwk_pow_small {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-c) < x :=
  (((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hx))

/-- `X ≤ likelihoodScale N` eventually. -/
theorem gwk_scale_big (X : ℝ) : ∀ᶠ N : ℕ in atTop, X ≤ likelihoodScale N := by
  have hα : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
  have h := ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X
  exact h

/-- The polynomial tail `64 Cs N^4 N^(-10)` is at most a quarter of the scale, eventually. -/
theorem gwk_tail_small (Cs : ℝ) (hCs : 0 ≤ Cs) :
    ∀ᶠ N : ℕ in atTop, 64 * Cs * (N : ℝ) ^ 4 * (N : ℝ) ^ (-10 : ℝ) ≤ 1 / 4 * likelihoodScale N := by
  have hα : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
  have hγ : (0 : ℝ) < 6 + 100315 * eta := by linarith
  have hev := gwk_pow_small hγ (x := 1 / (256 * Cs + 1)) (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hA : 0 ≤ (N : ℝ) ^ (100315 * eta) := Real.rpow_nonneg hN0.le _
  have hB : 0 ≤ (N : ℝ) ^ (-(6 + 100315 * eta)) := Real.rpow_nonneg hN0.le _
  have key : (N : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ (-10 : ℝ) = (N : ℝ) ^ (100315 * eta) * (N : ℝ) ^ (-(6 + 100315 * eta)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have h1 : 256 * Cs * (N : ℝ) ^ (-(6 + 100315 * eta)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hN
    nlinarith
  rw [show likelihoodScale N = (N : ℝ) ^ (100315 * eta) from rfl, show 64 * Cs * (N : ℝ) ^ 4 * (N : ℝ) ^ (-10 : ℝ) =
    64 * Cs * ((N : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ (-10 : ℝ)) by ring, key]
  nlinarith [mul_le_mul_of_nonneg_left h1 hA]
/-- The work bound for a general velocity field: the outer probability and the test probability add up. -/
theorem gwk_work {ζ χ : ℝ → ℝ} {T pad C c Cs : ℝ} {P : (ℝ → Phase → ℝ) → (ℝ → Phase → Pos) → Prop}
    (hN : gwk_Near ζ χ T pad P) (hO : gwk_Outer ζ χ T pad P)
    (hP : ∀ f s, P f s → BaseData T pad C c f ∧ VelData T pad Cs s) (hζ : Cutoff ζ) (hχ : RadialCutoff χ)
    (hT : 0 < T) (hpad : 0 < pad) :
    ∃ C₂ > 0, ∀ B > 0, ∃ c₁ > 0, ∃ N₀ : ℕ, ∀ β, BetaRange β → ∀ f s, P f s → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      productLaw f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} ≤
      ENNReal.ofReal (Real.exp (-c₁ * likelihoodScale N)) := by
  obtain ⟨C₀, hC, hO'⟩ := hO
  refine ⟨C₀, hC, fun B hB => ?_⟩
  obtain ⟨cO, hcO, N₀o, hOc⟩ := hO' B hB
  obtain ⟨cN, hcN, mt, N₁, hNc⟩ := hN (B + 3) (by linarith)
  obtain ⟨N₂, hTc⟩ := gwk_tested_prob pad C c B (B + 3) hB (by linarith) mt
  have hm : 0 < min (5 / 2) cO := lt_min (by norm_num) hcO
  have hm' : min (5 / 2) cO ≠ 0 := hm.ne'
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-cO) < 1 / 4 ∧ (N : ℝ) ^ (-cN) < 1 / 4 ∧
      64 * max Cs 0 * (N : ℝ) ^ 4 * (N : ℝ) ^ (-10 : ℝ) ≤ 1 / 4 * likelihoodScale N ∧
      2 ≤ min (5 / 2) cO * likelihoodScale N := by
    have h4 := gwk_scale_big (2 / min (5 / 2) cO)
    filter_upwards [gwk_pow_small hcO (x := 1 / 4) (by norm_num), gwk_pow_small hcN (x := 1 / 4) (by norm_num),
      gwk_tail_small (max Cs 0) (le_max_right _ _), h4] with N h1 h2 h3 h4'
    refine ⟨h1, h2, h3, ?_⟩
    exact (show (2 : ℝ) = min (5 / 2) cO * (2 / min (5 / 2) cO) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left h4' hm.le)
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hev
  refine ⟨min (5 / 2) cO / 2, div_pos hm two_pos, max (max N₀o N₁) (max N₂ N₃),
    fun β hβ f s hfs N hNN hN2 => ?_⟩
  have hNo : N₀o ≤ N := by omega
  have hN1 : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  obtain ⟨g1, g2, g3, g4⟩ := hN₃ N (by omega)
  obtain ⟨hf, hs⟩ := hP f s hfs
  obtain ⟨φ, hφ⟩ := ChaosF.Thd.thd_fl_referenceFlow_base hf
  have hn : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hε : 0 < coreRadius β N := ChaosF.Proofs.lk_sc_pos β hn
  have hβ1 : β ≤ 1 := by linarith [hβ.2]
  have hMnn : (0 : ℝ) ≤ 64 * max Cs 0 * (N : ℝ) ^ 4 := by positivity
  let E : Env := { f := f, φ := φ, ζ := ζ, β := β, T := T }
  have hKc : Continuous (coreForce ζ (coreRadius β N)) := thc_coreForce_cont hζ hε
  have hKo : ∀ x, coreForce ζ (coreRadius β N) (-x) = -coreForce ζ (coreRadius β N) x :=
    fun x => coreForce_neg ζ _ x
  have hKb : ∀ x, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 :=
    ChaosF.Proofs.sc_core_bound ζ hζ hβ1 hn
  have hLc : Continuous (radialForce χ (coreForce ζ (coreRadius β N)) (scTau N)) :=
    ChaosF.Proofs.mid_radialForce_cont χ hχ _ hKc _
  have hLo : ∀ x, radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) (-x) =
      -radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) x :=
    fun x => ChaosF.Proofs.mid_radialForce_odd χ _ hKo _ x
  have hLb : ∀ x, ‖radialForce χ (coreForce ζ (coreRadius β N)) (scTau N) x‖ ≤ 8 * (N : ℝ) ^ 2 := by
    intro x
    unfold radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.range _).2).trans (hKb x)
  -- the mesh-level near test and the outer event at the stop time
  have hsub : {Z₀ : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        likelihoodScale N + C₀ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} ⊆
      ((ChaosF.goodInitial ζ β)ᶜ ∪ {Z₀ : Config N | ∃ te ∈ obsMesh T N,
          te ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
          ¬ (|∫ u in (0:ℝ)..te, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| ≤
            (N : ℝ) ^ (-cN) * likelihoodScale N)}) ∪
      {Z₀ : Config N | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        (N : ℝ) ^ (-cO) * likelihoodScale N + C₀ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
            (particleFlow ζ β u Z₀)|} := by
    intro Z₀ hZ₀
    obtain ⟨t, ht, hlt⟩ := hZ₀
    by_cases hg : Z₀ ∈ ChaosF.goodInitial ζ β
    swap
    · exact Or.inl (Or.inl hg)
    by_cases hnb : ∃ te ∈ obsMesh T N,
        te ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        ¬ (|∫ u in (0:ℝ)..te, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| ≤
          (N : ℝ) ^ (-cN) * likelihoodScale N)
    · exact Or.inl (Or.inr hnb)
    by_cases ho : ∃ t' ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        (N : ℝ) ^ (-cO) * likelihoodScale N + C₀ * (∫ u in (0:ℝ)..t', (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t', scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
            (particleFlow ζ β u Z₀)|
    · exact Or.inr ho
    exfalso
    set S := General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ with hSdef
    have hS : S ∈ Icc 0 T := gwk_stop_mem _ f hT _ Z₀
    have htT : t ≤ T := ht.2.trans hS.2
    obtain ⟨hcR, hcK, hbR, _⟩ := gwk_near_path hf.toDensData hs hζ hχ hβ hN2 Z₀ hg
    have hcR' : ContinuousOn (fun u => scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)) (Icc 0 T) := hcR
    have hbR' : ∀ u ∈ Icc 0 T, |scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| ≤ 64 * Cs * (N : ℝ) ^ 4 :=
      hbR
    have hcK' : ContinuousOn (fun u => scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀))
        (Icc 0 T) := hcK
    have hdiff : ∀ u ∈ Icc 0 T, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
        (particleFlow ζ β u Z₀) = scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀) -
          scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀) := fun u hu =>
      gwk_scoreSum_sub hf.toDensData hs (gen_stop_padded hf.toDensData hu) hKc hLc hKo hLo hKb hLb _
    have hI : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 T) → IntervalIntegrable g volume 0 t := fun g hg' =>
      (hg'.mono (Icc_subset_Icc le_rfl htT)).intervalIntegrable_of_Icc ht.1
    have hEq : ∫ u in (0:ℝ)..t, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
        (particleFlow ζ β u Z₀) = ∫ u in (0:ℝ)..t, (scoreSumS s f (coreForce ζ (coreRadius β N)) u
          (particleFlow ζ β u Z₀) - scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      exact hdiff u ⟨hu.1, hu.2.trans htT⟩
    have hsplit : (∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)) =
        (∫ u in (0:ℝ)..t, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
          (particleFlow ζ β u Z₀)) + (∫ u in (0:ℝ)..t, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)) := by
      have h2 : ∫ u in (0:ℝ)..t, (scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀) -
          scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)) = (∫ u in (0:ℝ)..t,
          scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)) -
          ∫ u in (0:ℝ)..t, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀) :=
        intervalIntegral.integral_sub (hI _ hcK') (hI _ hcR')
      linarith [hEq, h2]
    have hmesh : ∀ te ∈ obsMesh T N, te ≤ S → |∫ u in (0:ℝ)..te, scoreSumS s f (nearK E χ N) u
        (particleFlow ζ β u Z₀)| ≤ (N : ℝ) ^ (-cN) * likelihoodScale N :=
      fun te hte hle => not_not.1 (fun hq => hnb ⟨te, hte, hle, hq⟩)
    have hcap : ∀ u ∈ Icc 0 T, |scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| ≤
        64 * max Cs 0 * (N : ℝ) ^ 4 := fun u hu => (hbR' u hu).trans (by gcongr; exact le_max_left _ _)
    have hMint := ChaosF.Proofs.frame_stop_mesh_integral hS hN2 (fun u => scoreSumS s f (nearK E χ N) u
      (particleFlow ζ β u Z₀)) hcR' hMnn hcap hmesh
    have hRbd : |∫ u in (0:ℝ)..t, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| ≤
        (N : ℝ) ^ (-cN) * likelihoodScale N + 64 * max Cs 0 * (N : ℝ) ^ 4 * (N : ℝ) ^ (-10 : ℝ) :=
      hMint t ⟨ht.1, ht.2⟩
    have hout : |∫ u in (0:ℝ)..t, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
        (particleFlow ζ β u Z₀)| ≤ (N : ℝ) ^ (-cO) * likelihoodScale N + C₀ * (∫ u in (0:ℝ)..t, (likelihoodScale N +
          max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) :=
      not_lt.1 (fun h => ho ⟨t, ht, h⟩)
    have htri : |∫ u in (0:ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
        |∫ u in (0:ℝ)..t, scoreSumS s f (fun x => coreForce ζ (coreRadius β N) x - nearK E χ N x) u
          (particleFlow ζ β u Z₀)| + |∫ u in (0:ℝ)..t, scoreSumS s f (nearK E χ N) u (particleFlow ζ β u Z₀)| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hp4 : (N : ℝ) ^ (-cO) * likelihoodScale N ≤ 1 / 4 * likelihoodScale N :=
      mul_le_mul_of_nonneg_right g1.le hp.le
    have hp5 : (N : ℝ) ^ (-cN) * likelihoodScale N ≤ 1 / 4 * likelihoodScale N :=
      mul_le_mul_of_nonneg_right g2.le hp.le
    linarith
  have hA0 : productLaw f 0 N (ChaosF.goodInitial ζ β)ᶜ = 0 := gwk_null hζ hβ hf.toDensData hN2
  have hexp1 : ENNReal.ofReal (Real.exp (-(B + 3 - B - 1 / 2) * likelihoodScale N)) ≤
      ENNReal.ofReal (Real.exp (-(min (5 / 2) cO) * likelihoodScale N)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg (sub_nonneg.2 (min_le_left (5 / 2) cO)) hp.le]))
  have hexp2 : ENNReal.ofReal (Real.exp (-cO * likelihoodScale N)) ≤
      ENNReal.ofReal (Real.exp (-(min (5 / 2) cO) * likelihoodScale N)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      nlinarith [mul_nonneg (sub_nonneg.2 (min_le_right (5 / 2) cO)) hp.le]))
  have hNB := (hTc E hf hζ hβ hφ N hN2' hN2 _ (hNc E s hfs hφ hβ rfl rfl N hN1 hN2)).trans hexp1
  have hOB := (hOc E s hfs hφ hβ rfl rfl N hNo hN2).trans hexp2
  have hfin := add_le_add (add_le_add (le_of_eq hA0) hNB) hOB
  have hkey : Real.exp (-(min (5 / 2) cO) * likelihoodScale N) + Real.exp (-(min (5 / 2) cO) * likelihoodScale N) ≤
      Real.exp (-(min (5 / 2) cO / 2) * likelihoodScale N) := by
    have e : Real.exp (-(min (5 / 2) cO / 2) * likelihoodScale N) =
        Real.exp (-(min (5 / 2) cO) * likelihoodScale N) * Real.exp (min (5 / 2) cO * likelihoodScale N / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 : 2 ≤ Real.exp (min (5 / 2) cO * likelihoodScale N / 2) := by
      have := Real.add_one_le_exp (min (5 / 2) cO * likelihoodScale N / 2)
      linarith [g4]
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(min (5 / 2) cO) * likelihoodScale N)).le
    linarith
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  refine hfin.trans ?_
  rw [zero_add, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hkey

end ChaosF
